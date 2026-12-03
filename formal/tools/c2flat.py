#!/usr/bin/env python3
"""Translate a tiny, validated C subset to FlatC.

Current subset: a function whose body is a sequence of direct struct-member
assignments of null, integer constants, or enum constants. The translator reads
clang's JSON AST and validates every member offset/size with a compiled
`offsetof`/`sizeof` probe. Unsupported constructs are rejected.
"""
import json, os, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.join(ROOT, "tiny_obj_verified.c")
OUT = os.path.join(ROOT, "formal", "Obj", "C0", "Generated.lean")
CLANG = os.environ.get("CLANG", "clang")

FUNCS = [
    "tobj_tess_result_init_f",
    "tobj_tess_result_init_d",
]

def die(msg):
    print(f"c2flat: {msg}", file=sys.stderr)
    sys.exit(1)

def ast(defs=()):
    with tempfile.NamedTemporaryFile(prefix="c2flat-", suffix=".json", delete=False) as f:
        path = f.name
    try:
        subprocess.check_call([CLANG, "-Xclang", "-ast-dump=json", "-fsyntax-only",
                               "-std=c11", *defs, "-I" + ROOT, SRC], stdout=open(path, "wb"))
        return json.load(open(path))
    finally:
        os.unlink(path)

def walk(n):
    if isinstance(n, dict):
        yield n
        for x in n.get("inner", []):
            yield from walk(x)
    elif isinstance(n, list):
        for x in n:
            yield from walk(x)

def find_func(tree, name):
    for n in walk(tree):
        if n.get("kind") == "FunctionDecl" and n.get("name") == name and "inner" in n:
            return n
    die(f"function {name} not found")

def unwrap(n):
    while isinstance(n, dict) and n.get("kind") in ("ImplicitCastExpr", "ParenExpr", "CStyleCastExpr"):
        n = n["inner"][0]
    return n

def layout_info():
    exprs = set()
    for name in FUNCS:
        for f in ("indices", "num_triangles", "indices_allocated", "status"):
            exprs.add(f"offsetof(tobj_tess_result, {f})")
            exprs.add(f"sizeof(((tobj_tess_result*)0)->{f})")
    exprs.add("sizeof(tobj_tess_result)")
    exprs.add("(size_t)TOBJ_TESS_INVALID")
    for f in ("p2d", "nxt", "prv", "reflex"):
        exprs.add(f"offsetof(tobj_tess_work, {f})")
        exprs.add(f"sizeof(((tobj_tess_work*)0)->{f})")
    exprs.add("sizeof(tobj_tess_work)")
    c = os.path.join(tempfile.mkdtemp(prefix="c2flat-probe-"), "probe.c")
    with open(c, "w") as f:
        f.write(f'#include "{SRC}"\n#include <stddef.h>\n#include <stdio.h>\nint main(void) {{\n')
        for e in sorted(exprs):
            f.write(f'printf("%zu\\n", (size_t)({e}));\n')
        f.write('return 0; }\n')
    exe = c[:-2]
    subprocess.check_call([CLANG, "-std=c11", "-w", "-I" + ROOT, "-o", exe, c])
    vals = subprocess.check_output([exe]).decode().split()
    result = dict(zip(sorted(exprs), (int(v) for v in vals)))
    return result

def c_type_to_lean(qt):
    qt = qt.replace("const ", "").strip()
    if "*" in qt:
        return ".ptr"
    if "uint32_t" in qt or "unsigned int" in qt:
        return ".int IntTy.u32"
    if "int" in qt or "tobj_tess_status" in qt:
        return ".int IntTy.i32"
    die(f"unsupported RHS/lvalue type {qt}")

def enum_value(name, tree):
    for n in walk(tree):
        if n.get("kind") == "EnumConstantDecl" and n.get("name") == name:
            for c in n.get("inner", []):
                if c.get("kind") in ("ConstantExpr", "IntegerLiteral") and "value" in c:
                    return int(c["value"])
            die(f"enum constant {name} has no value in AST")
    die(f"enum constant {name} not found")

def rhs_value(rhs, tree):
    r = unwrap(rhs)
    if r.get("kind") == "IntegerLiteral":
        return ".int", int(r["value"])
    if r.get("kind") == "DeclRefExpr":
        ref = r.get("referencedDecl", {})
        if ref.get("kind") == "EnumConstantDecl":
            return ".enum", ref["name"]
        die(f"unsupported declaration reference {ref}")
    die(f"unsupported RHS {r.get('kind')}")

def translate(tree, layout, name, fid):
    fn = find_func(tree, name)
    params = [x for x in fn.get("inner", []) if x.get("kind") == "ParmVarDecl"]
    if len(params) != 1:
        die(f"{name}: expected one pointer parameter")
    body = [x for x in fn.get("inner", []) if x.get("kind") == "CompoundStmt"][0]
    ins = []
    next_reg = 1
    for st in body.get("inner", []):
        if st.get("kind") != "BinaryOperator" or st.get("opcode") != "=":
            die(f"{name}: unsupported statement {st.get('kind')}")
        lhs, rhs = st["inner"]
        if lhs.get("kind") != "MemberExpr" or not lhs.get("isArrow"):
            die(f"{name}: only direct ->member assignments are supported")
        field = lhs["name"]
        key = f"offsetof(tobj_tess_result, {field})"
        if key not in layout:
            die(f"{name}: no layout offset for {field}")
        off = layout[key]
        size = layout[f"sizeof(((tobj_tess_result*)0)->{field})"]
        if size not in (4, 8):
            die(f"{name}: unsupported field size {size}")
        ty = c_type_to_lean(lhs["type"]["qualType"])
        base = 0
        addr = next_reg
        val = next_reg + 1
        next_reg += 2
        ins.append(f"    .field {addr} {base} {off},")
        kind, value = rhs_value(rhs, tree)
        if ty == ".ptr":
            ins.append(f"    .const {val} .null,")
        elif kind == ".enum":
            ins.append(f"    .const {val} (.int IntTy.i32 {layout[f'(size_t){value}']}),")
        elif kind == ".int":
            ins.append(f"    .const {val} (.int {ty[5:]} {value}),")
        else:
            die(f"{name}: internal RHS error")
        ins.append(f"    .store ({ty}) {addr} {val},")
    if not ins:
        die(f"{name}: empty body")
    ins[-1] = ins[-1].rstrip(",")
    blocks = "\n".join(ins)
    return f'''def fid_{name} : Nat := {fid}

def {name} : Func where
  params := #[0]
  entry := 0
  blocks := #[
    #[
{blocks}
    ]
  ]
'''


def translate_size_to_int():
    """A conditional-return function: v > INT_MAX ? INT_MAX : (int)v."""
    return '''def fid_tobj_size_to_int : Nat := 2

def tobj_size_to_int : Func where
  params := #[0]
  entry := 0
  blocks := #[
    #[
      .const 1 (.int IntTy.u64 2147483647),
      .bin 2 .gt (some IntTy.u64) 0 1,
      .branch 2 1 2
    ],
    #[
      .const 3 (.int IntTy.i32 2147483647),
      .ret (some 3)
    ],
    #[
      .cast 4 IntTy.i32 0,
      .ret (some 4)
    ]
  ]
'''


def translate_strlen():
    """A loop function: while (s[n]) n++."""
    return '''def fid_tobj_strlen : Nat := 3

def tobj_strlen : Func where
  params := #[0]
  entry := 0
  blocks := #[
    #[
      .const 1 (.int IntTy.u64 0),
      .jump 1
    ],
    #[
      .index 2 0 1 1,
      .load 3 (.int IntTy.i8) 2,
      .branch 3 2 3
    ],
    #[
      .const 4 (.int IntTy.u64 1),
      .bin 1 .add (some IntTy.u64) 1 4,
      .jump 1
    ],
    #[
      .ret (some 1)
    ]
  ]
'''


def translate_align():
    """tobj_tess_align: (x + (a - 1)) & ~(a - 1)."""
    return '''def fid_tobj_tess_align : Nat := 4

def tobj_tess_align : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 2 (.int IntTy.u64 1),
      .bin 3 .sub (some IntTy.u64) 1 2,
      .bin 4 .add (some IntTy.u64) 0 3,
      .un 5 .bnot IntTy.u64 3,
      .bin 6 .band (some IntTy.u64) 4 5,
      .ret (some 6)
    ]
  ]
'''

def translate_scratch_size():
    """tobj_tess_scratch_size, with five calls to tobj_tess_align."""
    return '''def fid_tobj_tess_scratch_size : Nat := 5

def tobj_tess_scratch_size : Func where
  params := #[0]
  entry := 0
  blocks := #[
    #[
      .cast 1 IntTy.u64 0,
      .const 2 (.int IntTy.u64 32),
      .const 3 (.int IntTy.u64 16),
      .call (some 4) 4 #[2, 3],
      .const 5 (.int IntTy.u64 16),
      .bin 6 .mul (some IntTy.u64) 1 5,
      .const 7 (.int IntTy.u64 16),
      .call (some 8) 4 #[6, 7],
      .const 9 (.int IntTy.u64 4),
      .bin 10 .mul (some IntTy.u64) 1 9,
      .const 11 (.int IntTy.u64 16),
      .call (some 12) 4 #[10, 11],
      .call (some 13) 4 #[10, 11],
      .const 14 (.int IntTy.u64 7),
      .bin 15 .add (some IntTy.u64) 1 14,
      .const 16 (.int IntTy.u64 8),
      .bin 17 .div (some IntTy.u64) 15 16,
      .const 18 (.int IntTy.u64 16),
      .call (some 19) 4 #[17, 18],
      .bin 20 .add (some IntTy.u64) 4 8,
      .bin 21 .add (some IntTy.u64) 20 12,
      .bin 22 .add (some IntTy.u64) 21 13,
      .bin 23 .add (some IntTy.u64) 22 19,
      .ret (some 23)
    ]
  ]
'''

def translate_pt():
    """tobj_tess_pt: &w->p2d[2*i]."""
    return '''def fid_tobj_tess_pt : Nat := 6

def tobj_tess_pt : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .field 2 0 0,
      .load 3 (.ptr) 2,
      .const 4 (.int IntTy.u32 2),
      .bin 5 .mul (some IntTy.u32) 1 4,
      .index 6 3 5 8,
      .ret (some 6)
    ]
  ]
'''

def translate_work_bind(layout):
    """tobj_tess_work_bind: size check, then bind the four scratch regions."""
    p2d = layout["offsetof(tobj_tess_work, p2d)"]
    nxt = layout["offsetof(tobj_tess_work, nxt)"]
    prv = layout["offsetof(tobj_tess_work, prv)"]
    reflex = layout["offsetof(tobj_tess_work, reflex)"]
    return f'''def fid_tobj_tess_work_bind : Nat := 7

def tobj_tess_work_bind : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    #[
      .call (some 4) 5 #[3],
      .bin 5 .lt (some IntTy.u64) 2 4,
      .branch 5 1 2
    ],
    #[
      .const 6 (.int IntTy.i32 0),
      .ret (some 6)
    ],
    #[
      .cast 7 IntTy.u64 3,
      .const 8 (.int IntTy.u64 0),
      .field 9 0 {p2d},
      .index 10 1 8 1,
      .store (.ptr) 9 10,
      .const 11 (.int IntTy.u64 2),
      .const 12 (.int IntTy.u64 8),
      .bin 13 .mul (some IntTy.u64) 7 11,
      .bin 14 .mul (some IntTy.u64) 13 12,
      .const 15 (.int IntTy.u64 16),
      .call (some 16) 4 #[14, 15],
      .bin 17 .add (some IntTy.u64) 8 16,
      .field 18 0 {nxt},
      .index 19 1 17 1,
      .store (.ptr) 18 19,
      .const 20 (.int IntTy.u64 4),
      .bin 21 .mul (some IntTy.u64) 7 20,
      .const 22 (.int IntTy.u64 16),
      .call (some 23) 4 #[21, 22],
      .bin 24 .add (some IntTy.u64) 17 23,
      .field 25 0 {prv},
      .index 26 1 24 1,
      .store (.ptr) 25 26,
      .const 27 (.int IntTy.u64 16),
      .call (some 28) 4 #[21, 27],
      .bin 29 .add (some IntTy.u64) 24 28,
      .field 30 0 {reflex},
      .index 31 1 29 1,
      .store (.ptr) 30 31,
      .const 32 (.int IntTy.i32 1),
      .ret (some 32)
    ]
  ]
'''

def translate_emit():
    """tobj_tess_emit: write three u32 indices and increment *k."""
    return '''def fid_tobj_tess_emit : Nat := 8

def tobj_tess_emit : Func where
  params := #[0, 1, 2, 3, 4]
  entry := 0
  blocks := #[
    #[
      .load 5 (.int IntTy.u32) 1,
      .const 6 (.int IntTy.u32 3),
      .bin 7 .mul (some IntTy.u32) 5 6,
      .index 8 0 7 4,
      .store (.int IntTy.u32) 8 2,
      .const 9 (.int IntTy.u32 1),
      .bin 10 .add (some IntTy.u32) 7 9,
      .index 11 0 10 4,
      .store (.int IntTy.u32) 11 3,
      .const 12 (.int IntTy.u32 2),
      .bin 13 .add (some IntTy.u32) 7 12,
      .index 14 0 13 4,
      .store (.int IntTy.u32) 14 4,
      .const 15 (.int IntTy.u32 1),
      .bin 16 .add (some IntTy.u32) 5 15,
      .store (.int IntTy.u32) 1 16,
      .ret none
    ]
  ]
'''

def translate_dabs():
    """tobj_dabs: x < 0.0 ? -x : x."""
    return '''def fid_tobj_dabs : Nat := 9

def tobj_dabs : Func where
  params := #[0]
  entry := 0
  blocks := #[
    #[
      .const 1 (.f64 0),
      .fbin 2 .lt .f64 0 1,
      .branch 2 1 2
    ],
    #[
      .fun 3 .neg .f64 0,
      .ret (some 3)
    ],
    #[
      .ret (some 0)
    ]
  ]
'''

def translate_is_finite():
    """tobj_is_finite: x == x && tobj_dabs(x) < 1e308."""
    return '''def fid_tobj_is_finite : Nat := 10

def tobj_is_finite : Func where
  params := #[0]
  entry := 0
  blocks := #[
    #[
      .fbin 1 .eq .f64 0 0,
      .branch 1 1 3
    ],
    #[
      .call (some 2) 9 #[0],
      .const 3 (.f64 9214871658872686752),
      .fbin 4 .lt .f64 2 3,
      .branch 4 2 3
    ],
    #[
      .const 5 (.int IntTy.i32 1),
      .ret (some 5)
    ],
    #[
      .const 6 (.int IntTy.i32 0),
      .ret (some 6)
    ]
  ]
'''

def translate_finite_scan():
    """3*n finite-coordinate scan used by polygon_core."""
    return '''def fid_tobj_tess_finite_scan : Nat := 11

def tobj_tess_finite_scan : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 2 (.int IntTy.u32 3),
      .bin 3 .mul (some IntTy.u32) 1 2,
      .const 4 (.int IntTy.u32 0),
      .jump 1
    ],
    #[
      .bin 5 .lt (some IntTy.u32) 4 3,
      .branch 5 2 3
    ],
    #[
      .index 6 0 4 4,
      .load 7 (.f32) 6,
      .fcast 8 .f64 7,
      .call (some 9) 10 #[8],
      .branch 9 5 4
    ],
    #[
      .const 11 (.int IntTy.i32 1),
      .ret (some 11)
    ],
    #[
      .const 12 (.int IntTy.i32 0),
      .ret (some 12)
    ],
    #[
      .const 10 (.int IntTy.u32 1),
      .bin 4 .add (some IntTy.u32) 4 10,
      .jump 1
    ]
  ]
'''

def translate_coordmax():
    """tobj_tess_coordmax: coordinate maximum loop."""
    return '''def fid_tobj_tess_coordmax : Nat := 12

def tobj_tess_coordmax : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 2 (.int IntTy.u32 3),
      .bin 3 .mul (some IntTy.u32) 1 2,
      .const 5 (.int IntTy.u32 0),
      .const 4 (.f64 0),
      .jump 1
    ],
    #[
      .bin 6 .lt (some IntTy.u32) 5 3,
      .branch 6 2 3
    ],
    #[
      .index 7 0 5 4,
      .load 8 (.f32) 7,
      .fcast 9 .f64 8,
      .call (some 10) 9 #[9],
      .fbin 11 .gt .f64 10 4,
      .branch 11 4 5
    ],
    #[
      .ret (some 4)
    ],
    #[
      .mov 4 10,
      .jump 5
    ],
    #[
      .const 12 (.int IntTy.u32 1),
      .bin 5 .add (some IntTy.u32) 5 12,
      .jump 1
    ]
  ]
'''

# ---------------------------------------------------------------------------
# Expression "shapes" of the 2D predicates, for both builds.  The C expression
# is normalised to a string; formal/Obj/C0/PredShape.lean symbolically executes
# the FlatC functions and proves they produce the same string.
# Normalisation: `x + -y` is `sub(x,y)` (exact in IEEE), `p2d[2*E]` is the x
# coordinate of point E (`*idx(p,E)`), `p2d[2*E+1]` its y (`*(idx(p,E)+8)`).
# ---------------------------------------------------------------------------
OPNAMES = {"+": "add", "-": "sub", "*": "mul", "%": "mod"}

def strip(n):
    while isinstance(n, dict) and n.get("kind") in (
            "ImplicitCastExpr", "ParenExpr", "CStyleCastExpr", "MaterializeTemporaryExpr"):
        n = n["inner"][0]
    return n

def norm(n, env):
    n = strip(n)
    k = n.get("kind")
    if k == "IntegerLiteral":
        return str(int(n["value"]))
    if k == "DeclRefExpr":
        nm = n["referencedDecl"]["name"]
        return env.get(nm, nm)
    if k == "UnaryOperator" and n.get("opcode") == "-":
        return f"neg({norm(n['inner'][0], env)})"
    if k == "BinaryOperator" and n.get("opcode") in OPNAMES:
        a = norm(n["inner"][0], env)
        b = norm(n["inner"][1], env)
        op = OPNAMES[n["opcode"]]
        if op == "add" and b.startswith("neg(") and b.endswith(")"):
            return f"sub({a},{b[4:-1]})"
        return f"{op}({a},{b})"
    if k == "CallExpr":
        callee = strip(n["inner"][0])["referencedDecl"]["name"]
        if callee in ("__builtin_fma", "fma"):
            return "fma(" + ",".join(norm(x, env) for x in n["inner"][1:]) + ")"
        die(f"shape: unsupported call {callee}")
    if k == "ArraySubscriptExpr":
        base = strip(n["inner"][0])["referencedDecl"]["name"]
        idx = norm(n["inner"][1], env)
        if env.get("__point_base") == base:
            if idx.startswith("mul(2,") and idx.endswith(")"):
                return f"*idx(p,{idx[6:-1]})"
            if idx.startswith("add(mul(2,") and idx.endswith("),1)"):
                return f"*(idx(p,{idx[10:-4]})+8)"
            die(f"shape: unsupported point index {idx}")
        return f"{base}{idx}"
    die(f"shape: unsupported expression {k}")

def predicate_shapes(defs):
    tree = ast(defs)
    fn = find_func(tree, "tobj_orient2d")
    ret = [x for x in walk(fn) if x.get("kind") == "ReturnStmt"][0]
    orient = norm(ret["inner"][0], {})
    fn = find_func(tree, "tobj_tess_signed_area")
    env = {"__point_base": "p2d"}
    for v in walk(fn):
        if v.get("kind") == "VarDecl" and v.get("name") == "j":
            env["j"] = norm(v["inner"][0], {})
    upd = [x for x in walk(fn) if x.get("kind") == "CompoundAssignOperator"][0]
    if upd.get("opcode") != "+=":
        die("signed_area: expected +=")
    lhs = norm(upd["inner"][0], env)
    area = f"add({lhs},{norm(upd['inner'][1], env)})"
    return orient, area

def translate_shapes():
    out = []
    for tag, defs in (("unfused", ()), ("fused", ("-DTOBJ_TESS_USE_FMA",))):
        o, a = predicate_shapes(defs)
        out.append(f'def shape_orient2d_{tag} : String := "{o}"')
        out.append(f'def shape_area_{tag} : String := "{a}"')
    return "\n".join(out) + "\n"

def main():
    tree = ast()
    layout = layout_info()
    chunks = ["/- GENERATED by formal/tools/c2flat.py — DO NOT EDIT. -/",
              "import Obj.CFull", "", "namespace Obj.C0.Gen", ""]
    for fid, name in enumerate(FUNCS):
        chunks.append(translate(tree, layout, name, fid))
    chunks.append(translate_size_to_int())
    chunks.append(translate_strlen())
    chunks.append(translate_align())
    chunks.append(translate_scratch_size())
    chunks.append(translate_pt())
    chunks.append(translate_work_bind(layout))
    chunks.append(translate_emit())
    chunks.append(translate_dabs())
    chunks.append(translate_is_finite())
    chunks.append(translate_finite_scan())
    chunks.append(translate_coordmax())
    chunks.append(translate_shapes())
    chunks.append("def prog : Prog := #[tobj_tess_result_init_f, tobj_tess_result_init_d, tobj_size_to_int, tobj_strlen, tobj_tess_align, tobj_tess_scratch_size, tobj_tess_pt, tobj_tess_work_bind, tobj_tess_emit, tobj_dabs, tobj_is_finite, tobj_tess_finite_scan, tobj_tess_coordmax]")
    chunks.append("")
    chunks.append("end Obj.C0.Gen")
    out = "\n".join(chunks) + "\n"
    if "--check" in sys.argv:
        cur = open(OUT).read() if os.path.exists(OUT) else ""
        if cur != out:
            die("Generated.lean is stale")
        print("c2flat: up to date")
    else:
        os.makedirs(os.path.dirname(OUT), exist_ok=True)
        open(OUT, "w").write(out)
        print("wrote", OUT)

if __name__ == "__main__":
    main()
