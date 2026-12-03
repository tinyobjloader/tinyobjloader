import Obj.CMem

/-!
# Complete atomic C0 semantics for memory and arithmetic

This module extends the small `Step` relation in `FlatC` with typed loads,
stores, byte offsets, array indexing, integer arithmetic and casts. It is a
proof-oriented relation: instructions are atomic and there is no generated AST.
-/
namespace Obj.C0

namespace IntTy

def modulus (t : IntTy) : Nat := 2 ^ t.width
def minVal (t : IntTy) : Int := if t.signed then -((2 : Int) ^ (t.width - 1)) else 0
def maxVal (t : IntTy) : Int :=
  if t.signed then (2 : Int) ^ (t.width - 1) - 1 else (t.modulus : Int) - 1
def toInt (t : IntTy) (n : Nat) : Int :=
  if t.signed && n ≥ 2 ^ (t.width - 1) then (n : Int) - (t.modulus : Int) else (n : Int)
def wrap (t : IntTy) (z : Int) : Nat := (z % (t.modulus : Int)).toNat
def inRange (t : IntTy) (z : Int) : Bool :=
  decide (t.minVal ≤ z) && decide (z ≤ t.maxVal)

end IntTy

namespace Memory

def load (m : Mem) (ty : Ty) : Val → Res Val
  | .ptr b o =>
      match ty with
      | .int t =>
          match readBytes m b o t.bytes with
          | .ok bs => .ok (.int t (decodeLE bs))
          | .ub => .ub
          | .timeout => .timeout
      | .ptr =>
          match readBytes m b o 8 with
          | .ok bs => .ok (if decodeLE bs = 0 then .null else
              .ptr ((decodeLE bs - 1) / 4294967296) ((decodeLE bs - 1) % 4294967296))
          | .ub => .ub
          | .timeout => .timeout
      | .f64 =>
          match readBytes m b o 8 with
          | .ok bs => .ok (.f64 (decodeLE bs))
          | .ub => .ub
          | .timeout => .timeout
      | .f32 =>
          match readBytes m b o 4 with
          | .ok bs => .ok (.f32 (decodeLE bs))
          | .ub => .ub
          | .timeout => .timeout
      | .unit => .ub
  | _ => .ub

def store (m : Mem) (ty : Ty) : Val → Val → Res Mem
  | .ptr b o, .int t n =>
      if ty = .int t then writeBytes m b o (encodeLE t.bytes n) else .ub
  | .ptr b o, .ptr b' o' =>
      if ty = .ptr then writeBytes m b o (encodeLE 8 (1 + b' * 4294967296 + o')) else .ub
  | .ptr b o, .null =>
      if ty = .ptr then writeBytes m b o (encodeLE 8 0) else .ub
  | .ptr b o, .f64 bits =>
      if ty = .f64 then writeBytes m b o (encodeLE 8 bits) else .ub
  | .ptr b o, .f32 bits =>
      if ty = .f32 then writeBytes m b o (encodeLE 4 bits) else .ub
  | _, _ => .ub

def ptrAddN (m : Mem) (p : Val) (k : Nat) : Res Val :=
  match p with
  | .ptr b o =>
      match m b with
      | none => .ub
      | some blk => if o + k ≤ blk.length then .ok (.ptr b (o + k)) else .ub
  | .null => if k = 0 then .ok .null else .ub
  | _ => .ub

def ptrAdd (m : Mem) (p : Val) (k : Int) : Res Val :=
  match p with
  | .ptr b o =>
      match m b with
      | none => .ub
      | some blk =>
          if 0 ≤ (o : Int) + k ∧ (o : Int) + k ≤ blk.length then
            .ok (.ptr b ((o : Int) + k).toNat)
          else .ub
  | .null => if k = 0 then .ok .null else .ub
  | _ => .ub

def arith (t : IntTy) (z : Int) : Res Val :=
  if t.signed then
    if t.inRange z then .ok (.int t (t.wrap z)) else .ub
  else .ok (.int t (t.wrap z))

def intOf (t : IntTy) : Val → Res Nat
  | .int t' n => if t = t' then .ok n else .ub
  | _ => .ub

def boolVal (b : Bool) : Val := .int IntTy.i32 (if b then 1 else 0)

def cmp (op : BinOp) (a b : Nat) : Bool :=
  match op with
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b
  | .eq => a = b
  | .ne => a ≠ b
  | _ => false

def truthy : Val → Res Bool
  | .int _ n => .ok (n ≠ 0)
  | .ptr _ _ => .ok true
  | .null => .ok false
  | .f64 _ => .ub
  | .f32 _ => .ub
  | .unit => .ub

def evalBin (op : BinOp) (t : Option IntTy) (a b : Val) : Res Val :=
  match t, a, b with
  | some ty, .int ta x, .int tb y =>
      if ta = ty ∧ tb = ty then
        match op with
        | .add => arith ty ((ty.toInt x) + (ty.toInt y))
        | .sub => arith ty ((ty.toInt x) - (ty.toInt y))
        | .mul => arith ty ((ty.toInt x) * (ty.toInt y))
        | .div => if y = 0 then .ub else arith ty ((ty.toInt x) / (ty.toInt y))
        | .mod => if y = 0 then .ub else arith ty ((ty.toInt x) % (ty.toInt y))
        | .shl => if y < ty.width then .ok (.int ty ((x <<< y) % ty.modulus)) else .ub
        | .shr => if y < ty.width then .ok (.int ty (x >>> y)) else .ub
        | .band => .ok (.int ty (x &&& y))
        | .bor => .ok (.int ty (x ||| y))
        | .bxor => .ok (.int ty (x ^^^ y))
        | .lt => .ok (boolVal (ty.toInt x < ty.toInt y))
        | .le => .ok (boolVal (ty.toInt x ≤ ty.toInt y))
        | .gt => .ok (boolVal (ty.toInt x > ty.toInt y))
        | .ge => .ok (boolVal (ty.toInt x ≥ ty.toInt y))
        | .eq => .ok (boolVal (x = y))
        | .ne => .ok (boolVal (x ≠ y))
      else .ub
  | none, _, _ => .ub
  | _, _, _ => .ub

def evalUn (op : UnOp) (t : IntTy) (v : Val) : Res Val :=
  match v with
  | .int tv n =>
      if tv = t then
        match op with
        | .neg => arith t (-(t.toInt n))
        | .bnot => .ok (.int t ((t.modulus - 1) - n))
        | .lnot => .ok (boolVal (n = 0))
      else .ub
  | _ => .ub

def evalCast (t : IntTy) (v : Val) : Res Val :=
  match v with
  | .int _ n => .ok (.int t (t.wrap (n : Int)))
  | _ => .ub


def f64Of (bits : Nat) : Float := Float.ofBits (UInt64.ofNat bits)
def f64Bits (x : Float) : Nat := (Float.toBits x).toNat
def f32Of (bits : Nat) : Float32 := Float32.ofBits (UInt32.ofNat bits)
def f32Bits (x : Float32) : Nat := (Float32.toBits x).toNat

def fcmp (op : BinOp) (x y : Float) : Val :=
  match op with
  | .lt => boolVal (Float.lt x y)
  | .le => boolVal (Float.le x y)
  | .gt => boolVal (Float.lt y x)
  | .ge => boolVal (Float.le y x)
  | .eq => boolVal (x == y)
  | .ne => boolVal (x != y)
  | _ => .unit

def fcmp32 (op : BinOp) (x y : Float32) : Val :=
  match op with
  | .lt => boolVal (Float32.lt x y)
  | .le => boolVal (Float32.le x y)
  | .gt => boolVal (Float32.lt y x)
  | .ge => boolVal (Float32.le y x)
  | .eq => boolVal (x == y)
  | .ne => boolVal (x != y)
  | _ => .unit

def evalFBin (t : FloatTy) (op : BinOp) : Val → Val → Res Val
  | .f64 x, .f64 y =>
      let x := f64Of x
      let y := f64Of y
      match op with
      | .add => .ok (.f64 (f64Bits (Float.add x y)))
      | .sub => .ok (.f64 (f64Bits (Float.sub x y)))
      | .mul => .ok (.f64 (f64Bits (Float.mul x y)))
      | .div => .ok (.f64 (f64Bits (Float.div x y)))
      | .lt | .le | .gt | .ge | .eq | .ne => .ok (fcmp op x y)
      | _ => .ub
  | .f32 x, .f32 y =>
      let x := f32Of x
      let y := f32Of y
      match op with
      | .add => .ok (.f32 (f32Bits (Float32.add x y)))
      | .sub => .ok (.f32 (f32Bits (Float32.sub x y)))
      | .mul => .ok (.f32 (f32Bits (Float32.mul x y)))
      | .div => .ok (.f32 (f32Bits (Float32.div x y)))
      | .lt | .le | .gt | .ge | .eq | .ne => .ok (fcmp32 op x y)
      | _ => .ub
  | _, _ => .ub

def evalFma : Val → Val → Val → Res Val
  | .f64 x, .f64 y, .f64 z =>
      .ok (.f64 (f64Bits (Float.fma (f64Of x) (f64Of y) (f64Of z))))
  | _, _, _ => .ub

def evalFUn (t : FloatTy) (op : UnOp) : Val → Res Val
  | .f64 x =>
      let x := f64Of x
      match op with
      | .neg => .ok (.f64 (f64Bits (Float.neg x)))
      | .lnot => .ok (boolVal (x == 0.0))
      | .bnot => .ub
  | .f32 x =>
      let x := f32Of x
      match op with
      | .neg => .ok (.f32 (f32Bits (Float32.neg x)))
      | .lnot => .ok (boolVal (x == 0.0))
      | .bnot => .ub
  | _ => .ub

def evalFCast (t : FloatTy) : Val → Res Val
  | .f64 x => if t = .f64 then .ok (.f64 x) else .ok (.f32 (f32Bits (Float.toFloat32 (f64Of x))))
  | .f32 x => if t = .f32 then .ok (.f32 x) else .ok (.f64 (f64Bits (Float32.toFloat (f32Of x))))
  | .int it n =>
      let z : Float := Float.ofInt (it.toInt n)
      if t = .f64 then .ok (.f64 (f64Bits z))
      else .ok (.f32 (f32Bits (Float.toFloat32 z)))
  | _ => .ub

end Memory

/-- Atomic instruction relation including typed memory and arithmetic. -/
inductive StepF : Prog → State → Instr → Outcome → State → Prop where
  | skip {p s} : StepF p s .skip .normal s
  | const {p s dst v} : StepF p s (.const dst v) .normal { s with locals := s.locals.upd dst v }
  | mov {p s dst src v} (h : s.locals src = some v) :
      StepF p s (.mov dst src) .normal { s with locals := s.locals.upd dst v }
  | load {p s dst ty addr pv v} (ha : s.locals addr = some pv)
      (hl : Memory.load s.mem ty pv = .ok v) :
      StepF p s (.load dst ty addr) .normal { s with locals := s.locals.upd dst v }
  | store {p s ty addr src pv v m'} (ha : s.locals addr = some pv)
      (hv : s.locals src = some v) (hro : s.ro = false)
      (hs : Memory.store s.mem ty pv v = .ok m') :
      StepF p s (.store ty addr src) .normal { s with mem := m' }
  | field {p s dst src pv p'} (hs : s.locals src = some pv)
      (hf : Memory.ptrAddN s.mem pv off = .ok p') :
      StepF p s (.field dst src off) .normal { s with locals := s.locals.upd dst p' }
  | index {p s dst base idx pb t n p'} (hb : s.locals base = some pb)
      (hi : s.locals idx = some (.int t n))
      (hf : Memory.ptrAddN s.mem pb (n * elem) = .ok p') :
      StepF p s (.index dst base idx elem) .normal { s with locals := s.locals.upd dst p' }
  | bin {p s dst op a b va vb v} (ha : s.locals a = some va)
      (hb : s.locals b = some vb) (hv : Memory.evalBin op t va vb = .ok v) :
      StepF p s (.bin dst op t a b) .normal { s with locals := s.locals.upd dst v }
  | un {p s dst op t src va v} (ha : s.locals src = some va)
      (hv : Memory.evalUn op t va = .ok v) :
      StepF p s (.un dst op t src) .normal { s with locals := s.locals.upd dst v }
  | cast {p s dst t src va v} (ha : s.locals src = some va)
      (hv : Memory.evalCast t va = .ok v) :
      StepF p s (.cast dst t src) .normal { s with locals := s.locals.upd dst v }
  | fbin {p s dst op t a b va vb v} (ha : s.locals a = some va)
      (hb : s.locals b = some vb) (hv : Memory.evalFBin t op va vb = .ok v) :
      StepF p s (.fbin dst op t a b) .normal { s with locals := s.locals.upd dst v }
  | fun {p s dst op t src va v} (ha : s.locals src = some va)
      (hv : Memory.evalFUn t op va = .ok v) :
      StepF p s (.fun dst op t src) .normal { s with locals := s.locals.upd dst v }
  | fcast {p s dst t src va v} (ha : s.locals src = some va)
      (hv : Memory.evalFCast t va = .ok v) :
      StepF p s (.fcast dst t src) .normal { s with locals := s.locals.upd dst v }
  | ffma {p s dst a b c va vb vc v} (ha : s.locals a = some va)
      (hb : s.locals b = some vb) (hc : s.locals c = some vc)
      (hv : Memory.evalFma va vb vc = .ok v) :
      StepF p s (.ffma dst a b c) .normal { s with locals := s.locals.upd dst v }
  | jump {p s target} : StepF p s (.jump target) (.jump target) s
  | branch {p s cond ifTrue ifFalse v b}
      (hv : s.locals cond = some v) (hb : Memory.truthy v = .ok b) :
      StepF p s (.branch cond ifTrue ifFalse) (.jump (if b then ifTrue else ifFalse)) s
  | retNone {p s} : StepF p s (.ret none) (.ret none) s
  | retSome {p s r v} (h : s.locals r = some v) :
      StepF p s (.ret (some r)) (.ret (some v)) s
  | brk {p s} : StepF p s .brk .brk s
  | cont {p s} : StepF p s .cont .cont s

inductive RunsF : Prog → State → List Instr → Outcome → State → Prop where
  | nil {p s} : RunsF p s [] .normal s
  | step {p s s' s'' ins rest o}
      (h : StepF p s ins .normal s')
      (t : RunsF p s' rest o s'') :
      RunsF p s (ins :: rest) o s''
  | stop {p s s' ins rest o}
      (h : StepF p s ins o s') (ho : o ≠ .normal) :
      RunsF p s (ins :: rest) o s'

namespace RunsF

@[simp] theorem nil_normal {p : Prog} {s : State} : RunsF p s [] .normal s := RunsF.nil

theorem step_singleton {p s s' ins}
    (h : StepF p s ins .normal s') : RunsF p s [ins] .normal s' :=
  RunsF.step h RunsF.nil

theorem append_normal {p s xs s'} (hx : RunsF p s xs .normal s') :
    ∀ {ys s'' o}, RunsF p s' ys o s'' → RunsF p s (xs ++ ys) o s'' := by
  induction xs generalizing s with
  | nil =>
      intro ys s'' o hy
      cases hx
      exact hy
  | cons x xs ih =>
      intro ys s'' o hy
      cases hx with
      | step h t => exact RunsF.step h (ih t hy)
      | stop h ho => exact (ho rfl).elim

end RunsF


namespace Func

/-- The instruction list of a basic block, or `[]` if absent. -/
def block (fn : Func) (l : Label) : List Instr :=
  match fn.blocks[l]? with
  | some b => b.toList
  | none => []

end Func

/-- Execute one C0 function from a basic-block label. -/
inductive BlockRuns : Prog → State → Func → Label → Outcome → State → Prop where
  | normal {p s fn l s' o s''}
      (h : RunsF p s (fn.block l) .normal s')
      (rest : BlockRuns p s' fn (l + 1) o s'') :
      BlockRuns p s fn l o s''
  | jump {p s fn l l' s' o s''}
      (h : RunsF p s (fn.block l) (.jump l') s')
      (rest : BlockRuns p s' fn l' o s'') :
      BlockRuns p s fn l o s''
  | ret {p s fn l v s'} (h : RunsF p s (fn.block l) (.ret v) s') :
      BlockRuns p s fn l (.ret v) s'
  | brk {p s fn l s'} (h : RunsF p s (fn.block l) .brk s') :
      BlockRuns p s fn l .brk s'
  | cont {p s fn l s'} (h : RunsF p s (fn.block l) .cont s') :
      BlockRuns p s fn l .cont s'

end Obj.C0
