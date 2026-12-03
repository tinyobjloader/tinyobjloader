# Goal: AST-light Lean formalization

Repository: `/home/syoyo/work/tinyobjloader`, branch `formal-e2e-verification`.

The old generated-MiniC proof stack in `formal/` was replaced because
unfolding large generated `Stmt.seq` trees caused Lean OOM/segfault failures.

New state:

- `formal/` is an AST-light Lean tree.
- Pure OBJ parser/topology/tessellation contracts are proved.
- Record decoding and a compact C0 IR (`Step`/`Runs`) are proved.
- `emit_face_f` and `tobj_tess_polygon_f` have pure status/result contracts.
- Raw-C refinement, `c2lean.py`, `Gen.lean`, `ExS`/`Hoare`, and the old
  `Obj/C/Proofs/**` stack were intentionally removed.
- C sources are unchanged and remain tested by `make -C tests check_c`,
  `tests/write_tester`, and `formal/tools/objdiff.sh`.

Validation commands:

```sh
cd formal
formal/tools/check.sh
formal/tools/objdiff.sh test.obj
cd ..
make -C tests check_c
./tests/write_tester
```

Hard constraints:

- no `sorry` / `admit`;
- no `mc_simp`, `maxHeartbeats`, `maxRecDepth`, `native_decide`, or `bv_decide`;
- no generated-AST unfolding;
- build under a hard memory cap.
