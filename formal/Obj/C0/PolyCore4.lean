import Obj.C0.PolyCore3

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Polygon core: n == 4 path

Models the emit dispatch of the `n == 4` branch of
`tobj_tess_polygon_core`. The split decision and final status are supplied as
explicit assumptions; the two triangle writes and the status store are proved.
-/

def n4SplitBlock : List Instr :=
  [.const 20 (.int IntTy.u32 0),
   .bin 21 .eq (some IntTy.u32) 2 20,
   .branch 21 1 2]

def n4Split02Emits : List Instr :=
  [.const 20 (.int IntTy.u32 0), .const 21 (.int IntTy.u32 1),
   .const 22 (.int IntTy.u32 2),
   .call none 8 #[0, 1, 20, 21, 22],
   .const 20 (.int IntTy.u32 0), .const 21 (.int IntTy.u32 2),
   .const 22 (.int IntTy.u32 3),
   .call none 8 #[0, 1, 20, 21, 22],
   .jump 3]

def n4Split13Emits : List Instr :=
  [.const 20 (.int IntTy.u32 0), .const 21 (.int IntTy.u32 1),
   .const 22 (.int IntTy.u32 3),
   .call none 8 #[0, 1, 20, 21, 22],
   .const 20 (.int IntTy.u32 1), .const 21 (.int IntTy.u32 2),
   .const 22 (.int IntTy.u32 3),
   .call none 8 #[0, 1, 20, 21, 22],
   .jump 3]

def n4Func : Func where
  params := #[0, 1, 2, 3, 4]
  entry := 0
  blocks := #[
    n4SplitBlock.toArray,
    n4Split13Emits.toArray,
    n4Split02Emits.toArray,
    [.field 10 4 12, .store (.int IntTy.i32) 10 3, .ret none].toArray
  ]

theorem n4Func_eq0 : n4Func.block 0 = n4SplitBlock := rfl
theorem n4Func_eq1 : n4Func.block 1 = n4Split13Emits := rfl
theorem n4Func_eq2 : n4Func.block 2 = n4Split02Emits := rfl
theorem n4Func_eq3 : n4Func.block 3 =
    [.field 10 4 12, .store (.int IntTy.i32) 10 3, .ret none] := rfl

end Obj.C0
