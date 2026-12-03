import Obj.C0.PolyTopAppended
import Obj.C0.N3Compose

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! A parallel appended n3 chain on `polyTopProg`, shifted by
`polyTopProg.size`. Appending cannot disturb `polyTopProg`'s fids, so the
n>=5 case and all existing proofs in `polyTopProg` are preserved. -/

def p2off : Nat := polyTopProg.size

def scale6FuncU2 : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.call (some 6) 9 #[0], .call (some 7) 9 #[1], .call (some 8) 9 #[2],
     .call (some 9) 9 #[3], .call (some 10) 9 #[4], .call (some 11) 9 #[5],
     .call (some 12) (p2off + 0) #[6, 7], .call (some 13) (p2off + 0) #[12, 8],
     .call (some 14) (p2off + 0) #[13, 9], .call (some 15) (p2off + 0) #[14, 10],
     .call (some 16) (p2off + 0) #[15, 11], .ret (some 16)].toArray]

def n3ComputeNoRetU2 : List Instr :=
  loadP2d6 ++
  [.call (some 16) (p2off + 2) #[10, 11, 12, 13, 14, 15],
   .call (some 17) 9 #[16],
   .call (some 18) (p2off + 1) #[10, 11, 12, 13, 14, 15],
   .fbin 19 .mul .f64 18 18,
   .const 20 (.f64 relBits),
   .fbin 21 .mul .f64 19 20]

def n3FullFuncU2 : Func where
  params := #[0, 1, 2, 30]
  entry := 0
  blocks := #[
    ((n3ComputeNoRetU2 ++
      [.mov 6 17, .mov 7 21,
       .const 2 (.int IntTy.u32 0), .const 3 (.int IntTy.u32 1),
       .const 4 (.int IntTy.u32 2), .mov 5 30, .jump 1]) : List Instr).toArray,
    ([.call none 8 #[0, 1, 2, 3, 4], .jump 2] : List Instr).toArray,
    ([.fbin 31 .lt .f64 7 6, .branch 31 3 4] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusOK), .jump 5] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusDeg), .jump 5] : List Instr).toArray,
    ([.field 33 5 12, .store (.int IntTy.i32) 33 32, .ret none] : List Instr).toArray
  ]

def appendedN3 : Prog := #[flatFmaxFunc, scale6FuncU2, orient2dFunc, n3Func, n3FullFuncU2]
def polyTopProg2 : Prog := polyTopProg ++ appendedN3
def fid_n3Callable2 : Nat := p2off + 4

theorem n3FullFuncU2_eq1 : n3FullFuncU2.block 1 = [.call none 8 #[0, 1, 2, 3, 4], .jump 2] := rfl
theorem n3FullFuncU2_eq2 : n3FullFuncU2.block 2 = [.fbin 31 .lt .f64 7 6, .branch 31 3 4] := rfl
theorem n3FullFuncU2_eq3 : n3FullFuncU2.block 3 = [.const 32 (.int IntTy.i32 polyStatusOK), .jump 5] := rfl
theorem n3FullFuncU2_eq4 : n3FullFuncU2.block 4 = [.const 32 (.int IntTy.i32 polyStatusDeg), .jump 5] := rfl
theorem n3FullFuncU2_eq5 : n3FullFuncU2.block 5 = [.field 33 5 12, .store (.int IntTy.i32) 33 32, .ret none] := rfl

theorem fid_flatFmax2_correct :
    polyTopProg2.getFunc (p2off + 0) = some flatFmaxFunc := by
  simp [polyTopProg2, p2off, appendedN3, Prog.getFunc, Array.getElem?_append_right]
theorem fid_scale6_2_correct :
    polyTopProg2.getFunc (p2off + 1) = some scale6FuncU2 := by
  simp [polyTopProg2, p2off, appendedN3, Prog.getFunc, Array.getElem?_append_right]
theorem fid_orient2d_2_correct :
    polyTopProg2.getFunc (p2off + 2) = some orient2dFunc := by
  simp [polyTopProg2, p2off, appendedN3, Prog.getFunc, Array.getElem?_append_right]
theorem fid_n3Callable2_correct :
    polyTopProg2.getFunc fid_n3Callable2 = some n3FullFuncU2 := by
  simp [polyTopProg2, p2off, appendedN3, fid_n3Callable2, Prog.getFunc, Array.getElem?_append_right]



end Obj.C0
