import Obj.C0.PolyTopUnified2
import Obj.C0.PolyUnified
import Obj.C0.N4Callable

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Append-based non-shadowing program for GAP 5. `n4CallableProg` is already
self-contained at base 0; appending it (and the renumbered n3 chain) cannot
shadow `polyTopProg`. Shift every internal `.call` fid by the append offset. -/

def shiftInstr (off : Nat) : Instr → Instr
  | .call dst fid args => .call dst (fid + off) args
  | i => i

def shiftFunc (off : Nat) (f : Func) : Func where
  params := f.params
  entry := f.entry
  blocks := f.blocks.map (fun bs => bs.map (shiftInstr off))

def n4off : Nat := polyTopProg.size + appendedN3.size

def appendedN4 : Prog := n4CallableProg.map (shiftFunc n4off)

def polyTopProg2U : Prog := polyTopProg ++ appendedN3 ++ appendedN4

def fid_n4Callable2 : Nat := n4off + n4TopProg.size

theorem appendedN4_length : appendedN4.size = n4CallableProg.size := by
  simp [appendedN4, Array.size_map]

theorem appendedN4_getFunc (k : Nat) :
    appendedN4.getFunc k = (n4CallableProg.getFunc k).map (shiftFunc n4off) := by
  simp [appendedN4, Prog.getFunc, Array.getElem?_map]

theorem n4CallableProg_getFunc_n4TopFunc :
    n4CallableProg.getFunc n4TopProg.size = some n4TopFunc := by
  simp [n4CallableProg, Prog.getFunc]

theorem appendedN4_n4TopFunc :
    appendedN4.getFunc n4TopProg.size = some (shiftFunc n4off n4TopFunc) := by
  rw [appendedN4_getFunc, n4CallableProg_getFunc_n4TopFunc]; rfl

theorem fid_n4Callable2_correct :
    polyTopProg2U.getFunc fid_n4Callable2 = some (shiftFunc n4off n4TopFunc) := by
  apply getFunc_append_shift
  exact appendedN4_n4TopFunc

/-- Appending cannot shadow `polyTopProg`; its prefix is preserved. -/
theorem polyTopProg2U_preserves :
    polyTopProg2U.take polyTopProg.size = polyTopProg := by
  simp [polyTopProg2U]

theorem shiftFunc_block (off : Nat) (fn : Func) (l : Nat) :
    Func.block (shiftFunc off fn) l = (Func.block fn l).map (shiftInstr off) := by
  unfold Func.block
  simp only [shiftFunc]
  rw [Array.getElem?_map]
  cases fn.blocks[l]? with
  | none => rfl
  | some b => simp

theorem getFunc_shiftAppend (p q : Prog) (f : Nat) (fn : Func)
    (hf : Prog.getFunc p f = some fn) :
    Prog.getFunc (q ++ p.map (shiftFunc q.size)) (f + q.size) = some (shiftFunc q.size fn) := by
  rw [Prog.getFunc] at hf ⊢
  rw [Array.getElem?_append_right (by omega)]
  simp only [Array.getElem?_map]
  rw [show f + q.size - q.size = f by omega]
  simp [hf]

theorem n4TopFunc_shifted_block0 :
    Func.block (shiftFunc n4off n4TopFunc) 0 =
      (Func.block n4TopFunc 0).map (shiftInstr n4off) :=
  shiftFunc_block n4off n4TopFunc 0

theorem shiftFunc_params (off : Nat) (fn : Func) : (shiftFunc off fn).params = fn.params := rfl
theorem shiftFunc_entry (off : Nat) (fn : Func) : (shiftFunc off fn).entry = fn.entry := rfl
theorem shiftFunc_blocks_size (off : Nat) (fn : Func) : (shiftFunc off fn).blocks.size = fn.blocks.size := by
  simp [shiftFunc]

theorem n4CallableProg_getFunc_orient2d :
    Prog.getFunc n4CallableProg fid_orient_top = some orient2dFunc := by
  simp [n4CallableProg, n4TopProg, fid_orient_top, fid_n4Callable, Prog.getFunc]

theorem appendedN4_getFunc_orient2d :
    Prog.getFunc appendedN4 fid_orient_top = some (shiftFunc n4off orient2dFunc) := by
  rw [appendedN4_getFunc, n4CallableProg_getFunc_orient2d]; rfl

theorem polyTopProg2U_getFunc_orient2d :
    Prog.getFunc polyTopProg2U (fid_orient_top + n4off) =
      some (shiftFunc n4off orient2dFunc) := by
  rw [show fid_orient_top + n4off = n4off + fid_orient_top by omega]
  apply getFunc_append_shift
  exact appendedN4_getFunc_orient2d


theorem appendedN3_getFunc_n3Full :
    Prog.getFunc appendedN3 4 = some n3FullFuncU2 := by
  simp [appendedN3, Prog.getFunc]

theorem polyTopProg2U_getFunc_n3Full :
    Prog.getFunc polyTopProg2U (p2off + 4) = some n3FullFuncU2 := by
  have h : Prog.getFunc (polyTopProg ++ appendedN3) (p2off + 4) =
      some n3FullFuncU2 := by
    apply getFunc_append_shift
    exact appendedN3_getFunc_n3Full
  apply getFunc_append_left
  · simp [n4off, p2off, appendedN3]
  · exact h

/-- `polyTopFunc` with the n==4 (block 3) and n==3 (block 5) stubs replaced by
calls to the appended renumbered n4/n3 callables. -/
def polyTopFunc2 : Func where
  params := polyTopFunc.params
  entry := polyTopFunc.entry
  blocks := (polyTopFunc.blocks.set 3
    ([.call none fid_n4Callable2 n4TopFunc.params, .ret none].toArray)).set 5
    ([.call none (p2off + 4) n3FullFuncU2.params, .ret none].toArray)

def polyTopProg2F : Prog := polyTopProg2U ++ #[polyTopFunc2]

def fid_polyTop2 : Nat := polyTopProg2U.size

theorem polyTopFunc2_params : polyTopFunc2.params = polyTopFunc.params := rfl
theorem polyTopFunc2_block3 :
    Func.block polyTopFunc2 3 = [.call none fid_n4Callable2 n4TopFunc.params, .ret none] := by
  simp [polyTopFunc2, Func.block]
theorem polyTopFunc2_block5 :
    Func.block polyTopFunc2 5 = [.call none (p2off + 4) n3FullFuncU2.params, .ret none] := by
  simp [polyTopFunc2, Func.block]
theorem fid_polyTop2_correct :
    Prog.getFunc polyTopProg2F fid_polyTop2 = some polyTopFunc2 := by
  simp [polyTopProg2F, fid_polyTop2, Prog.getFunc]

theorem polyTopFunc2_block0 : Func.block polyTopFunc2 0 = Func.block polyTopFunc 0 := by
  simp [polyTopFunc2, Func.block]
theorem polyTopFunc2_block1 : Func.block polyTopFunc2 1 = Func.block polyTopFunc 1 := by
  simp [polyTopFunc2, Func.block]
theorem polyTopFunc2_block2 : Func.block polyTopFunc2 2 = Func.block polyTopFunc 2 := by
  simp [polyTopFunc2, Func.block]
theorem polyTopFunc2_block4 : Func.block polyTopFunc2 4 = Func.block polyTopFunc 4 := by
  simp [polyTopFunc2, Func.block]
theorem polyTopFunc2_block6 : Func.block polyTopFunc2 6 = Func.block polyTopFunc 6 := by
  simp [polyTopFunc2, Func.block]

theorem polyTopProg2F_preserves :
    polyTopProg2F.take polyTopProg.size = polyTopProg := by
  simp [polyTopProg2F, polyTopProg2U]

theorem polyTopProg2F_getFunc_polyTop2 :
    Prog.getFunc polyTopProg2F fid_polyTop2 = some polyTopFunc2 :=
  fid_polyTop2_correct

theorem polyTopProg2F_getFunc_polyTop :
    Prog.getFunc polyTopProg2F fid_polyTop = some polyTopFunc := by
  have hb0 : fid_polyTop < polyTopProg.size := by
    simp only [polyTopProg, fid_polyTop, Array.size_append, Array.size_singleton]; omega
  have h0 : Prog.getFunc polyTopProg fid_polyTop = some polyTopFunc := fid_polyTop_correct
  have h1 : Prog.getFunc (polyTopProg ++ appendedN3) fid_polyTop = some polyTopFunc :=
    getFunc_append_left hb0 h0
  have h2 : Prog.getFunc polyTopProg2U fid_polyTop = some polyTopFunc :=
    getFunc_append_left (p := polyTopProg ++ appendedN3) (q := appendedN4)
      (by rw [Array.size_append]; omega) h1
  exact getFunc_append_left (p := polyTopProg2U) (q := #[polyTopFunc2])
    (by rw [show polyTopProg2U = polyTopProg ++ appendedN3 ++ appendedN4 from rfl,
          Array.size_append, Array.size_append]; omega) h2

end Obj.C0
