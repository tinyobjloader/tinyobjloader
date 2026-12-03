import Obj.C0.Generated
import Obj.CMem

set_option linter.unusedSimpArgs false

/-!
# Raw FlatC refinement of `tobj_tess_pt`

`tobj_tess_pt(w, i)` loads `w->p2d` and returns `&w->p2d[2*i]`.  The proof
covers the member load, the 32-bit index arithmetic and the byte-scaled
pointer addition.
-/
namespace Obj.C0

open Obj.C0.Gen

def ptK (i : Nat) : Nat := IntTy.wrap IntTy.u32 ((i : Int) * 2)

def ptM (pb po i : Nat) : Val := .ptr pb (po + ptK i * 8)

def ptB : List Instr :=
  [.field 2 0 0,
   .load 3 (.ptr) 2,
   .const 4 (.int IntTy.u32 2),
   .bin 5 .mul (some IntTy.u32) 1 4,
   .index 6 3 5 8,
   .ret (some 6)]

theorem ptB_eq : tobj_tess_pt.block 0 = ptB := rfl

theorem tobj_tess_pt_refines
    (s : State) (wb wo pb po i : Nat) (W P : Block)
    (h0 : s.locals 0 = some (.ptr wb wo))
    (h1 : s.locals 1 = some (.int IntTy.u32 i))
    (hw : s.mem wb = some W) (hlenw : wo ≤ W.length)
    (hload : Memory.load s.mem .ptr (.ptr wb wo) = .ok (.ptr pb po))
    (hp : s.mem pb = some P)
    (hbound : po + ptK i * 8 ≤ P.length) :
    ∃ sF, BlockRuns prog s tobj_tess_pt 0
      (.ret (some (ptM pb po i))) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr wb wo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.int IntTy.u32 2) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 (ptK i)) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (ptM pb po i) }
  have hfield : StepF prog s (.field 2 0 0) .normal s1 := by
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb wo)
    · exact h0
    · simp [Memory.ptrAddN, hw, hlenw]
  have hld : StepF prog s1 (.load 3 (.ptr) 2) .normal s2 := by
    apply StepF.load (pv := .ptr wb wo) (v := .ptr pb po)
    · simp [s1, Locals.upd]
    · exact hload
  have hc : StepF prog s2 (.const 4 (.int IntTy.u32 2)) .normal s3 := StepF.const
  have hmul : StepF prog s3 (.bin 5 .mul (some IntTy.u32) 1 4) .normal s4 := by
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (ptK i))
    · simp [s3, s2, s1, Locals.upd, h1]
    · simp [s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, ptK]
  have hidx : StepF prog s4 (.index 6 3 5 8) .normal s5 := by
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := ptK i)
      (p' := ptM pb po i)
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [s4, s3, s2, s1, Memory.ptrAddN, hp, hbound, ptM]
  have hret : StepF prog s5 (.ret (some 6)) (.ret (some (ptM pb po i))) s5 := by
    apply StepF.retSome
    simp [s5, s4, s3, s2, s1, Locals.upd]
  have hrun : RunsF prog s ptB (.ret (some (ptM pb po i))) s5 := by
    unfold ptB
    exact RunsF.step hfield (RunsF.step hld (RunsF.step hc
      (RunsF.step hmul (RunsF.step hidx (RunsF.stop hret (by simp))))))
  refine ⟨s5, BlockRuns.ret ?_⟩
  simpa [ptB_eq] using hrun

end Obj.C0
