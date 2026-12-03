import Obj.C0.Generated
import Obj.CCall

/-!
# Raw FlatC refinement of `tobj_dabs`

This is the first floating-point C0 refinement. It exercises the new
`fbin`, `fun`, and float-typed value semantics.
-/
namespace Obj.C0

open Obj.C0.Gen

def dabsM (x : Nat) : Nat :=
  let fx := Memory.f64Of x
  let zero := Memory.f64Of 0
  if Float.lt fx zero then Memory.f64Bits (Float.neg fx) else x

def dabsB : List Instr :=
  [.const 1 (.f64 0),
   .fbin 2 .lt .f64 0 1,
   .branch 2 1 2]

theorem dabsB_eq : tobj_dabs.block 0 = dabsB := rfl

theorem tobj_dabs_refines
    (s : State) (x : Nat)
    (h0 : s.locals 0 = some (.f64 x)) :
    ∃ sF, BlockRuns prog s tobj_dabs 0
      (.ret (some (.f64 (dabsM x)))) sF ∧ sF.mem = s.mem := by
  by_cases hlt : Float.lt (Memory.f64Of x) (Memory.f64Of 0)
  · let s1 : State := { s with locals := s.locals.upd 1 (.f64 0) }
    let s2 : State := { s1 with locals := s1.locals.upd 2 (.int IntTy.i32 1) }
    let s3 : State := { s2 with locals := s2.locals.upd 3 (.f64 (dabsM x)) }
    have h1 : StepF prog s (.const 1 (.f64 0)) .normal s1 := StepF.const
    have h2 : StepF prog s1 (.fbin 2 .lt .f64 0 1) .normal s2 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 0) (v := .int IntTy.i32 1)
      · simp [s1, Locals.upd, h0]
      · simp [s1, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF prog s2 (.branch 2 1 2) (.jump 1) s2 := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [s2, s1, Locals.upd]
      · simp [Memory.truthy]
    have hfun : StepF prog s2 (.fun 3 .neg .f64 0) .normal s3 := by
      apply StepF.fun (va := .f64 x) (v := .f64 (dabsM x))
      · simp [s2, s1, Locals.upd, h0]
      · simp [Memory.evalFUn, dabsM, hlt]
    have hret : StepF prog s3 (.ret (some 3)) (.ret (some (.f64 (dabsM x)))) s3 := by
      apply StepF.retSome
      simp [s3, s2, s1, Locals.upd]
    have hrun0 : RunsF prog s dabsB (.jump 1) s2 := by
      unfold dabsB
      exact RunsF.step h1 (RunsF.step h2 (RunsF.stop hbr (by simp)))
    have hrun1 : RunsF prog s2 (tobj_dabs.block 1)
        (.ret (some (.f64 (dabsM x)))) s3 := by
      simp [tobj_dabs, Func.block]
      exact RunsF.step hfun (RunsF.stop hret (by simp))
    refine ⟨s3, BlockRuns.jump ?_ (BlockRuns.ret hrun1), ?_⟩
    · simpa [dabsB_eq] using hrun0
    · simp [s3, s2, s1]
  · let s1 : State := { s with locals := s.locals.upd 1 (.f64 0) }
    let s2 : State := { s1 with locals := s1.locals.upd 2 (.int IntTy.i32 0) }
    have h1 : StepF prog s (.const 1 (.f64 0)) .normal s1 := StepF.const
    have h2 : StepF prog s1 (.fbin 2 .lt .f64 0 1) .normal s2 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 0) (v := .int IntTy.i32 0)
      · simp [s1, Locals.upd, h0]
      · simp [s1, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF prog s2 (.branch 2 1 2) (.jump 2) s2 := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [s2, s1, Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF prog s2 (.ret (some 0)) (.ret (some (.f64 x))) s2 := by
      apply StepF.retSome
      simp [s2, s1, Locals.upd, h0]
    have hrun0 : RunsF prog s dabsB (.jump 2) s2 := by
      unfold dabsB
      exact RunsF.step h1 (RunsF.step h2 (RunsF.stop hbr (by simp)))
    have hrun2 : RunsF prog s2 (tobj_dabs.block 2)
        (.ret (some (.f64 (dabsM x)))) s2 := by
      have hd : dabsM x = x := by simp [dabsM, hlt]
      simp [tobj_dabs, Func.block]
      simpa [hd] using RunsF.stop hret (by simp)
    refine ⟨s2, BlockRuns.jump ?_ (BlockRuns.ret hrun2), ?_⟩
    · simpa [dabsB_eq] using hrun0
    · simp [s2, s1]


theorem tobj_dabs_call_summary
    (s : State) (dst src : Reg) (x : Nat)
    (hx : s.locals src = some (.f64 x))
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 9 #[src]) .normal
      { s with locals := s.locals.upd dst (.f64 (dabsM x)) } := by
  let vs : Array Val := #[.f64 x]
  let frame : State := ⟨frameLocals tobj_dabs.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 x) := by
    simp [frame, vs, frameLocals, tobj_dabs, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  obtain ⟨sF, hF, hmem⟩ := tobj_dabs_refines frame x h0
  have hstep := StepCall.callSome (dst := dst) (f := 9) (args := #[src])
    (vs := vs) (fn := tobj_dabs) (v := .f64 (dabsM x))
    (s' := sF) (readArgs_one hx) rfl rfl (BlockRuns.toCall hF)
  simpa [frame, hmem] using hstep

end Obj.C0
