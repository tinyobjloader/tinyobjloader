import Obj.C0.EarGuardCounter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: the loop guard `while (remaining > 3)`

The general loop keeps iterating while `remaining > 3`; on exit it emits the
final survivor triangle. This module refines the guard block: it computes the
`i32` condition and branches to the body (label 1) or the final exit (label 2).
Together with the per-step refinements and the `EarProgress` invariants this is
the control shell of the loop fold.
-/

def earLoopGuardFunc : Func where
  params := #[12]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3),
     .bin 21 .gt (some IntTy.u32) 12 20,
     .branch 21 1 2].toArray,
    [.jump 0].toArray,
    [.ret none].toArray
  ]

def earLoopGuardProg : Prog := prog ++ #[earLoopGuardFunc]
def fid_earLoopGuard : Nat := prog.size

theorem ear_loop_guard_continue (s : State) (rem : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hgt : 3 < rem) :
    ∃ sF, RunsCall earLoopGuardProg s (earLoopGuardFunc.block 0) (.jump 1) sF ∧
      sF.locals 12 = some (.int IntTy.u32 rem) ∧ sF.mem = s.mem := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc20 : StepCall earLoopGuardProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 1) }
  have hcmp : StepCall earLoopGuardProg u1 (.bin 21 .gt (some IntTy.u32) 12 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using h12
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hgt] <;> omega
  have hbr : StepCall earLoopGuardProg u2 (.branch 21 1 2) (.jump 1) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u2, Locals.upd]
    · simp [Memory.truthy]
  refine ⟨u2, ?_, ?_, ?_⟩
  · exact RunsCall.step hc20 (RunsCall.step hcmp
      (RunsCall.stop (rest := []) hbr (by simp)))
  · simpa [u2, u1, Locals.upd] using h12
  · rfl

theorem ear_loop_guard_exit (s : State) (rem : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hle : rem ≤ 3) :
    ∃ sF, BlockRunsCall earLoopGuardProg s earLoopGuardFunc 0 (.ret none) sF ∧
      sF.locals 12 = some (.int IntTy.u32 rem) ∧ sF.mem = s.mem := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc20 : StepCall earLoopGuardProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 0) }
  have hcmp : StepCall earLoopGuardProg u1 (.bin 21 .gt (some IntTy.u32) 12 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h12
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hle] <;> omega
  have hbr : StepCall earLoopGuardProg u2 (.branch 21 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [u2, Locals.upd]
    · simp [Memory.truthy]
  have hret : StepCall earLoopGuardProg u2 (.ret none) (.ret none) u2 :=
    StepCall.lift StepF.retNone
  refine ⟨u2, ?_, ?_, ?_⟩
  · unfold earLoopGuardFunc
    exact BlockRunsCall.jump
      (RunsCall.step hc20 (RunsCall.step hcmp
        (RunsCall.stop (rest := []) hbr (by simp))))
      (BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp)))
  · simpa [u2, u1, Locals.upd] using h12
  · rfl

end Obj.C0
