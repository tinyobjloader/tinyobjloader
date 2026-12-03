import Obj.C0.EarMemStep

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! The tail of the executed decision block: from the comparison bits in
registers 72/73 and `blocked` in 68, compute the clip bit into register 38 and
dispatch. This isolates the i32 arithmetic from the f64 comparisons. -/

def earDecisionTailInstrs : List Instr :=
  [.const 74 (.int IntTy.i32 1),
   .bin 75 .sub (some IntTy.i32) 74 68,
   .bin 76 .band (some IntTy.i32) 73 75,
   .bin 77 .bor (some IntTy.i32) 72 76]

theorem ear_decision_tail (s : State) (deg convex blocked clip : Nat)
    (h72 : s.locals 72 = some (.int IntTy.i32 deg))
    (h73 : s.locals 73 = some (.int IntTy.i32 convex))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked))) :
    (clip = 1 → ∃ sD, RunsCall earMemLoopProg s (earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4]) (.jump 3) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro) ∧
    (clip = 0 → ∃ sD, RunsCall earMemLoopProg s (earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4]) (.jump 4) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro) := by
  have hnb : 1 - blocked = 0 ∨ 1 - blocked = 1 := by
    rcases hblocked with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  let u1 := { s with locals := s.locals.upd 74 (.int IntTy.i32 1) }
  have hc74 : StepCall earMemLoopProg s (.const 74 (.int IntTy.i32 1)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 75 (.int IntTy.i32 (1 - blocked)) }
  have hsub : StepCall earMemLoopProg u1 (.bin 75 .sub (some IntTy.i32) 74 68) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 1) (vb := .int IntTy.i32 blocked)
      (v := .int IntTy.i32 (1 - blocked))
    · simp [u2, u1, Locals.upd]
    · simpa [u2, u1, Locals.upd] using h68
    · rcases hblocked with h0 | h1
      · simp [h0, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap,
          IntTy.modulus, IntTy.i32, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
      · simp [h1, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap,
          IntTy.modulus, IntTy.i32, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  let u3 := { u2 with locals := u2.locals.upd 76 (.int IntTy.i32 (Nat.land convex (1 - blocked))) }
  have hband : StepCall earMemLoopProg u2 (.bin 76 .band (some IntTy.i32) 73 75) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 convex) (vb := .int IntTy.i32 (1 - blocked))
      (v := .int IntTy.i32 (Nat.land convex (1 - blocked)))
    · simpa [u3, u2, u1, Locals.upd] using h73
    · simp [u3, u2, u1, Locals.upd]
    · simp [Memory.evalBin, IntTy.i32]
  let u4 := { u3 with locals := u3.locals.upd 77 (.int IntTy.i32 clip) }
  have hbor : StepCall earMemLoopProg u3 (.bin 77 .bor (some IntTy.i32) 72 76) .normal u4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 deg) (vb := .int IntTy.i32 (Nat.land convex (1 - blocked)))
      (v := .int IntTy.i32 clip)
    · simpa [u4, u3, u2, u1, Locals.upd] using h72
    · simp [u4, u3, u2, u1, Locals.upd]
    · simpa [hclip] using (show Memory.evalBin BinOp.bor (some IntTy.i32)
        (.int IntTy.i32 deg) (.int IntTy.i32 (Nat.land convex (1 - blocked))) =
        .ok (.int IntTy.i32 (Nat.lor deg (Nat.land convex (1 - blocked)))) by
          simp [Memory.evalBin, IntTy.i32])
  let u5 := { u4 with locals := u4.locals.upd 38 (.int IntTy.i32 clip) }
  have hmov : StepCall earMemLoopProg u4 (.mov 38 77) .normal u5 := by
    apply StepCall.lift
    apply StepF.mov
    simp [u5, u4, Locals.upd]
  have hrun : RunsCall earMemLoopProg s earDecisionTailInstrs .normal u4 := by
    dsimp [earDecisionTailInstrs]
    exact RunsCall.step hc74 (RunsCall.step hsub (RunsCall.step hband
      (RunsCall.step hbor RunsCall.nil)))
  constructor
  · intro hc1
    have hv : u5.locals 38 = some (.int IntTy.i32 clip) := by simp [u5, Locals.upd]
    have hb : StepCall earMemLoopProg u5 (.branch 38 3 4) (.jump 3) u5 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 clip) (b := true)
      · exact hv
      · simp [hc1, Memory.truthy]
    refine ⟨u5, RunsCall.append_normal (RunsCall.append_normal hrun
      (RunsCall.step hmov RunsCall.nil)) (RunsCall.stop (rest := []) hb (by simp)), hv, ?_, ?_, ?_⟩
    · intro r h38 h74 h75 h76 h77
      simp [u5, u4, u3, u2, u1, Locals.upd, h38, h74, h75, h76, h77]
    · rfl
    · rfl
  · intro hc0
    have hv : u5.locals 38 = some (.int IntTy.i32 clip) := by simp [u5, Locals.upd]
    have hb : StepCall earMemLoopProg u5 (.branch 38 3 4) (.jump 4) u5 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 clip) (b := false)
      · exact hv
      · simp [hc0, Memory.truthy]
    refine ⟨u5, RunsCall.append_normal (RunsCall.append_normal hrun
      (RunsCall.step hmov RunsCall.nil)) (RunsCall.stop (rest := []) hb (by simp)), hv, ?_, ?_, ?_⟩
    · intro r h38 h74 h75 h76 h77
      simp [u5, u4, u3, u2, u1, Locals.upd, h38, h74, h75, h76, h77]
    · rfl
    · rfl

end Obj.C0
