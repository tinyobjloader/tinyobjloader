import Obj.C0.EarDecisionTail
import Obj.C0.EarDecision

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! `eps_scaled = eps_a * (relax == 0 ? 1.0 : relax == 1 ? 1e3 : 1e12)` as executed by
`epsScaleFunc` (relax `0` returns `eps` unchanged, i.e. the multiplication by `1.0`). -/

def epsScaleK1 : Nat := 4652007308841189376
def epsScaleK2 : Nat := 4786511204640096256

def epsScaled (relax eps : Nat) : Nat :=
  if relax = 0 then eps else if relax = 1 then fmulBits eps epsScaleK1 else fmulBits eps epsScaleK2

theorem fid_epsScale_correct : earMemLoopProg.getFunc fid_epsScale = some epsScaleFunc := by
  simp [earMemLoopProg, fid_epsScale, Prog.getFunc]

/-- One call `dst := eps_scale(relax-reg, eps-reg)` with `relax ≤ 2`. -/
theorem eps_scale_call (s : State) (relax eps : Nat) (rr er dst : Nat)
    (hr : s.locals rr = some (.int IntTy.u32 relax))
    (he : s.locals er = some (.f64 eps)) (hrl : relax ≤ 2) :
    StepCall earMemLoopProg s (.call (some dst) fid_epsScale #[rr, er]) .normal
      { s with locals := s.locals.upd dst (.f64 (epsScaled relax eps)) } := by
  let vs : Array Val := #[.int IntTy.u32 relax, .f64 eps]
  have hargs : readArgs s.locals #[rr, er] = some vs := by
    simp [vs, readArgs, hr, he]
  let frame : State := ⟨frameLocals epsScaleFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.int IntTy.u32 relax) := by
    simp [frame, vs, epsScaleFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 eps) := by
    simp [frame, vs, epsScaleFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- the callee body
  have hbody : ∃ sB, BlockRunsCall earMemLoopProg frame epsScaleFunc 0
      (.ret (some (.f64 (epsScaled relax eps)))) sB ∧ sB.mem = s.mem := by
    let u1 := { frame with locals := frame.locals.upd 2 (.int IntTy.u32 0) }
    have hc : StepCall earMemLoopProg frame (.const 2 (.int IntTy.u32 0)) .normal u1 :=
      StepCall.lift StepF.const
    by_cases h0 : relax = 0
    · subst h0
      let u2 := { u1 with locals := u1.locals.upd 3 (.int IntTy.i32 1) }
      have heq : StepCall earMemLoopProg u1 (.bin 3 .eq (some IntTy.u32) 0 2) .normal u2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 0) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
        · simpa [u1, Locals.upd] using hf0
        · simp [u1, Locals.upd]
        · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32]
      have hbr : StepCall earMemLoopProg u2 (.branch 3 1 2) (.jump 1) u2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u2, Locals.upd]
        · simp [Memory.truthy]
      have hret : StepCall earMemLoopProg u2 (.ret (some 1)) (.ret (some (.f64 eps))) u2 := by
        apply StepCall.lift
        apply StepF.retSome
        simpa [u2, u1, Locals.upd] using hf1
      refine ⟨u2, BlockRunsCall.jump (fn := epsScaleFunc) (l := 0) (l' := 1) (s' := u2) ?_ (BlockRunsCall.ret ?_), rfl⟩
      · show RunsCall earMemLoopProg frame (epsScaleFunc.block 0) (.jump 1) u2
        exact RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
      · show RunsCall earMemLoopProg u2 (epsScaleFunc.block 1) (.ret (some (.f64 (epsScaled 0 eps)))) u2
        rw [show epsScaled 0 eps = eps from rfl]
        exact (RunsCall.stop (rest := []) hret (by simp) :
          RunsCall earMemLoopProg u2 [.ret (some 1)] (.ret (some (.f64 eps))) u2)
    · let u2 := { u1 with locals := u1.locals.upd 3 (.int IntTy.i32 0) }
      have heq : StepCall earMemLoopProg u1 (.bin 3 .eq (some IntTy.u32) 0 2) .normal u2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 relax) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
        · simpa [u1, Locals.upd] using hf0
        · simp [u1, Locals.upd]
        · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, h0]
      have hbr : StepCall earMemLoopProg u2 (.branch 3 1 2) (.jump 2) u2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u2, Locals.upd]
        · simp [Memory.truthy]
      let u3 := { u2 with locals := u2.locals.upd 2 (.int IntTy.u32 1) }
      have hc1 : StepCall earMemLoopProg u2 (.const 2 (.int IntTy.u32 1)) .normal u3 :=
        StepCall.lift StepF.const
      by_cases h1 : relax = 1
      · subst h1
        let u4 := { u3 with locals := u3.locals.upd 3 (.int IntTy.i32 1) }
        have heq1 : StepCall earMemLoopProg u3 (.bin 3 .eq (some IntTy.u32) 0 2) .normal u4 := by
          apply StepCall.lift
          apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 1) (v := .int IntTy.i32 1)
          · simpa [u3, u2, u1, Locals.upd] using hf0
          · simp [u3, Locals.upd]
          · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32]
        have hbr1 : StepCall earMemLoopProg u4 (.branch 3 3 4) (.jump 3) u4 := by
          apply StepCall.lift
          apply StepF.branch (v := .int IntTy.i32 1) (b := true)
          · simp [u4, Locals.upd]
          · simp [Memory.truthy]
        let u5 := { u4 with locals := u4.locals.upd 5 (.f64 epsScaleK1) }
        have hk : StepCall earMemLoopProg u4 (.const 5 (.f64 epsScaleK1)) .normal u5 :=
          StepCall.lift StepF.const
        let u6 := { u5 with locals := u5.locals.upd 6 (.f64 (fmulBits eps epsScaleK1)) }
        have hmul : StepCall earMemLoopProg u5 (.fbin 6 .mul .f64 1 5) .normal u6 := by
          apply StepCall.lift
          apply StepF.fbin (va := .f64 eps) (vb := .f64 epsScaleK1) (v := .f64 (fmulBits eps epsScaleK1))
          · simpa [u5, u4, u3, u2, u1, Locals.upd] using hf1
          · simp [u5, Locals.upd]
          · simp [Memory.evalFBin, fmulBits]
        have hret : StepCall earMemLoopProg u6 (.ret (some 6)) (.ret (some (.f64 (fmulBits eps epsScaleK1)))) u6 := by
          apply StepCall.lift
          apply StepF.retSome
          simp [u6, Locals.upd]
        refine ⟨u6, BlockRunsCall.jump (fn := epsScaleFunc) (l := 0) (l' := 2) (s' := u2) ?_
          (BlockRunsCall.jump (fn := epsScaleFunc) (l := 2) (l' := 3) (s' := u4) ?_ (BlockRunsCall.ret ?_)), rfl⟩
        · show RunsCall earMemLoopProg frame (epsScaleFunc.block 0) (.jump 2) u2
          exact RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
        · show RunsCall earMemLoopProg u2 (epsScaleFunc.block 2) (.jump 3) u4
          exact RunsCall.step hc1 (RunsCall.step heq1 (RunsCall.stop (rest := []) hbr1 (by simp)))
        · show RunsCall earMemLoopProg u4 (epsScaleFunc.block 3) (.ret (some (.f64 (epsScaled 1 eps)))) u6
          rw [show epsScaled 1 eps = fmulBits eps epsScaleK1 by simp [epsScaled]]
          exact (RunsCall.step hk (RunsCall.step hmul (RunsCall.stop (rest := []) hret (by simp))) :
            RunsCall earMemLoopProg u4 [.const 5 (.f64 epsScaleK1), .fbin 6 .mul .f64 1 5, .ret (some 6)]
              (.ret (some (.f64 (fmulBits eps epsScaleK1)))) u6)
      · have h2 : relax = 2 := by omega
        subst h2
        let u4 := { u3 with locals := u3.locals.upd 3 (.int IntTy.i32 0) }
        have heq1 : StepCall earMemLoopProg u3 (.bin 3 .eq (some IntTy.u32) 0 2) .normal u4 := by
          apply StepCall.lift
          apply StepF.bin (va := .int IntTy.u32 2) (vb := .int IntTy.u32 1) (v := .int IntTy.i32 0)
          · simpa [u3, u2, u1, Locals.upd] using hf0
          · simp [u3, Locals.upd]
          · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32]
        have hbr1 : StepCall earMemLoopProg u4 (.branch 3 3 4) (.jump 4) u4 := by
          apply StepCall.lift
          apply StepF.branch (v := .int IntTy.i32 0) (b := false)
          · simp [u4, Locals.upd]
          · simp [Memory.truthy]
        let u5 := { u4 with locals := u4.locals.upd 5 (.f64 epsScaleK2) }
        have hk : StepCall earMemLoopProg u4 (.const 5 (.f64 epsScaleK2)) .normal u5 :=
          StepCall.lift StepF.const
        let u6 := { u5 with locals := u5.locals.upd 6 (.f64 (fmulBits eps epsScaleK2)) }
        have hmul : StepCall earMemLoopProg u5 (.fbin 6 .mul .f64 1 5) .normal u6 := by
          apply StepCall.lift
          apply StepF.fbin (va := .f64 eps) (vb := .f64 epsScaleK2) (v := .f64 (fmulBits eps epsScaleK2))
          · simpa [u5, u4, u3, u2, u1, Locals.upd] using hf1
          · simp [u5, Locals.upd]
          · simp [Memory.evalFBin, fmulBits]
        have hret : StepCall earMemLoopProg u6 (.ret (some 6)) (.ret (some (.f64 (fmulBits eps epsScaleK2)))) u6 := by
          apply StepCall.lift
          apply StepF.retSome
          simp [u6, Locals.upd]
        refine ⟨u6, BlockRunsCall.jump (fn := epsScaleFunc) (l := 0) (l' := 2) (s' := u2) ?_
          (BlockRunsCall.jump (fn := epsScaleFunc) (l := 2) (l' := 4) (s' := u4) ?_ (BlockRunsCall.ret ?_)), rfl⟩
        · show RunsCall earMemLoopProg frame (epsScaleFunc.block 0) (.jump 2) u2
          exact RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
        · show RunsCall earMemLoopProg u2 (epsScaleFunc.block 2) (.jump 4) u4
          exact RunsCall.step hc1 (RunsCall.step heq1 (RunsCall.stop (rest := []) hbr1 (by simp)))
        · show RunsCall earMemLoopProg u4 (epsScaleFunc.block 4) (.ret (some (.f64 (epsScaled 2 eps)))) u6
          rw [show epsScaled 2 eps = fmulBits eps epsScaleK2 by simp [epsScaled]]
          exact (RunsCall.step hk (RunsCall.step hmul (RunsCall.stop (rest := []) hret (by simp))) :
            RunsCall earMemLoopProg u4 [.const 5 (.f64 epsScaleK2), .fbin 6 .mul .f64 1 5, .ret (some 6)]
              (.ret (some (.f64 (fmulBits eps epsScaleK2)))) u6)
  obtain ⟨sB, hB, hmemB⟩ := hbody
  have hf : earMemLoopProg.getFunc fid_epsScale = some epsScaleFunc := fid_epsScale_correct
  have := StepCall.callSome (p := earMemLoopProg) (dst := dst) (f := fid_epsScale)
    (args := #[rr, er]) (vs := vs) (fn := epsScaleFunc)
    (v := .f64 (epsScaled relax eps)) (s' := sB) hargs hf rfl hB
  simpa [hmemB, frame] using this

end Obj.C0
