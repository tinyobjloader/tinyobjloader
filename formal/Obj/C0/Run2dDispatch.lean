import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d top-level dispatch

`tobj_tess_run2d` takes the fan fast path when
`flags & (FORCE_FAN | ASSUME_CONVEX)` is nonzero, and the general ear-clipping
path otherwise. This module refines the flag test and branch; the fan branch is
discharged by `fan_loop_refines` and the general branch by the composed ear
loop (the memory-bearing ear loop plus the per-step refinements).
-/

def run2dDispatchFunc : Func where
  params := #[31, 32]
  entry := 0
  blocks := #[
    [.bin 20 .band (some IntTy.u32) 31 32,
     .const 33 (.int IntTy.u32 0),
     .bin 21 .ne (some IntTy.u32) 20 33,
     .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.ret none].toArray
  ]

def run2dDispatchProg : Prog := prog ++ #[run2dDispatchFunc]
def fid_run2dDispatch : Nat := prog.size

theorem run2d_dispatch_fan (s : State) (flags mask v : Nat)
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (hv : Nat.land flags mask = v) (hv0 : v ≠ 0) :
    ∃ sF, RunsCall run2dDispatchProg s (run2dDispatchFunc.block 0) (.jump 1) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 v) }
  have hband : StepCall run2dDispatchProg s (.bin 20 .band (some IntTy.u32) 31 32) .normal u1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask)
      (v := .int IntTy.u32 v)
    · simpa [u1, Locals.upd] using h31
    · simpa [u1, Locals.upd] using h32
    · simpa [Memory.evalBin, IntTy.u32] using hv
  let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
  have hc0 : StepCall run2dDispatchProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
    StepCall.lift StepF.const
  let u3 := { u2 with locals := u2.locals.upd 21 (.int IntTy.i32 1) }
  have hne : StepCall run2dDispatchProg u2 (.bin 21 .ne (some IntTy.u32) 20 33) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 v) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
    · simpa [u3, u2, Locals.upd] using (show u1.locals 20 = some (.int IntTy.u32 v) by rfl)
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal, hv0]
  have hbr : StepCall run2dDispatchProg u3 (.branch 21 1 2) (.jump 1) u3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  refine ⟨u3, ?_, ?_, ?_⟩
  · exact RunsCall.step hband (RunsCall.step hc0
      (RunsCall.step hne (RunsCall.stop (rest := []) hbr (by simp))))
  · rfl
  · rfl

theorem run2d_dispatch_ear (s : State) (flags mask : Nat)
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (hv : Nat.land flags mask = 0) :
    ∃ sF, RunsCall run2dDispatchProg s (run2dDispatchFunc.block 0) (.jump 2) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 0) }
  have hband : StepCall run2dDispatchProg s (.bin 20 .band (some IntTy.u32) 31 32) .normal u1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask)
      (v := .int IntTy.u32 0)
    · simpa [u1, Locals.upd] using h31
    · simpa [u1, Locals.upd] using h32
    · simpa [Memory.evalBin, IntTy.u32] using hv
  let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
  have hc0 : StepCall run2dDispatchProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
    StepCall.lift StepF.const
  let u3 := { u2 with locals := u2.locals.upd 21 (.int IntTy.i32 0) }
  have hne : StepCall run2dDispatchProg u2 (.bin 21 .ne (some IntTy.u32) 20 33) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 0) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
    · rfl
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall run2dDispatchProg u3 (.branch 21 1 2) (.jump 2) u3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  refine ⟨u3, ?_, ?_, ?_⟩
  · exact RunsCall.step hband (RunsCall.step hc0
      (RunsCall.step hne (RunsCall.stop (rest := []) hbr (by simp))))
  · rfl
  · rfl

end Obj.C0
