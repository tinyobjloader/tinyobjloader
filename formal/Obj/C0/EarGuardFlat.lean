import Obj.C0.EarRing
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: FlatC guard escalation signals

Computes the three control bits used by the guard/relax wrapper:

* `over  = (guard + 1 > remaining)`
* `under = (relax < 2)`
* `forcedClip = over && !under`

The full counter update (`guardBits`) is the verified pure spec; this module
refines the signal computation in FlatC.
-/

def earGuardSignalsFunc : Func where
  params := #[12, 13, 14]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 1),
     .bin 21 .add (some IntTy.u32) 13 20,
     .bin 22 .gt (some IntTy.u32) 21 12,
     .const 24 (.int IntTy.u32 2),
     .bin 25 .lt (some IntTy.u32) 14 24,
     .cast 27 IntTy.u32 22,
     .cast 28 IntTy.u32 25,
     .const 29 (.int IntTy.u32 1),
     .bin 30 .sub (some IntTy.u32) 29 28,
     .bin 26 .band (some IntTy.u32) 27 30,
     .ret none].toArray
  ]

def earGuardSignalsProg : Prog := prog ++ #[earGuardSignalsFunc]
def fid_earGuardSignals : Nat := prog.size

theorem ear_guard_signals_refines
    (s : State) (rem guard relax : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 guard))
    (h14 : s.locals 14 = some (.int IntTy.u32 relax))
    (hg32 : guard + 1 < 2 ^ 32)
    (hro : s.ro = false) :
    let over := if guard + 1 > rem then 1 else 0
    let under := if relax < 2 then 1 else 0
    ∃ sF, BlockRunsCall earGuardSignalsProg s earGuardSignalsFunc 0 (.ret none) sF ∧
      sF.locals 22 = some (.int IntTy.i32 over) ∧
      sF.locals 25 = some (.int IntTy.i32 under) ∧
      sF.locals 26 = some (.int IntTy.u32 (Nat.land over (1 - under))) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  dsimp only
  let over := if guard + 1 > rem then 1 else 0
  let under := if relax < 2 then 1 else 0
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 1) }
  have hc20 : StepCall earGuardSignalsProg s (.const 20 (.int IntTy.u32 1)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.u32 (guard + 1)) }
  have hadd : StepCall earGuardSignalsProg u1 (.bin 21 .add (some IntTy.u32) 13 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 guard) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (guard + 1))
    · simpa [u2, u1, Locals.upd, hg32] using h13
    · rfl
    · exact u32_add_eval guard 1 (guard + 1) rfl hg32
  let u3 := { u2 with locals := u2.locals.upd 22 (.int IntTy.i32 over) }
  have hgt : StepCall earGuardSignalsProg u2 (.bin 22 .gt (some IntTy.u32) 21 12) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (guard + 1)) (vb := .int IntTy.u32 rem)
      (v := .int IntTy.i32 over)
    · rfl
    · simpa [u3, u2, u1, Locals.upd] using h12
    · dsimp [over]
      by_cases h : rem < guard + 1 <;> simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, h] <;> omega
  let u4 := { u3 with locals := u3.locals.upd 24 (.int IntTy.u32 2) }
  have hc24 : StepCall earGuardSignalsProg u3 (.const 24 (.int IntTy.u32 2)) .normal u4 :=
    StepCall.lift StepF.const
  let u5 := { u4 with locals := u4.locals.upd 25 (.int IntTy.i32 under) }
  have hlt : StepCall earGuardSignalsProg u4 (.bin 25 .lt (some IntTy.u32) 14 24) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 relax) (vb := .int IntTy.u32 2) (v := .int IntTy.i32 under)
    · simpa [u5, u4, u3, u2, u1, Locals.upd] using h14
    · rfl
    · dsimp [under]
      by_cases h : relax < 2 <;> simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, h] <;> omega
  let u6 := { u5 with locals := u5.locals.upd 27 (.int IntTy.u32 over) }
  have hcastO : StepCall earGuardSignalsProg u5 (.cast 27 IntTy.u32 22) .normal u6 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.i32 over) (v := .int IntTy.u32 over)
    · rfl
    · have ho : over = 0 ∨ over = 1 := by
        dsimp [over]; by_cases h : rem < guard + 1 <;> simp [h]
      rcases ho with ho0 | ho1
      · simp [ho0, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
      · simp [ho1, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
  let u7 := { u6 with locals := u6.locals.upd 28 (.int IntTy.u32 under) }
  have hcastU : StepCall earGuardSignalsProg u6 (.cast 28 IntTy.u32 25) .normal u7 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.i32 under) (v := .int IntTy.u32 under)
    · rfl
    · have hu : under = 0 ∨ under = 1 := by
        dsimp [under]; by_cases h : relax < 2 <;> simp [h]
      rcases hu with hu0 | hu1
      · simp [hu0, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
      · simp [hu1, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
  let u8 := { u7 with locals := u7.locals.upd 29 (.int IntTy.u32 1) }
  have hc29 : StepCall earGuardSignalsProg u7 (.const 29 (.int IntTy.u32 1)) .normal u8 :=
    StepCall.lift StepF.const
  let nu := 1 - under
  let u9 := { u8 with locals := u8.locals.upd 30 (.int IntTy.u32 nu) }
  have hsub : StepCall earGuardSignalsProg u8 (.bin 30 .sub (some IntTy.u32) 29 28) .normal u9 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 under) (v := .int IntTy.u32 nu)
    · rfl
    · rfl
    · dsimp [nu]
      have hou : under = 0 ∨ under = 1 := by
        dsimp [under]; by_cases h : relax < 2 <;> simp [h]
      rcases hou with h0u | h1u
      · simp [h0u, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]
      · simp [h1u, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]
  let forced := Nat.land over nu
  let u10 := { u9 with locals := u9.locals.upd 26 (.int IntTy.u32 forced) }
  have hband : StepCall earGuardSignalsProg u9 (.bin 26 .band (some IntTy.u32) 27 30) .normal u10 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 over) (vb := .int IntTy.u32 nu) (v := .int IntTy.u32 forced)
    · rfl
    · rfl
    · dsimp [forced]
      simp [Memory.evalBin, IntTy.u32]
  have hret : StepCall earGuardSignalsProg u10 (.ret none) (.ret none) u10 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earGuardSignalsProg s earGuardSignalsFunc 0 (.ret none) u10 := by
    unfold earGuardSignalsFunc
    exact BlockRunsCall.ret (RunsCall.step hc20 <| RunsCall.step hadd <|
      RunsCall.step hgt <| RunsCall.step hc24 <| RunsCall.step hlt <|
      RunsCall.step hcastO <| RunsCall.step hcastU <| RunsCall.step hc29 <|
      RunsCall.step hsub <| RunsCall.step hband (RunsCall.stop hret (by simp)))
  refine ⟨u10, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
  · simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hro]

end Obj.C0
