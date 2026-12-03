import Obj.C0.EarMemStep

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! Exit block of the memory-bearing ear loop: load `nxt[cur]`, `nxt[nxt[cur]]`
and emit the final triangle. All steps are lifts or the already-proved emit
call, so no function conversion is needed. -/

theorem ear_mem_finish_step
    (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block) (k a b c : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h15 : s.locals 15 = some (.int IntTy.u32 a))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hN : s.mem nb = some N)
    (hP : s.mem pb = some P)
    (hnbA : no + a * 4 + 4 ≤ N.length) (hnbB : no + b * 4 + 4 ≤ N.length)
    (hloadB0 : Memory.load s.mem (.int IntTy.u32) (.ptr nb (no + a * 4)) =
      .ok (.int IntTy.u32 b))
    (hloadC0 : Memory.load s.mem (.int IntTy.u32) (.ptr nb (no + b * 4)) =
      .ok (.int IntTy.u32 c))
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earMemLoopProg s earMemLoopFunc 2 (.ret none) sF ∧
      sF.mem ob = some (let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a);
        let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b);
        splice O2 (oo + emitI2 k * 4) (encodeLE 4 c)) ∧
      sF.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
      sF.mem nb = some N ∧ sF.mem pb = some P ∧
      ((sF.mem ob).getD ([] : Block)).length = O.length ∧
      ((sF.mem kb).getD ([] : Block)).length = K.length ∧
      ((sF.mem nb).getD ([] : Block)).length = N.length ∧
      sF.locals 63 = s.locals 63 ∧
      sF.locals 32 = s.locals 32 ∧ sF.locals 38 = s.locals 38 := by
  -- mov 20 15
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 a) }
  have hmov : StepCall earMemLoopProg s (.mov 20 15) .normal u1 := by
    exact StepCall.lift (StepF.mov h15)
  -- &nxt[a]
  have hptrA : Memory.ptrAddN u1.mem (.ptr nb no) (a * 4) = .ok (.ptr nb (no + a * 4)) := by
    simpa [u1] using ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N)
      (q := a * 4) hN (by omega)
  let u2 := { u1 with locals := u1.locals.upd 30 (.ptr nb (no + a * 4)) }
  have hidxA : StepCall earMemLoopProg u1 (.index 30 2 20 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := a)
      (p' := .ptr nb (no + a * 4))
    · simpa [u2, u1, Locals.upd] using h2
    · simp [u2, u1, Locals.upd]
    · simpa [u2, u1, Locals.upd] using hptrA
  -- b = nxt[a]
  have hloadB : Memory.load u2.mem (.int IntTy.u32) (.ptr nb (no + a * 4)) =
      .ok (.int IntTy.u32 b) := by
    simpa [u2, u1] using hloadB0
  let u3 := { u2 with locals := u2.locals.upd 21 (.int IntTy.u32 b) }
  have hldB : StepCall earMemLoopProg u2 (.load 21 (.int IntTy.u32) 30) .normal u3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr nb (no + a * 4)) (v := .int IntTy.u32 b)
    · simp [u3, u2, Locals.upd]
    · simpa [u3, u2, Locals.upd] using hloadB
  -- &nxt[b]
  have hptrB : Memory.ptrAddN u3.mem (.ptr nb no) (b * 4) = .ok (.ptr nb (no + b * 4)) := by
    simpa [u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N)
      (q := b * 4) hN (by omega)
  let u4 := { u3 with locals := u3.locals.upd 31 (.ptr nb (no + b * 4)) }
  have hidxB : StepCall earMemLoopProg u3 (.index 31 2 21 4) .normal u4 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := b)
      (p' := .ptr nb (no + b * 4))
    · simpa [u4, u3, u2, u1, Locals.upd] using h2
    · simp [u4, u3, Locals.upd]
    · simpa [u4, u3, u2, u1, Locals.upd] using hptrB
  -- c = nxt[b]
  have hloadC : Memory.load u4.mem (.int IntTy.u32) (.ptr nb (no + b * 4)) =
      .ok (.int IntTy.u32 c) := by
    simpa [u4, u3, u2, u1] using hloadC0
  let u5 := { u4 with locals := u4.locals.upd 22 (.int IntTy.u32 c) }
  have hldC : StepCall earMemLoopProg u4 (.load 22 (.int IntTy.u32) 31) .normal u5 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr nb (no + b * 4)) (v := .int IntTy.u32 c)
    · simp [u5, u4, Locals.upd]
    · simpa [u5, u4, Locals.upd] using hloadC
  -- emit call
  obtain ⟨w1, hEmit, hO3, hK1, hloc, hro1, hother⟩ :=
    emit_call_summary_regs u5 ob oo kb ko a b c k O K 20 21 22
      (by simpa [u5, u4, u3, u2, u1, Locals.upd] using h0)
      (by simpa [u5, u4, u3, u2, u1, Locals.upd] using h1)
      (by rfl)
      (by rfl)
      (by rfl)
      (by simpa [u5, u4, u3, u2, u1, hneON, hneKN] using hO)
      (by simpa [u5, u4, u3, u2, u1] using hK)
      (by simpa [u5, u4, u3, u2, u1] using hload)
      hb0 hb1 hb2 hbk hneOK (by simpa [u5, u4, u3, u2, u1] using hro)
  have hEmit2 : StepCall earMemLoopProg u5 (.call none 8 #[0, 1, 20, 21, 22]) .normal w1 := by
    change StepCall earMemLoopProg u5
      (.call none 8 #[0, 1, 20, 21, 22]) .normal w1
    exact stepCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) hEmit
  have hret : StepCall earMemLoopProg w1 (.ret none) (.ret none) w1 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earMemLoopProg s earMemLoopFunc 2 (.ret none) w1 := by
    exact BlockRunsCall.ret (RunsCall.step hmov <| RunsCall.step hidxA <|
      RunsCall.step hldB <| RunsCall.step hidxB <| RunsCall.step hldC <|
      RunsCall.step hEmit2 (RunsCall.stop hret (by simp)))
  refine ⟨w1, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u5, u4, u3, u2, u1, hneON, hneKN] using hO3
  · simpa [u5, u4, u3, u2, u1, hK1]
  · have hwN : w1.mem nb = s.mem nb := hother nb (Ne.symm hneON) (Ne.symm hneKN)
    simpa [hwN] using hN
  · have hwP : w1.mem pb = s.mem pb := hother pb (Ne.symm hneOP) (Ne.symm hneKP)
    simpa [hwP] using hP
  · rw [hO3]
    apply splice3_length <;> simp [encodeLE_length, hb0, hb1, hb2]
  · rw [hK1]
    simpa [encodeLE_length] using splice_length K ko (encodeLE 4 (emitKN k)) hbk
  · have hwN : w1.mem nb = s.mem nb := hother nb (Ne.symm hneON) (Ne.symm hneKN)
    rw [hwN, hN]
    rfl
  · rw [hloc]
    simp [u5, u4, u3, u2, u1, Locals.upd]
  · rw [hloc]
    simp [u5, u4, u3, u2, u1, Locals.upd]
  · rw [hloc]
    simp [u5, u4, u3, u2, u1, Locals.upd]

end Obj.C0
