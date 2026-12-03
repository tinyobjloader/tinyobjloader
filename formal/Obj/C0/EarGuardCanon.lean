import Obj.C0.EarGuardCounterRun
import Obj.C0.EarEpsScale

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Canonical ear-loop guard: execute the guard/relax counter chain, move its
result into the relax register, then the `remaining > 3` branch. No new
function ids are needed. -/

def earGuardPrefixInstrs : List Instr :=
  [.bin 30 .gt (some IntTy.u32) 62 12,
   .const 31 (.int IntTy.u32 2),
   .bin 32 .lt (some IntTy.u32) 63 31,
   .cast 50 IntTy.u32 30,
   .cast 51 IntTy.u32 32]

/-- The loop-top prefix computes `over = (guard > remaining)` and `under = (relax < 2)`. -/
theorem ear_guard_prefix (s : State) (rem g relax : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hg32 : g < 2 ^ 32) (hrl : relax < 2 ^ 32) :
    ∃ s1, RunsCall earMemLoopProg s earGuardPrefixInstrs .normal s1 ∧
      s1.locals 50 = some (.int IntTy.u32 (if rem < g then 1 else 0)) ∧
      s1.locals 51 = some (.int IntTy.u32 (if relax < 2 then 1 else 0)) ∧
      s1.mem = s.mem ∧ s1.ro = s.ro ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 50 → r ≠ 51 → s1.locals r = s.locals r) := by
  let over : Nat := if rem < g then 1 else 0
  let under : Nat := if relax < 2 then 1 else 0
  have ho : over = 0 ∨ over = 1 := by dsimp [over]; by_cases h : rem < g <;> simp [h]
  have hu : under = 0 ∨ under = 1 := by dsimp [under]; by_cases h : relax < 2 <;> simp [h]
  let u1 := { s with locals := s.locals.upd 30 (.int IntTy.i32 over) }
  have hgt : StepCall earMemLoopProg s (.bin 30 .gt (some IntTy.u32) 62 12) .normal u1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 g) (vb := .int IntTy.u32 rem) (v := .int IntTy.i32 over)
    · exact h62
    · exact h12
    · dsimp [over]
      by_cases h : rem < g <;> simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, h] <;> omega
  let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.u32 2) }
  have hc31 : StepCall earMemLoopProg u1 (.const 31 (.int IntTy.u32 2)) .normal u2 :=
    StepCall.lift StepF.const
  let u3 := { u2 with locals := u2.locals.upd 32 (.int IntTy.i32 under) }
  have hlt : StepCall earMemLoopProg u2 (.bin 32 .lt (some IntTy.u32) 63 31) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 relax) (vb := .int IntTy.u32 2) (v := .int IntTy.i32 under)
    · simpa [u2, u1, Locals.upd] using h63
    · simp [u2, u1, Locals.upd]
    · dsimp [under]
      by_cases h : relax < 2 <;> simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, h] <;> omega
  let u4 := { u3 with locals := u3.locals.upd 50 (.int IntTy.u32 over) }
  have hcastO : StepCall earMemLoopProg u3 (.cast 50 IntTy.u32 30) .normal u4 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.i32 over) (v := .int IntTy.u32 over)
    · simp [u3, u2, u1, Locals.upd]
    · rcases ho with h | h <;> simp [h, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
  let u5 := { u4 with locals := u4.locals.upd 51 (.int IntTy.u32 under) }
  have hcastU : StepCall earMemLoopProg u4 (.cast 51 IntTy.u32 32) .normal u5 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.i32 under) (v := .int IntTy.u32 under)
    · simp [u4, u3, Locals.upd]
    · rcases hu with h | h <;> simp [h, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
  refine ⟨u5, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · unfold earGuardPrefixInstrs
    exact RunsCall.step hgt (RunsCall.step hc31 (RunsCall.step hlt (RunsCall.step hcastO
      (RunsCall.step hcastU RunsCall.nil))))
  · simp [u5, u4, Locals.upd, over]
  · simp [u5, Locals.upd, under]
  · intro r h30 h31 h32 h50 h51
    simp [u5, u4, u3, u2, u1, Locals.upd, h30, h31, h32, h50, h51]

/-- Relax level after the guard chain: escalate (`relax + 1`) when `over ∧ under`, reset to `0` on the
forced clip (`over ∧ ¬under`), unchanged otherwise. -/
def guardRelax (rem g relax : Nat) : Nat :=
  if rem < g then (if relax < 2 then relax + 1 else 0) else relax

def guardForced (rem g relax : Nat) : Nat :=
  if rem < g then (if relax < 2 then 0 else 1) else 0

theorem guardRelax_le (rem g relax : Nat) (h : relax ≤ 2) : guardRelax rem g relax ≤ 2 := by
  unfold guardRelax
  by_cases h1 : rem < g <;> by_cases h2 : relax < 2 <;> simp [h1, h2] <;> omega

def earGuardTailInstrs : List Instr :=
  [.mov 63 37, .mov 62 32, .mov 60 38, .call (some 96) fid_epsScale #[63, 67]]

private theorem ear_guard_canon_pre
    (s : State) (rem g relax eps : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (h67 : s.locals 67 = some (.f64 eps))
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sG', RunsCall earMemLoopProg s
        (earGuardPrefixInstrs ++ (earGuardCounterInstrsCanon ++ earGuardTailInstrs)) .normal sG' ∧
      sG'.locals 32 = some (.int IntTy.u32 (g * (1 - (if rem < g then 1 else 0)))) ∧
      sG'.locals 38 = some (.int IntTy.u32
        ((if rem < g then 1 else 0) &&& (1 - (if relax < 2 then 1 else 0)))) ∧
      sG'.locals 63 = some (.int IntTy.u32 (guardRelax rem g relax)) ∧
      sG'.locals 62 = some (.int IntTy.u32 (if rem < g then 0 else g)) ∧
      sG'.locals 60 = some (.int IntTy.u32 (guardForced rem g relax)) ∧
      sG'.locals 96 = some (.f64 (epsScaled (guardRelax rem g relax) eps)) ∧
      sG'.mem = s.mem ∧ sG'.ro = s.ro ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 38 → r ≠ 39 → r ≠ 50 → r ≠ 51 → r ≠ 63 → r ≠ 62 → r ≠ 96 → r ≠ 60 →
        sG'.locals r = s.locals r) := by
  obtain ⟨s1, hP, h50, h51, hm1, hr1, hf1⟩ :=
    ear_guard_prefix s rem g relax h12 h62 h63 hg32 (by omega)
  have ho : (if rem < g then 1 else 0) = 0 ∨ (if rem < g then 1 else 0) = 1 := by
    by_cases h : rem < g <;> simp [h]
  have hu : (if relax < 2 then 1 else 0) = 0 ∨ (if relax < 2 then 1 else 0) = 1 := by
    by_cases h : relax < 2 <;> simp [h]
  have h62' : s1.locals 62 = some (.int IntTy.u32 g) := by
    rw [hf1 62 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h62
  have h63' : s1.locals 63 = some (.int IntTy.u32 relax) := by
    rw [hf1 63 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h63
  have h67' : s1.locals 67 = some (.f64 eps) := by
    rw [hf1 67 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67
  obtain ⟨sG, hChain, hG32, hG37, hG38, hmemG, hroG, hlocG⟩ :=
    ear_guard_counter_run s1 g _ _ relax h50 h51 h62' h63' ho hu hg32 hrl (by rw [hr1]; exact hro)
  have hrel : (((relax + 1) * ((if rem < g then 1 else 0) &&& (if relax < 2 then 1 else 0))) |||
      (relax * (1 - (if rem < g then 1 else 0)))) = guardRelax rem g relax := by
    unfold guardRelax
    by_cases h1 : rem < g <;> by_cases h2 : relax < 2 <;> simp [h1, h2]
  have hforced : ((if rem < g then 1 else 0) &&& (1 - (if relax < 2 then 1 else 0))) =
      guardForced rem g relax := by
    unfold guardForced
    by_cases h1 : rem < g <;> by_cases h2 : relax < 2 <;> simp [h1, h2]
  have hg' : g * (1 - (if rem < g then 1 else 0)) = (if rem < g then 0 else g) := by
    by_cases h1 : rem < g <;> simp [h1]
  let sA : State := { sG with locals := sG.locals.upd 63 (.int IntTy.u32 (guardRelax rem g relax)) }
  have hmov63 : StepCall earMemLoopProg sG (.mov 63 37) .normal sA := by
    refine StepCall.lift (StepF.mov ?_)
    rw [hG37, hrel]
  let sB : State := { sA with locals := sA.locals.upd 62 (.int IntTy.u32 (if rem < g then 0 else g)) }
  have hmov62 : StepCall earMemLoopProg sA (.mov 62 32) .normal sB := by
    refine StepCall.lift (StepF.mov ?_)
    simp [sA, Locals.upd, hG32, hg']
  let sC : State := { sB with locals := sB.locals.upd 60 (.int IntTy.u32 (guardForced rem g relax)) }
  have hmov97 : StepCall earMemLoopProg sB (.mov 60 38) .normal sC := by
    refine StepCall.lift (StepF.mov ?_)
    simp [sB, sA, Locals.upd, hG38, hforced]
  have hrel2 : guardRelax rem g relax ≤ 2 := guardRelax_le rem g relax hrl
  have h63C : sC.locals 63 = some (.int IntTy.u32 (guardRelax rem g relax)) := by
    simp [sC, sB, sA, Locals.upd]
  have h67C : sC.locals 67 = some (.f64 eps) := by
    simp [sC, sB, sA, Locals.upd]
    rw [hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    exact h67'
  let sD : State := { sC with locals := sC.locals.upd 96 (.f64 (epsScaled (guardRelax rem g relax) eps)) }
  have hcall : StepCall earMemLoopProg sC (.call (some 96) fid_epsScale #[63, 67]) .normal sD :=
    eps_scale_call sC (guardRelax rem g relax) eps 63 67 96 h63C h67C hrel2
  refine ⟨sD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.append_normal hP (RunsCall.append_normal hChain
      (RunsCall.step hmov63 (RunsCall.step hmov62 (RunsCall.step hmov97 (RunsCall.step hcall RunsCall.nil)))))
  · simp [sD, sC, sB, sA, Locals.upd, hG32]
  · simp [sD, sC, sB, sA, Locals.upd, hG38]
  · simp [sD, sC, sB, sA, Locals.upd]
  · simp [sD, sC, sB, Locals.upd]
  · simp [sD, sC, Locals.upd]
  · simp [sD, Locals.upd]
  · simp [sD, sC, sB, sA, hmemG, hm1]
  · simp [sD, sC, sB, sA, hroG, hr1]
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h50' h51' h63'' h62'' h96' h97'
    simp [sD, sC, sB, sA, Locals.upd, h63'', h62'', h96', h97']
    rw [hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h63'']
    exact hf1 r h30 h31 h32 h50' h51'

theorem ear_mem_guard_continue_canon (s : State) (rem g eps : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hgt : 3 < rem)
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h67 : s.locals 67 = some (.f64 eps))
    (hgle : g ≤ rem) (hg32 : g < 2 ^ 32) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 5) sD ∧
      sD.locals 12 = s.locals 12 ∧
      sD.locals 32 = some (.int IntTy.u32 (g * (1 - 0))) ∧
      sD.locals 38 = some (.int IntTy.u32 (0 &&& (1 - 0))) ∧
      sD.locals 63 = some (.int IntTy.u32
        (((0 + 1) * (0 &&& 0)) ||| (0 * (1 - 0)))) ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → r ≠ 38 → r ≠ 39 → r ≠ 63 → r ≠ 62 → r ≠ 96 → r ≠ 60 →
        sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧
      sD.locals 62 = some (.int IntTy.u32 g) ∧
      sD.locals 60 = some (.int IntTy.u32 0) ∧
      sD.locals 96 = some (.f64 eps) := by
  obtain ⟨sG', hPre, hG32, hG38, h63G, h62G, h97G, h96G, hmemG, hroG, hlocG⟩ :=
    ear_guard_canon_pre s rem g 0 eps h12 h62 h63 h67 hg32 (by omega) hro
  have hov : (if rem < g then 1 else 0) = 0 := by simp; omega
  have hun : (if (0 : Nat) < 2 then 1 else 0) = 1 := by decide
  have hrel : guardRelax rem g 0 = 0 := by simp [guardRelax]; omega
  have hfor : guardForced rem g 0 = 0 := by simp [guardForced]
  rw [hov] at hG32 hG38
  rw [hun] at hG38
  rw [hrel] at h63G h96G
  rw [hfor] at h97G
  have hov0 : (if rem < g then 0 else g) = g := by simp; omega
  rw [hov0] at h62G
  have h12G : sG'.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_continue sG' rem h12G hgt
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hPre hGuard
  · rw [hlocD.get 32 (by decide) (by decide)]
    exact hG32
  · rw [hlocD.get 38 (by decide) (by decide)]
    simpa using hG38
  · rw [hlocD.get 63 (by decide) (by decide)]
    simpa [epsScaled] using h63G
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51 h38 h39 h63' h62' h96' h97'
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h50 h51 h63' h62' h96' h97'
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]
  · rw [hlocD.get 62 (by decide) (by decide)]
    simpa using h62G
  · rw [hlocD.get 60 (by decide) (by decide)]
    simpa using h97G
  · rw [hlocD.get 96 (by decide) (by decide)]
    simpa [epsScaled] using h96G

theorem ear_mem_guard_exit_canon (s : State) (rem g eps : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hle : rem ≤ 3)
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h67 : s.locals 67 = some (.f64 eps))
    (hgle : g ≤ rem) (hg32 : g < 2 ^ 32) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 2) sD ∧
      sD.locals 12 = s.locals 12 ∧
      sD.locals 32 = some (.int IntTy.u32 (g * (1 - 0))) ∧
      sD.locals 38 = some (.int IntTy.u32 (0 &&& (1 - 0))) ∧
      sD.locals 63 = some (.int IntTy.u32
        (((0 + 1) * (0 &&& 0)) ||| (0 * (1 - 0)))) ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → r ≠ 38 → r ≠ 39 → r ≠ 63 → r ≠ 62 → r ≠ 96 → r ≠ 60 →
        sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧
      sD.locals 62 = some (.int IntTy.u32 g) ∧
      sD.locals 60 = some (.int IntTy.u32 0) ∧
      sD.locals 96 = some (.f64 eps) := by
  obtain ⟨sG', hPre, hG32, hG38, h63G, h62G, h97G, h96G, hmemG, hroG, hlocG⟩ :=
    ear_guard_canon_pre s rem g 0 eps h12 h62 h63 h67 hg32 (by omega) hro
  have hov : (if rem < g then 1 else 0) = 0 := by simp; omega
  have hun : (if (0 : Nat) < 2 then 1 else 0) = 1 := by decide
  have hrel : guardRelax rem g 0 = 0 := by simp [guardRelax]; omega
  have hfor : guardForced rem g 0 = 0 := by simp [guardForced]
  rw [hov] at hG32 hG38
  rw [hun] at hG38
  rw [hrel] at h63G h96G
  rw [hfor] at h97G
  have hov0 : (if rem < g then 0 else g) = g := by simp; omega
  rw [hov0] at h62G
  have h12G : sG'.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_exit sG' rem h12G hle
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hPre hGuard
  · rw [hlocD.get 32 (by decide) (by decide)]
    exact hG32
  · rw [hlocD.get 38 (by decide) (by decide)]
    simpa using hG38
  · rw [hlocD.get 63 (by decide) (by decide)]
    simpa [epsScaled] using h63G
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51 h38 h39 h63' h62' h96' h97'
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h50 h51 h63' h62' h96' h97'
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]
  · rw [hlocD.get 62 (by decide) (by decide)]
    simpa using h62G
  · rw [hlocD.get 60 (by decide) (by decide)]
    simpa using h97G
  · rw [hlocD.get 96 (by decide) (by decide)]
    simpa [epsScaled] using h96G

theorem ear_mem_guard_continue_gen (s : State) (rem g relax eps : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hgt : 3 < rem)
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (h67 : s.locals 67 = some (.f64 eps))
    (hrl : relax ≤ 2) (hg32 : g < 2 ^ 32) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 5) sD ∧
      sD.locals 12 = s.locals 12 ∧
      sD.locals 62 = some (.int IntTy.u32 (if rem < g then 0 else g)) ∧
      sD.locals 63 = some (.int IntTy.u32 (guardRelax rem g relax)) ∧
      sD.locals 60 = some (.int IntTy.u32 (guardForced rem g relax)) ∧
      sD.locals 96 = some (.f64 (epsScaled (guardRelax rem g relax) eps)) ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → r ≠ 38 → r ≠ 39 → r ≠ 63 → r ≠ 62 → r ≠ 96 → r ≠ 60 →
        sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sG', hPre, hG32, hG38, h63G, h62G, h60G, h96G, hmemG, hroG, hlocG⟩ :=
    ear_guard_canon_pre s rem g relax eps h12 h62 h63 h67 hg32 hrl hro
  have h12G : sG'.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_continue sG' rem h12G hgt
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hPre hGuard
  · rw [hlocD.get 62 (by decide) (by decide)]; exact h62G
  · rw [hlocD.get 63 (by decide) (by decide)]; exact h63G
  · rw [hlocD.get 60 (by decide) (by decide)]; exact h60G
  · rw [hlocD.get 96 (by decide) (by decide)]; exact h96G
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51 h38 h39 h63' h62' h96' h60'
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h50 h51 h63' h62' h96' h60'
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]

theorem ear_mem_guard_exit_gen (s : State) (rem g relax eps : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hle : rem ≤ 3)
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (h67 : s.locals 67 = some (.f64 eps))
    (hrl : relax ≤ 2) (hg32 : g < 2 ^ 32) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 2) sD ∧
      sD.locals 12 = s.locals 12 ∧
      sD.locals 62 = some (.int IntTy.u32 (if rem < g then 0 else g)) ∧
      sD.locals 63 = some (.int IntTy.u32 (guardRelax rem g relax)) ∧
      sD.locals 60 = some (.int IntTy.u32 (guardForced rem g relax)) ∧
      sD.locals 96 = some (.f64 (epsScaled (guardRelax rem g relax) eps)) ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → r ≠ 38 → r ≠ 39 → r ≠ 63 → r ≠ 62 → r ≠ 96 → r ≠ 60 →
        sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sG', hPre, hG32, hG38, h63G, h62G, h60G, h96G, hmemG, hroG, hlocG⟩ :=
    ear_guard_canon_pre s rem g relax eps h12 h62 h63 h67 hg32 hrl hro
  have h12G : sG'.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_exit sG' rem h12G hle
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hPre hGuard
  · rw [hlocD.get 62 (by decide) (by decide)]; exact h62G
  · rw [hlocD.get 63 (by decide) (by decide)]; exact h63G
  · rw [hlocD.get 60 (by decide) (by decide)]; exact h60G
  · rw [hlocD.get 96 (by decide) (by decide)]; exact h96G
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51 h38 h39 h63' h62' h96' h60'
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h50 h51 h63' h62' h96' h60'
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]

end Obj.C0
