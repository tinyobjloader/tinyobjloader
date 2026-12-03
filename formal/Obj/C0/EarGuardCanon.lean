import Obj.C0.EarGuardCounterRun

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Canonical ear-loop guard: execute the guard/relax counter chain, move its
result into the relax register, then the `remaining > 3` branch. No new
function ids are needed. -/

private theorem ear_guard_canon_pre
    (s : State) (over under g relax : Nat)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = 0 ∨ over = 1) (hunder : under = 0 ∨ under = 1)
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sG', RunsCall earMemLoopProg s
        (earGuardCounterInstrsCanon ++ [.mov 63 37]) .normal sG' ∧
      sG'.locals 32 = some (.int IntTy.u32 (g * (1 - over))) ∧
      sG'.locals 38 = some (.int IntTy.u32 (over &&& (1 - under))) ∧
      sG'.locals 63 = some (.int IntTy.u32
        (((relax + 1) * (over &&& under)) ||| (relax * (1 - over)))) ∧
      sG'.mem = s.mem ∧ sG'.ro = s.ro ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 38 → r ≠ 39 → r ≠ 63 → sG'.locals r = s.locals r) := by
  obtain ⟨sG, hChain, hG32, hG37, hG38, hmemG, hroG, hlocG⟩ :=
    ear_guard_counter_run s g over under relax h60 h61 h62 h63 hover hunder hg32 hrl hro
  let sG' : State := { sG with locals := sG.locals.upd 63 (.int IntTy.u32
    (((relax + 1) * (over &&& under)) ||| (relax * (1 - over)))) }
  have hmov : StepCall earMemLoopProg sG (.mov 63 37) .normal sG' := by
    exact StepCall.lift (StepF.mov hG37)
  refine ⟨sG', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.append_normal hChain (RunsCall.step hmov RunsCall.nil)
  · simpa [sG', Locals.upd] using hG32
  · simpa [sG', Locals.upd] using hG38
  · simp [sG', Locals.upd]
  · simp [sG', hmemG, Locals.upd]
  · simp [sG', hroG, Locals.upd]
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h63'
    by_cases hr : r = 63
    · exact (h63' hr).elim
    · simp [sG', Locals.upd, hr]
      exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h63'

theorem ear_mem_guard_continue_canon (s : State) (rem over under g relax : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hgt : 3 < rem)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = 0 ∨ over = 1) (hunder : under = 0 ∨ under = 1)
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 5) sD ∧
      sD.locals 12 = s.locals 12 ∧
      sD.locals 32 = some (.int IntTy.u32 (g * (1 - over))) ∧
      sD.locals 38 = some (.int IntTy.u32 (over &&& (1 - under))) ∧
      sD.locals 63 = some (.int IntTy.u32
        (((relax + 1) * (over &&& under)) ||| (relax * (1 - over)))) ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → r ≠ 38 → r ≠ 39 → r ≠ 63 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sG', hPre, hG32, hG38, h63G, hmemG, hroG, hlocG⟩ :=
    ear_guard_canon_pre s over under g relax h60 h61 h62 h63 hover hunder hg32 hrl hro
  have h12G : sG'.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_continue sG' rem h12G hgt
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hPre hGuard
  · rw [hlocD.get 32 (by decide) (by decide)]
    exact hG32
  · rw [hlocD.get 38 (by decide) (by decide)]
    exact hG38
  · rw [hlocD.get 63 (by decide) (by decide)]
    exact h63G
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51 h38 h39 h63'
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h63'
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]

theorem ear_mem_guard_exit_canon (s : State) (rem over under g relax : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hle : rem ≤ 3)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = 0 ∨ over = 1) (hunder : under = 0 ∨ under = 1)
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 2) sD ∧
      sD.locals 12 = s.locals 12 ∧
      sD.locals 32 = some (.int IntTy.u32 (g * (1 - over))) ∧
      sD.locals 38 = some (.int IntTy.u32 (over &&& (1 - under))) ∧
      sD.locals 63 = some (.int IntTy.u32
        (((relax + 1) * (over &&& under)) ||| (relax * (1 - over)))) ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → r ≠ 38 → r ≠ 39 → r ≠ 63 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sG', hPre, hG32, hG38, h63G, hmemG, hroG, hlocG⟩ :=
    ear_guard_canon_pre s over under g relax h60 h61 h62 h63 hover hunder hg32 hrl hro
  have h12G : sG'.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_exit sG' rem h12G hle
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hPre hGuard
  · rw [hlocD.get 32 (by decide) (by decide)]
    exact hG32
  · rw [hlocD.get 38 (by decide) (by decide)]
    exact hG38
  · rw [hlocD.get 63 (by decide) (by decide)]
    exact h63G
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51 h38 h39 h63'
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h63'
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]

end Obj.C0
