import Obj.C0.EarScriptAuto

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # Termination of the ear loop

The guard/relax logic alone forces progress, whatever the geometry: consecutive rotations bump the guard;
when `guard > remaining` the loop escalates `relax` (twice at most) and, at relax 2, forces a clip.  So
between two clips there are at most `3 * rem + 5` rotations/escalations, and the simulation `autoScript`
reaches three vertices within `earFuel n` iterations. -/

/-- Rotation budget before a clip is forced: `(2 - relax) * (rem + 2) + (rem + 1 - guard)`. -/
def rotBudget (rem g r : Nat) : Nat := (2 - r) * (rem + 2) + (rem + 1 - g)

/-- Iteration bound for the clips from `m` down to 4 vertices. -/
def clipsBudget : Nat → Nat
  | 0 => 0
  | m + 1 => clipsBudget m + 3 * (m + 1) + 6

def earFuel (n : Nat) : Nat := rotBudget n 0 0 + 1 + clipsBudget (n - 1)

section T
variable (no po ro p2o wind eps : Nat) (P2 : Block)

theorem autoScript_wf : ∀ (f : Nat) (σ : DS) (g r : Nat), 3 ≤ σ.rem → r ≤ 2 → g ≤ σ.rem + 1 →
    rotBudget σ.rem g r + 1 + clipsBudget (σ.rem - 1) ≤ f →
    ScriptWF (autoScript no po ro p2o wind eps P2 f σ g r) σ.rem := by
  intro f
  induction f with
  | zero =>
      intro σ g r h3 hr hg hf
      simp [rotBudget] at hf
  | succ f ih =>
      intro σ g r h3 hr hg hf
      by_cases h : σ.rem ≤ 3
      · have : σ.rem = 3 := by omega
        simp [autoScript, h, ScriptWF, this]
      · have h4 : 4 ≤ σ.rem := by omega
        by_cases hc : autoClip no ro p2o wind eps P2 σ g r = true
        · simp only [autoScript, h, if_false, hc, if_true, ScriptWF]
          refine ⟨by omega, ?_⟩
          have := ih (dsClip no po ro p2o wind eps P2 σ) 0 0 (by show 3 ≤ σ.rem - 1; omega) (by omega)
            (by show 0 ≤ σ.rem - 1 + 1; omega) (by
              show rotBudget (σ.rem - 1) 0 0 + 1 + clipsBudget (σ.rem - 1 - 1) ≤ f
              obtain ⟨m, hm⟩ : ∃ m, σ.rem = m + 2 := ⟨σ.rem - 2, by omega⟩
              rw [hm] at hf ⊢
              simp [rotBudget, clipsBudget] at hf ⊢
              omega)
          exact this
        · have hc' : ¬ (guardForced σ.rem g r = 1 ∨
              clipVal no ro p2o wind (epsR σ.rem g r eps) P2 σ = 1) := by
            intro h; apply hc; simpa [autoClip] using h
          have hf0 : guardForced σ.rem g r = 0 := by
            have := guardForced_le σ.rem g r
            omega
          simp only [autoScript, h, if_false, hc, Bool.false_eq_true, ScriptWF]
          refine ⟨by omega, ?_⟩
          have hf0' : ¬ (σ.rem < g ∧ ¬ r < 2) := by
            intro ⟨a, b⟩; simp [guardForced, a, b] at hf0
          have := ih (dsRot no po σ) ((if σ.rem < g then 0 else g) + 1) (guardRelax σ.rem g r)
            (by show 3 ≤ σ.rem; omega) ?_ ?_ ?_
          · exact this
          · unfold guardRelax; split <;> (try split) <;> omega
          · show _ ≤ σ.rem + 1; split <;> omega
          · show rotBudget σ.rem _ _ + 1 + clipsBudget (σ.rem - 1) ≤ f
            unfold rotBudget guardRelax
            by_cases ho : σ.rem < g
            · have hr2 : r < 2 := by by_cases x : r < 2 <;> simp_all
              have hgg : g = σ.rem + 1 := by omega
              subst hgg
              rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
                simp [ho, hr2] at hf ⊢ <;> unfold rotBudget at hf <;> omega
            · simp [ho] at hf ⊢
              unfold rotBudget at hf
              omega

end T


theorem clipsBudget_eq : ∀ m, 2 * clipsBudget m = 3 * (m * m) + 15 * m := by
  intro m
  induction m with
  | zero => simp [clipsBudget]
  | succ m ih =>
      simp only [clipsBudget]
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [this]; omega

theorem earFuel_lt (n : Nat) (hn : n ≤ 2 ^ 14) : earFuel n < 2 ^ 31 := by
  unfold earFuel rotBudget
  have h1 := clipsBudget_eq (n - 1)
  have h2 : (n - 1) * (n - 1) ≤ 2 ^ 14 * 2 ^ 14 := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (2 : Nat) ^ 14 * 2 ^ 14 = 268435456 := by decide
  have h4 : (2 : Nat) ^ 31 = 2147483648 := by decide
  omega

/-- **Wired `run2d`, total**: no script, no termination hypothesis (`n ≤ 2^14`): the loop's decisions are
derived from the state and the simulation provably reaches three vertices. -/
theorem run2d_wired_total (s : State) (n : Nat)
    (ob oo kb ko nb no pb po p2b p2o rb ro flags mask : Nat) (O K N P P2 R : Block)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n)) (h3 : s.locals 3 = some (.int IntTy.u32 0))
    (h4 : s.locals 4 = some (.ptr nb no)) (h5 : s.locals 5 = some (.ptr pb po))
    (h6 : s.locals 6 = some (.ptr p2b p2o)) (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h13 : s.locals 13 = some (.int IntTy.u32 0)) (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h15 : s.locals 15 = some (.int IntTy.u32 0)) (h27 : s.locals 27 = some (.int IntTy.u32 0))
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (h60 : s.locals 60 = some (.int IntTy.u32 0)) (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 0)) (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h65 : s.locals 65 = some (.f64 0)) (h68 : s.locals 68 = some (.int IntTy.i32 0))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hN : s.mem nb = some N)
    (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2) (hR : s.mem rb = some R)
    (hflags : Nat.land flags mask = 0)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0) (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN j = j + 1)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hn5 : 5 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hreflex : ∃ i < n, fillBit P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) i = 1)
    (hd : ob ≠ kb ∧ nb ≠ pb ∧ ob ≠ nb ∧ ob ≠ pb ∧ kb ≠ nb ∧ kb ≠ pb ∧
      rb ≠ ob ∧ rb ≠ kb ∧ rb ≠ nb ∧ rb ≠ pb ∧ rb ≠ p2b ∧ nb ≠ p2b ∧ pb ≠ p2b ∧
      ob ≠ p2b ∧ kb ≠ p2b)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall run2dWiredProg s run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem ob = some (scOut oo ko no po ro p2o (run2dWind P2 p2o n) (run2dEps P2 p2o n) P2
        (runAuto (earFuel n) n no po ro p2o N P R P2)
        ⟨ringFoldN N no n n, ringFoldP P po n n,
         fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n, n - 1, 0, n⟩ 0 O K).1 ∧
      sF.mem kb = some (kFold K ko (n - 2)) := by
  refine run2d_wired_auto s n (earFuel n) ob oo kb ko nb no pb po p2b p2o rb ro flags mask O K N P P2 R
    h0 h1 h2 h3 h4 h5 h6 h12 h13 h14 h15 h27 h31 h32 h60 h61 h62 h63 h65 h68 h89 hO hK hN hP hP2 hR
    hflags hcnt hbk hkn hb0 hb1 hb2 hn5 hn31 hnidx hpidx hp2 hRl hreflex ?_ (by omega) hd hro
  exact autoScript_wf no po ro p2o (run2dWind P2 p2o n) (run2dEps P2 p2o n) P2 (earFuel n) _ 0 0
    (by show 3 ≤ n; omega) (by omega) (by show 0 ≤ n + 1; omega)
    (by show rotBudget n 0 0 + 1 + clipsBudget (n - 1) ≤ earFuel n; exact Nat.le_refl _)

end Obj.C0
