/-
  Optimality of the interval DP in `tobj_tess_try_dp` (tobj_tess_impl.inc).

  Corners are ring positions `0..n-1`. A triangulation of the sub-polygon
  `i, i+1, ..., j` is either the edge `j = i + 1` (no triangle) or a root
  triangle `(i, m, j)` with `i < m < j` together with triangulations of
  `i..m` and `m..j` (`Triang`). Which root triangles are allowed is the
  abstract predicate `ok i m j`; in C it is "chords (i,j), (i,m), (m,j) are
  ring edges or proper internal diagonals and (i,m,j) is strictly convex"
  (`dpv` plus the exact `tobj_orient_sign` test). The cost is an arbitrary
  per-triangle function `c`, summed (C: the 3D shape penalty).

  `dpL d i` is the DP value of the interval `[i, i+d]`, computed exactly as
  the C loop does: `none` marks an infeasible interval (C: -1), and the
  value for `d >= 2` is the minimum over split corners `m = i+1+a` of
  `dp(i,m) + dp(m,j) + c(i,m,j)` (`scan`).

  Proved, for every `ok` and `c`:
  * `dpL_sound`: a value `some v` is the cost of an actual triangulation;
  * `dpL_optimal`: every triangulation's cost is `>= v`, and if any
    triangulation exists the DP is feasible.
  So the DP returns exactly the minimum cost over all triangulations, and
  `none` exactly when there is none. Costs are exact integers here; the C
  sums doubles, so its choice is optimal up to floating-point rounding of
  the sums (the brute-force test in tess_tester checks it to 1e-12).
-/
set_option linter.unusedVariables false

namespace Obj.TessDP

abbrev Tri := Nat × Nat × Nat

variable (ok : Nat → Nat → Nat → Bool) (c : Nat → Nat → Nat → Int)

inductive Triang : Nat → Nat → List Tri → Prop
  | edge (i : Nat) : Triang i (i + 1) []
  | split (i m j : Nat) (L R : List Tri) :
      i < m → m < j → ok i m j = true →
      Triang i m L → Triang m j R → Triang i j ((i, m, j) :: (L ++ R))

def cost (L : List Tri) : Int := (L.map fun t => c t.1 t.2.1 t.2.2).sum

def omin : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

mutual
/-- DP value of the interval `[i, i + d]`. -/
def dpL : Nat → Nat → Option Int
  | 0, _ => none
  | 1, _ => some 0
  | d + 2, i => scan d i (d + 1)
  termination_by D => (D, D)

/-- Best candidate among split offsets `a < k` (corner `m = i + 1 + a`) for
the interval `[i, i + d + 2]`. -/
def scan (d i : Nat) : Nat → Option Int
  | 0 => none
  | k + 1 =>
    omin (scan d i k)
      (if h : k ≤ d then
        if ok i (i + 1 + k) (i + d + 2) then
          match dpL (k + 1) i, dpL (d + 1 - k) (i + 1 + k) with
          | some l, some r => some (l + r + c i (i + 1 + k) (i + d + 2))
          | _, _ => none
        else none
      else none)
  termination_by k => (d + 2, k)
end

theorem omin_some_iff (a b : Option Int) (v : Int) :
    omin a b = some v ↔
      (a = some v ∧ ∀ y, b = some y → v ≤ y) ∨
      (b = some v ∧ ∀ x, a = some x → v ≤ x) := by
  cases a <;> cases b <;> simp [omin] <;> omega

theorem omin_le_left (a b : Option Int) (x : Int) (h : a = some x) :
    ∃ v, omin a b = some v ∧ v ≤ x := by
  subst h; cases b <;> simp [omin] <;> omega

theorem omin_le_right (a b : Option Int) (y : Int) (h : b = some y) :
    ∃ v, omin a b = some v ∧ v ≤ y := by
  subst h; cases a <;> simp [omin] <;> omega

theorem omin_trans_left (a b : Option Int) (x : Int)
    (h : ∃ u, a = some u ∧ u ≤ x) : ∃ v, omin a b = some v ∧ v ≤ x := by
  obtain ⟨u, rfl, hu⟩ := h
  cases b <;> simp [omin] <;> omega

theorem cost_cons (t : Tri) (L R : List Tri) :
    cost c (t :: (L ++ R)) = c t.1 t.2.1 t.2.2 + cost c L + cost c R := by
  simp [cost, List.map_append, List.sum_append]; omega

theorem Triang.lt {i j : Nat} {L : List Tri} (h : Triang ok i j L) : i < j := by
  cases h <;> omega

/-- A candidate found by `scan` comes from a real split. -/
theorem scan_some (d i k : Nat) (v : Int) (h : scan ok c d i k = some v) :
    ∃ a, a < k ∧ a ≤ d ∧ ok i (i + 1 + a) (i + d + 2) = true ∧
      ∃ l r, dpL ok c (a + 1) i = some l ∧
        dpL ok c (d + 1 - a) (i + 1 + a) = some r ∧
        v = l + r + c i (i + 1 + a) (i + d + 2) := by
  induction k generalizing v with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    rcases (omin_some_iff _ _ v).1 h with ⟨h1, _⟩ | ⟨h2, _⟩
    · obtain ⟨a, ha, rest⟩ := ih v h1
      exact ⟨a, by omega, rest⟩
    · by_cases hk : k ≤ d
      · simp only [hk, dite_true] at h2
        by_cases hok : ok i (i + 1 + k) (i + d + 2) = true
        · simp only [hok, ite_true] at h2
          split at h2
          · rename_i l r hl hr
            simp at h2
            exact ⟨k, by omega, hk, hok, l, r, hl, hr, h2.symm⟩
          · simp at h2
        · simp [hok] at h2
      · simp [hk] at h2

/-- `scan` is at most every feasible candidate below `k`. -/
theorem scan_le (d i k a : Nat) (l r : Int) (ha : a < k) (had : a ≤ d)
    (hok : ok i (i + 1 + a) (i + d + 2) = true)
    (hl : dpL ok c (a + 1) i = some l)
    (hr : dpL ok c (d + 1 - a) (i + 1 + a) = some r) :
    ∃ v, scan ok c d i k = some v ∧ v ≤ l + r + c i (i + 1 + a) (i + d + 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan]
    by_cases hak : a < k
    · exact omin_trans_left _ _ _ (ih hak)
    · have : a = k := by omega
      subst this
      apply omin_le_right
      simp [had, hok, hl, hr]

theorem dpL_sound (d : Nat) : ∀ i v, dpL ok c d i = some v →
    ∃ L, Triang ok i (i + d) L ∧ cost c L = v := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i v h
    match d, h with
    | 0, h => simp [dpL] at h
    | 1, h =>
      simp [dpL] at h
      exact ⟨[], Triang.edge i, by simp [cost, h]⟩
    | d + 2, h =>
      rw [dpL] at h
      obtain ⟨a, _, had, hok, l, r, hl, hr, rfl⟩ := scan_some ok c d i (d + 1) v h
      obtain ⟨L, hL, hcL⟩ := ih (a + 1) (by omega) i l hl
      obtain ⟨R, hR, hcR⟩ := ih (d + 1 - a) (by omega) (i + 1 + a) r hr
      refine ⟨(i, i + 1 + a, i + (d + 2)) :: (L ++ R), ?_, ?_⟩
      · have e1 : i + (a + 1) = i + 1 + a := by omega
        have e2 : i + 1 + a + (d + 1 - a) = i + (d + 2) := by omega
        rw [e1] at hL
        rw [e2] at hR
        exact Triang.split i (i + 1 + a) (i + (d + 2)) L R (by omega) (by omega)
          (by rw [show i + (d + 2) = i + d + 2 by omega]; exact hok) hL hR
      · rw [cost_cons, hcL, hcR]
        simp only
        rw [show i + (d + 2) = i + d + 2 by omega]
        omega

theorem dpL_optimal : ∀ (i j : Nat) (L : List Tri), Triang ok i j L →
    ∃ v, dpL ok c (j - i) i = some v ∧ v ≤ cost c L := by
  intro i j L h
  induction h with
  | edge i =>
    exact ⟨0, by simp [dpL], by simp [cost]⟩
  | split i m j L R him hmj hok hL hR ihL ihR =>
    obtain ⟨l, hl, hlL⟩ := ihL
    obtain ⟨r, hr, hrR⟩ := ihR
    obtain ⟨d, hd⟩ : ∃ d, j - i = d + 2 := ⟨j - i - 2, by omega⟩
    rw [hd, dpL]
    have ha : m - i - 1 < d + 1 := by omega
    have e1 : i + 1 + (m - i - 1) = m := by omega
    have e2 : i + d + 2 = j := by omega
    have hl' : dpL ok c (m - i - 1 + 1) i = some l := by
      rw [show m - i - 1 + 1 = m - i by omega]; exact hl
    have hr' : dpL ok c (d + 1 - (m - i - 1)) (i + 1 + (m - i - 1)) = some r := by
      rw [e1, show d + 1 - (m - i - 1) = j - m by omega]; exact hr
    have hok' : ok i (i + 1 + (m - i - 1)) (i + d + 2) = true := by
      rw [e1, e2]; exact hok
    obtain ⟨v, hv, hvle⟩ := scan_le ok c d i (d + 1) (m - i - 1) l r ha (by omega) hok' hl' hr'
    refine ⟨v, hv, ?_⟩
    rw [e1, e2] at hvle
    rw [cost_cons]
    simp only
    omega

/-- The DP returns exactly the minimum: feasible iff some triangulation
exists, and then its value is attained and is a lower bound. -/
theorem dpL_exact (i j : Nat) (hij : i < j) :
    (∀ v, dpL ok c (j - i) i = some v →
      (∃ L, Triang ok i j L ∧ cost c L = v) ∧
      ∀ L, Triang ok i j L → v ≤ cost c L) ∧
    (dpL ok c (j - i) i = none → ∀ L, ¬ Triang ok i j L) := by
  refine ⟨fun v hv => ⟨?_, fun L hL => ?_⟩, fun hn L hL => ?_⟩
  · obtain ⟨L, hL, hc⟩ := dpL_sound ok c (j - i) i v hv
    exact ⟨L, by rwa [show i + (j - i) = j by omega] at hL, hc⟩
  · obtain ⟨w, hw, hle⟩ := dpL_optimal ok c i j L hL
    rw [hv] at hw; cases hw; exact hle
  · obtain ⟨w, hw, _⟩ := dpL_optimal ok c i j L hL
    rw [hn] at hw; cases hw

/-- Every triangulation of `[i, j]` has exactly `j - i - 1` triangles, so a
DP solution over the whole ring `[0, n-1]` emits `n - 2`. -/
theorem Triang.length {i j : Nat} {L : List Tri} (h : Triang ok i j L) :
    L.length = j - i - 1 := by
  induction h with
  | edge i => simp
  | split i m j L R him hmj _ _ _ ihL ihR =>
    simp [List.length_append, ihL, ihR]; omega

end Obj.TessDP
