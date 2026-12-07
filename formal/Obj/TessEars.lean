/-
  Two ears, conditional on a triangulation (the `Triang` of `Obj.TessDP`).

  Corners are `i..j` of a ring whose edges are `(k, k+1)` plus the closing
  edge `(i, j)`. An ear is a triangle of the triangulation with two sides on
  the ring: either `(k, k+1, k+2)` (an interval ear) or the root triangle
  `(i, i+1, j)` / `(i, j-1, j)` at an end corner.

  Proved, purely combinatorially:
  * `interval_ear`: every triangulation of `[i, j]` with `j >= i + 2` has a
    triangle `(k, k+1, k+2)`;
  * `two_ears`: with `j >= i + 3` there are two distinct ears;
  * `Triang.mem_ok`: every triangle `(a, m, b)` of a triangulation satisfies
    `ok a m b`.

  So if `ok a m b` states that the triangle is strictly convex and contains
  no other corner (which implies the C ear test `tobj_tess_ear_kind` = 1,
  since C only checks reflex corners), any polygon that has such a
  triangulation has two corners where the C test succeeds, and the ear
  clipper never needs its relaxed levels on it. The existence of such a
  triangulation for every simple polygon (the geometric half of Meisters'
  theorem) is assumed, not proved.
-/
import Obj.TessDP

set_option linter.unusedVariables false

namespace Obj.TessDP

variable {ok : Nat → Nat → Nat → Bool}

theorem Triang.mem_ok {i j : Nat} {L : List Tri} (h : Triang ok i j L) :
    ∀ t ∈ L, ok t.1 t.2.1 t.2.2 = true := by
  induction h with
  | edge i => simp
  | split i m j L R _ _ hok _ _ ihL ihR =>
    intro t ht
    simp only [List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · exact hok
    · exact ihL t ht
    · exact ihR t ht

theorem Triang.mem_bounds {i j : Nat} {L : List Tri} (h : Triang ok i j L) :
    ∀ t ∈ L, i ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ j := by
  induction h with
  | edge i => simp
  | split i m j L R him hmj _ hL hR ihL ihR =>
    have hl := hL.lt
    have hr := hR.lt
    intro t ht
    simp only [List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · exact ⟨Nat.le_refl _, him, hmj, Nat.le_refl _⟩
    · have := ihL t ht; omega
    · have := ihR t ht; omega

/-- Every triangulation of an interval of at least three corners has a
triangle on three consecutive corners. -/
theorem interval_ear {i j : Nat} {L : List Tri} (h : Triang ok i j L)
    (hij : i + 2 ≤ j) : ∃ k, (k, k + 1, k + 2) ∈ L ∧ i ≤ k ∧ k + 2 ≤ j := by
  induction h with
  | edge i => omega
  | split i m j L R him hmj _ hL hR ihL ihR =>
    by_cases hl : i + 2 ≤ m
    · obtain ⟨k, hk, h1, h2⟩ := ihL hl
      exact ⟨k, by simp [hk], h1, by omega⟩
    · by_cases hr : m + 2 ≤ j
      · obtain ⟨k, hk, h1, h2⟩ := ihR hr
        exact ⟨k, by simp [hk], by omega, h2⟩
      · have e1 : m = i + 1 := by omega
        have e2 : j = i + 2 := by omega
        subst e1 e2
        exact ⟨i, by simp, Nat.le_refl _, Nat.le_refl _⟩

/-- A triangle with two sides on the ring of `[i, j]`. -/
def IsEar (i j : Nat) (t : Tri) : Prop :=
  (t.2.1 = t.1 + 1 ∧ t.2.2 = t.1 + 2) ∨
  (t.1 = i ∧ t.2.2 = j ∧ (t.2.1 = i + 1 ∨ t.2.1 + 1 = j))

/-- Two ears: a triangulation of at least four corners has two distinct
triangles with two sides on the ring. -/
theorem two_ears {i j : Nat} {L : List Tri} (h : Triang ok i j L)
    (hij : i + 3 ≤ j) :
    ∃ t₁ ∈ L, ∃ t₂ ∈ L, t₁ ≠ t₂ ∧ IsEar i j t₁ ∧ IsEar i j t₂ := by
  cases h with
  | edge => omega
  | split _ m _ L R him hmj hok hL hR =>
    by_cases hl : i + 2 ≤ m
    · obtain ⟨k, hk, hk1, hk2⟩ := interval_ear hL hl
      by_cases hr : m + 2 ≤ j
      · obtain ⟨k', hk', hk1', hk2'⟩ := interval_ear hR hr
        refine ⟨(k, k + 1, k + 2), by simp [hk], (k', k' + 1, k' + 2),
          by simp [hk'], ?_, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        intro he; simp at he; omega
      · refine ⟨(k, k + 1, k + 2), by simp [hk], (i, m, j), by simp, ?_,
          Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl, Or.inr (by dsimp only; omega)⟩⟩
        intro he; simp at he; omega
    · have hr : m + 2 ≤ j := by omega
      obtain ⟨k', hk', hk1', hk2'⟩ := interval_ear hR hr
      refine ⟨(i, m, j), by simp, (k', k' + 1, k' + 2), by simp [hk'], ?_,
        Or.inr ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩, Or.inl ⟨rfl, rfl⟩⟩
      intro he; simp at he; omega

/-- The ears of `two_ears` satisfy `ok`: with an `ok` that implies the C ear
test, the ring has two corners where `tobj_tess_ear_kind` returns 1. -/
theorem two_ok_ears {i j : Nat} {L : List Tri} (h : Triang ok i j L)
    (hij : i + 3 ≤ j) :
    ∃ t₁ t₂ : Tri, t₁ ≠ t₂ ∧ IsEar i j t₁ ∧ IsEar i j t₂ ∧
      ok t₁.1 t₁.2.1 t₁.2.2 = true ∧ ok t₂.1 t₂.2.1 t₂.2.2 = true := by
  obtain ⟨t₁, h₁, t₂, h₂, hne, e₁, e₂⟩ := two_ears h hij
  exact ⟨t₁, t₂, hne, e₁, e₂, h.mem_ok t₁ h₁, h.mem_ok t₂ h₂⟩

end Obj.TessDP
