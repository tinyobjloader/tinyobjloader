/-
  Geometric groundwork for the two-ears theorem over `Int` points
  (milestones M1, M2-local of the tess proof plan).

  * M1: closed segment containment `onSeg` and intersection `segMeet` from
    exact orientation signs (the tests `tobj_tess_diagonal` uses), and a
    `Simple` ring: distinct corners, no corner on a neighbouring edge, and
    non-adjacent edges disjoint.
  * M2 (local half): the lowest-then-leftmost corner of a simple ring with at
    least three corners is never a zero turn (`lowest_turn_ne_zero`): its
    neighbours both lie above it or to its right, so if the three were
    collinear one neighbour would lie on the other's edge.

  Open (see formal/README.md): that this turn has the sign of `area2`, the
  diagonal lemma (M3), the split (M4) and the induction (M5). Those need a
  Jordan-curve style argument; the C uses the same corner only to pick the
  winding, and falls back to the shoelace sign when the turn is zero.
-/
import Obj.TessEar

namespace Obj.TessGeom

open Obj.TessEar

/-- `p` lies on the closed segment `[a, b]`. -/
def onSeg (a b p : Pt) : Prop :=
  orient a b p = 0 ∧ min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x ∧
    min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y

instance (a b p : Pt) : Decidable (onSeg a b p) := by unfold onSeg; infer_instance

def sgn (v : Int) : Int := if v > 0 then 1 else if v < 0 then -1 else 0

/-- Closed segments `[a, b]` and `[c, d]` meet. -/
def segMeet (a b c d : Pt) : Prop :=
  (sgn (orient a b c) * sgn (orient a b d) < 0 ∧ sgn (orient c d a) * sgn (orient c d b) < 0) ∨
    onSeg a b c ∨ onSeg a b d ∨ onSeg c d a ∨ onSeg c d b

instance (a b c d : Pt) : Decidable (segMeet a b c d) := by unfold segMeet; infer_instance

section Ring

variable (l : List Pt)

def pt (i : Nat) : Pt := l.getD (i % l.length) ⟨0, 0⟩
def prv (i : Nat) : Pt := pt l (i + l.length - 1)
def nxt (i : Nat) : Pt := pt l (i + 1)

/-- A simple ring: distinct corners, no corner on either neighbouring edge,
and non-adjacent edges `(i, i+1)`, `(j, j+1)` disjoint. -/
structure Simple : Prop where
  distinct : ∀ i j, i < l.length → j < l.length → i ≠ j → pt l i ≠ pt l j
  adj : ∀ i, i < l.length → ¬ onSeg (pt l i) (nxt l i) (prv l i) ∧
    ¬ onSeg (pt l i) (prv l i) (nxt l i)
  disjoint : ∀ i j, i < l.length → j < l.length → i ≠ j →
    (i + 1) % l.length ≠ j → (j + 1) % l.length ≠ i →
    ¬ segMeet (pt l i) (nxt l i) (pt l j) (nxt l j)

end Ring

/-- `p` is at or above-right of `v` in (y, x) order. -/
def lexLe (v p : Pt) : Prop := v.y < p.y ∨ (v.y = p.y ∧ v.x ≤ p.x)

/-- With `0 < b ≤ e` and `a * e = b * c`, `a` lies between `0` and `c`. -/
theorem between_of_prop (a b c e : Int) (hb : 0 < b) (hbe : b ≤ e)
    (h : a * e = b * c) : (0 ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ 0) := by
  rcases Int.lt_trichotomy a 0 with ha | ha | ha
  · right
    refine ⟨?_, Int.le_of_lt ha⟩
    apply Int.not_lt.1
    intro hac
    have h1 : b * a < b * c := Int.mul_lt_mul_of_pos_left hac hb
    have h2 : e * a ≤ b * a := Int.mul_le_mul_of_nonpos_right hbe (Int.le_of_lt ha)
    rw [Int.mul_comm e a, h] at h2
    exact Int.lt_irrefl _ (Int.lt_of_le_of_lt h2 h1)
  · subst ha
    left
    have : b * c = 0 := by rw [← h]; simp
    rcases Int.mul_eq_zero.1 this with h0 | h0
    · omega
    · omega
  · left
    refine ⟨Int.le_of_lt ha, ?_⟩
    apply Int.not_lt.1
    intro hca
    have h1 : b * c < b * a := Int.mul_lt_mul_of_pos_left hca hb
    have h2 : b * a ≤ e * a := Int.mul_le_mul_of_nonneg_right hbe (Int.le_of_lt ha)
    rw [Int.mul_comm e a, h] at h2
    exact Int.lt_irrefl _ (Int.lt_of_lt_of_le h1 h2)

/-- Two points collinear with `v` and both strictly after it in (y, x)
order: one lies on the segment from `v` to the other. -/
theorem same_ray (v u w : Pt) (hu : lexLe v u) (hw : lexLe v w) (huv : u ≠ v)
    (hwv : w ≠ v) (h0 : orient v u w = 0) : onSeg v w u ∨ onSeg v u w := by
  have hux : u.y = v.y → u.x ≠ v.x := fun h1 h2 => huv (by cases u; cases v; simp_all)
  have hwx : w.y = v.y → w.x ≠ v.x := fun h1 h2 => hwv (by cases w; cases v; simp_all)
  unfold lexLe at hu hw
  have hor : (u.x - v.x) * (w.y - v.y) = (u.y - v.y) * (w.x - v.x) := by
    unfold orient at h0; omega
  have hor' : orient v w u = 0 := by unfold orient at h0 ⊢; grind
  -- both on the horizontal ray
  by_cases hy : u.y = v.y
  · have hupos : 0 < u.x - v.x := by have := hux hy; omega
    have hwy : w.y = v.y := by
      rw [hy, Int.sub_self, Int.zero_mul] at hor
      rcases Int.mul_eq_zero.1 hor with h | h <;> omega
    have := hwx hwy
    rcases Int.le_total u.x w.x with h | h
    · left; refine ⟨hor', ?_⟩; simp only [Int.min_def, Int.max_def]; split <;> split <;> omega
    · right; refine ⟨h0, ?_⟩; simp only [Int.min_def, Int.max_def]; split <;> split <;> omega
  · have hb : 0 < u.y - v.y := by omega
    have he : 0 < w.y - v.y := by
      rcases hw with hw | ⟨hw1, _⟩
      · omega
      · exfalso
        rw [hw1, Int.sub_self, Int.mul_zero] at hor
        rcases Int.mul_eq_zero.1 hor.symm with h | h
        · omega
        · exact hwx hw1.symm (by omega)
    rcases Int.le_total (u.y - v.y) (w.y - v.y) with hbe | hbe
    · left
      have := between_of_prop (u.x - v.x) (u.y - v.y) (w.x - v.x) (w.y - v.y) hb hbe hor
      refine ⟨hor', ?_⟩; simp only [Int.min_def, Int.max_def]; split <;> split <;> omega
    · right
      have := between_of_prop (w.x - v.x) (w.y - v.y) (u.x - v.x) (u.y - v.y) he hbe (by rw [Int.mul_comm (w.x - v.x), Int.mul_comm (w.y - v.y)]; exact hor.symm)
      refine ⟨h0, ?_⟩; simp only [Int.min_def, Int.max_def]; split <;> split <;> omega

theorem orient_rot (p v q : Pt) : orient p v q = - orient v p q := by
  unfold orient; grind

/-- M2, local half: the lowest-then-leftmost corner of a simple ring is
never a zero turn. -/
theorem lowest_turn_ne_zero (l : List Pt) (hs : Simple l) (h3 : 3 ≤ l.length)
    (i : Nat) (hi : i < l.length) (hlow : ∀ j, j < l.length → lexLe (pt l i) (pt l j)) :
    orient (prv l i) (pt l i) (nxt l i) ≠ 0 := by
  intro h0
  have n := l.length
  have hp : (i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hn : (i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hpe : prv l i = pt l ((i + l.length - 1) % l.length) := by
    simp [prv, pt]
  have hne : nxt l i = pt l ((i + 1) % l.length) := by
    simp [nxt, pt]
  have hie : pt l i = pt l (i % l.length) := by simp [pt]
  have hi' : i % l.length = i := Nat.mod_eq_of_lt hi
  have hpi : (i + l.length - 1) % l.length ≠ i := by
    intro h
    have : (i + l.length - 1) % l.length = (i + (l.length - 1)) % l.length := by
      congr 1; omega
    rw [this, Nat.add_mod, hi'] at h
    have hm : (l.length - 1) % l.length = l.length - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at h
    by_cases hc : i + (l.length - 1) < l.length
    · rw [Nat.mod_eq_of_lt hc] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  have hni : (i + 1) % l.length ≠ i := by
    intro h
    by_cases hc : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt hc] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  have huv : prv l i ≠ pt l i := by
    rw [hpe, hie, hi']; exact hs.distinct _ _ hp hi hpi
  have hwv : nxt l i ≠ pt l i := by
    rw [hne, hie, hi']; exact hs.distinct _ _ hn hi hni
  have hu : lexLe (pt l i) (prv l i) := by rw [hpe]; exact hlow _ hp
  have hw : lexLe (pt l i) (nxt l i) := by rw [hne]; exact hlow _ hn
  have h0' : orient (pt l i) (prv l i) (nxt l i) = 0 := by
    have := orient_rot (prv l i) (pt l i) (nxt l i); omega
  rcases same_ray _ _ _ hu hw huv hwv h0' with h | h
  · exact (hs.adj i hi).1 h
  · exact (hs.adj i hi).2 h

end Obj.TessGeom
