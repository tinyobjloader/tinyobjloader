/-
  The exact n == 4 diagonal choice of `tobj_tess_polygon_core`.

  With `s(a,b,c)` the exact sign of `orient a b c` (C: `tobj_orient_sign` on
  the projected corners), diagonal 0-2 is taken as internal iff
  `s(0,1,2) != 0` and `s(0,1,2) = s(0,2,3)`, and 1-3 likewise with
  `s(1,2,3)`, `s(1,3,0)`. If exactly one is internal it is used; otherwise
  (both or neither) the shorter 3D diagonal decides, abstracted here as the
  boolean `short02`, and the face is DEGENERATE exactly when neither is.

  Proved:
  * `choose_internal`: if either diagonal is internal, the chosen one is;
  * `quad_ok`: when the face is reported OK, both emitted triangles have
    the same nonzero orientation, and their doubled areas sum exactly to
    the quad's shoelace area (so neither is flipped or degenerate and they
    cover the quad without overlap in signed area).
-/
import Obj.TessEar

namespace Obj.TessQuad

open Obj.TessEar

def sgn (v : Int) : Int := if 0 < v then 1 else if v < 0 then -1 else 0

/-- Diagonal 0-2 of quad `p0 p1 p2 p3` is internal. -/
def d02 (p0 p1 p2 p3 : Pt) : Bool :=
  sgn (orient p0 p1 p2) != 0 && sgn (orient p0 p1 p2) == sgn (orient p0 p2 p3)

/-- Diagonal 1-3 is internal. -/
def d13 (p0 p1 p2 p3 : Pt) : Bool :=
  sgn (orient p1 p2 p3) != 0 && sgn (orient p1 p2 p3) == sgn (orient p1 p3 p0)

/-- The C choice: `true` splits along 0-2. -/
def split02 (p0 p1 p2 p3 : Pt) (short02 : Bool) : Bool :=
  if d02 p0 p1 p2 p3 && !d13 p0 p1 p2 p3 then true
  else if d13 p0 p1 p2 p3 && !d02 p0 p1 p2 p3 then false
  else short02

/-- The status is OK iff some diagonal is internal. -/
def statusOk (p0 p1 p2 p3 : Pt) : Bool := d02 p0 p1 p2 p3 || d13 p0 p1 p2 p3

/-- The two emitted triangles. -/
def tris (p0 p1 p2 p3 : Pt) (short02 : Bool) : List (Pt × Pt × Pt) :=
  if split02 p0 p1 p2 p3 short02 then [(p0, p1, p2), (p0, p2, p3)]
  else [(p0, p1, p3), (p1, p2, p3)]

theorem choose_internal (p0 p1 p2 p3 : Pt) (short02 : Bool)
    (h : statusOk p0 p1 p2 p3 = true) :
    (split02 p0 p1 p2 p3 short02 = true → d02 p0 p1 p2 p3 = true) ∧
    (split02 p0 p1 p2 p3 short02 = false → d13 p0 p1 p2 p3 = true) := by
  unfold statusOk at h
  unfold split02
  cases h02 : d02 p0 p1 p2 p3 <;> cases h13 : d13 p0 p1 p2 p3 <;>
    simp_all

theorem sgn_pos {v : Int} : sgn v = 1 ↔ 0 < v := by
  unfold sgn; split <;> (try split) <;> omega

theorem sgn_neg {v : Int} : sgn v = -1 ↔ v < 0 := by
  unfold sgn; split <;> (try split) <;> omega

theorem sgn_cases (v : Int) : sgn v = 1 ∨ sgn v = -1 ∨ sgn v = 0 := by
  unfold sgn; split <;> (try split) <;> simp

/-- Two values with the same nonzero sign `w`: both have sign `w`. -/
theorem same_sign {x y : Int} (h1 : sgn x ≠ 0) (h2 : sgn x = sgn y) :
    ∃ w : Int, (w = 1 ∨ w = -1) ∧ 0 < w * x ∧ 0 < w * y := by
  rcases sgn_cases x with hx | hx | hx
  · have hy : sgn y = 1 := by rw [← h2, hx]
    exact ⟨1, Or.inl rfl, by have := sgn_pos.1 hx; omega,
      by have := sgn_pos.1 hy; omega⟩
  · have hy : sgn y = -1 := by rw [← h2, hx]
    exact ⟨-1, Or.inr rfl, by have := sgn_neg.1 hx; omega,
      by have := sgn_neg.1 hy; omega⟩
  · exact absurd hx h1

theorem area2_quad02 (p0 p1 p2 p3 : Pt) :
    area2 [p0, p1, p2, p3] = orient p0 p1 p2 + orient p0 p2 p3 := by
  rw [area2_clip p0 p1 p2 [p3], area2_three]

theorem area2_quad13 (p0 p1 p2 p3 : Pt) :
    area2 [p0, p1, p2, p3] = orient p1 p2 p3 + orient p1 p3 p0 := by
  rw [← area2_rotate p0 [p1, p2, p3]]
  exact area2_quad02 p1 p2 p3 p0

/-- Reported OK: both triangles share a nonzero orientation `w` and their
areas add up to the quad's. -/
theorem quad_ok (p0 p1 p2 p3 : Pt) (short02 : Bool)
    (h : statusOk p0 p1 p2 p3 = true) :
    ∃ w : Int, (w = 1 ∨ w = -1) ∧
      (∀ t ∈ tris p0 p1 p2 p3 short02, 0 < w * triArea t) ∧
      ((tris p0 p1 p2 p3 short02).map triArea).sum = area2 [p0, p1, p2, p3] := by
  have hc := choose_internal p0 p1 p2 p3 short02 h
  unfold tris
  cases hs : split02 p0 p1 p2 p3 short02
  · have hd := hc.2 hs
    simp only [d13, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hd
    obtain ⟨w, hw, h1, h2⟩ := same_sign hd.1 hd.2
    refine ⟨w, hw, ?_, ?_⟩
    · intro t ht
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · -- (p0, p1, p3) = (p1, p3, p0) rotated
        have : orient p0 p1 p3 = orient p1 p3 p0 := by
          simp only [orient]; grind
        simp only [triArea]; rw [this]; exact h2
      · simpa [triArea] using h1
    · simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, triArea]
      rw [area2_quad13]
      have : orient p0 p1 p3 = orient p1 p3 p0 := by simp only [orient]; grind
      omega
  · have hd := hc.1 hs
    simp only [d02, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hd
    obtain ⟨w, hw, h1, h2⟩ := same_sign hd.1 hd.2
    refine ⟨w, hw, ?_, ?_⟩
    · intro t ht
      simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simpa [triArea] using h1
      · simpa [triArea] using h2
    · simp only [ite_true, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, triArea]
      rw [area2_quad02]
      omega

end Obj.TessQuad
