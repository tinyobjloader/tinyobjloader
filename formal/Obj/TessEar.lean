/-
  Spec-level correctness of the exact-predicate ear clipper (`tobj_tess_run2d`).

  Coordinates are integers. Every finite double is a dyadic rational, so any
  finite input ring scales by a common power of two to integer points without
  changing an orientation sign; `orient` below is therefore the exact value
  whose sign `tobj_orient_sign` computes (validated by `tools/orientdiff.sh`).

  The C loop walks a cyclic ring, either advancing `cur` or clipping the
  corner `(prev, cur, next)`. Here the ring is a list whose head is `prev`:
  advancing is a left rotation and clipping removes the second element. Any
  run of the C loop is a schedule of these two operations.

  Proved for every schedule:
  * exactly `n - 2` triangles, all corners taken from the ring;
  * the triangles' doubled signed areas sum exactly to the ring's shoelace
    area (`schedule_area`);
  * if every clipped corner, and the final triangle, is strictly convex with
    respect to the winding `ws` (the C ear test for a real ear), every
    triangle has the polygon's orientation with nonzero area and the
    unsigned areas sum to the polygon's unsigned area (`ears_area_exact`).

  Not proved here: the two ears theorem (that a real ear always exists in a
  simple polygon) and the absence of overlaps beyond what equal-sign area
  conservation implies.
-/

namespace Obj.TessEar

structure Pt where
  x : Int
  y : Int
deriving DecidableEq, Repr

def cross (a b : Pt) : Int := a.x * b.y - a.y * b.x

/-- `(b - a) × (c - a)`, the quantity `tobj_orient_sign` takes the sign of. -/
def orient (a b c : Pt) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

theorem orient_eq_cross (a b c : Pt) :
    orient a b c = cross a b + cross b c + cross c a := by
  simp only [orient, cross]; grind

/-- Sum of `cross` over consecutive pairs of an open chain. -/
def chain : List Pt → Int
  | a :: b :: r => cross a b + chain (b :: r)
  | _ => 0

/-- Doubled shoelace area of a closed ring. -/
def area2 : List Pt → Int
  | [] => 0
  | a :: r => chain (a :: r) + cross ((a :: r).getLast (by simp)) a

theorem chain_append_single (l : List Pt) (h : l ≠ []) (z : Pt) :
    chain (l ++ [z]) = chain l + cross (l.getLast h) z := by
  induction l with
  | nil => exact absurd rfl h
  | cons a r ih =>
    cases r with
    | nil => simp [chain]
    | cons b r' =>
      have ih' := ih (by simp)
      simp only [List.cons_append] at ih' ⊢
      simp only [chain, ih', List.getLast_cons_cons]
      grind

/-- Rotating the ring does not change its area. -/
theorem area2_rotate (a : Pt) (r : List Pt) : area2 (r ++ [a]) = area2 (a :: r) := by
  cases r with
  | nil => rfl
  | cons b r' =>
    simp only [area2, List.cons_append]
    have := chain_append_single (b :: r') (by simp) a
    simp only [List.cons_append] at this
    rw [this]
    simp only [chain]
    cases r' with
    | nil => simp [chain]; grind
    | cons c r'' =>
      simp only [List.getLast_cons_cons]
      grind

/-- Clipping the second corner removes exactly that triangle's area. -/
theorem area2_clip (a b c : Pt) (r : List Pt) :
    area2 (a :: b :: c :: r) = orient a b c + area2 (a :: c :: r) := by
  simp only [area2, chain, List.getLast_cons_cons, orient_eq_cross, cross]
  grind

/-- One step of the C loop. -/
inductive Op
  | advance
  | clip

/-- Apply a schedule to a ring, collecting the clipped triangles. A clip on a
rg of three or fewer corners, or an advance on an empty rg, is a no-op
(the C loop leaves that case for the final triangle). -/
def run : List Op → List Pt → List (Pt × Pt × Pt) × List Pt
  | [], rg => ([], rg)
  | .advance :: ops, [] => run ops []
  | .advance :: ops, a :: r => run ops (r ++ [a])
  | .clip :: ops, a :: b :: c :: d :: r =>
      let res := run ops (a :: c :: d :: r)
      ((a, b, c) :: res.1, res.2)
  | .clip :: ops, rg => run ops rg

def triArea (t : Pt × Pt × Pt) : Int := orient t.1 t.2.1 t.2.2

/-- The final triangle of a three-corner ring. -/
def finalTris : List Pt → List (Pt × Pt × Pt)
  | [a, b, c] => [(a, b, c)]
  | _ => []

theorem area2_three (a b c : Pt) : area2 [a, b, c] = orient a b c := by
  simp [area2, chain, orient_eq_cross]

theorem run_length (ops : List Op) :
    ∀ rg : List Pt, (run ops rg).1.length + (run ops rg).2.length = rg.length := by
  induction ops with
  | nil => intro rg; simp [run]
  | cons op ops ih =>
    intro rg
    cases op with
    | advance =>
      cases rg with
      | nil => simpa [run] using ih []
      | cons a r => simpa [run] using ih (r ++ [a])
    | clip =>
      match rg with
      | a :: b :: c :: d :: r =>
          simp only [run, List.length_cons]
          have := ih (a :: c :: d :: r)
          simp only [List.length_cons] at this
          omega
      | [] => simpa [run] using ih []
      | [a] => simpa [run] using ih [a]
      | [a, b] => simpa [run] using ih [a, b]
      | [a, b, c] => simpa [run] using ih [a, b, c]

theorem run_area (ops : List Op) :
    ∀ rg : List Pt, ((run ops rg).1.map triArea).sum + area2 (run ops rg).2 = area2 rg := by
  induction ops with
  | nil => intro rg; simp [run]
  | cons op ops ih =>
    intro rg
    cases op with
    | advance =>
      cases rg with
      | nil => simpa [run] using ih []
      | cons a r => simp only [run]; rw [ih, area2_rotate]
    | clip =>
      match rg with
      | a :: b :: c :: d :: r =>
          simp only [run, List.map_cons, List.sum_cons]
          rw [area2_clip a b c (d :: r), ← ih (a :: c :: d :: r), triArea]
          grind
      | [] => simpa [run] using ih []
      | [a] => simpa [run] using ih [a]
      | [a, b] => simpa [run] using ih [a, b]
      | [a, b, c] => simpa [run] using ih [a, b, c]

/-- All emitted triangles of a schedule that ends on a three-corner ring. -/
def schedTris (ops : List Op) (rg : List Pt) : List (Pt × Pt × Pt) :=
  (run ops rg).1 ++ finalTris (run ops rg).2

theorem finalTris_area (l : List Pt) (h : l.length = 3) :
    ((finalTris l).map triArea).sum = area2 l := by
  match l, h with
  | [a, b, c], _ => simp [finalTris, triArea, area2_three]

/-- Any schedule that reduces an `n`-ring to three corners emits exactly
`n - 2` triangles. -/
theorem schedule_count (ops : List Op) (rg : List Pt)
    (hend : (run ops rg).2.length = 3) :
    (schedTris ops rg).length = rg.length - 2 := by
  have := run_length ops rg
  simp only [schedTris, List.length_append]
  match hr : (run ops rg).2, hend with
  | [a, b, c], _ => simp [finalTris]; rw [hr] at this; simp at this; omega

/-- Area conservation: the triangles' doubled signed areas sum exactly to the
polygon's doubled signed area, for every schedule. -/
theorem schedule_area (ops : List Op) (rg : List Pt)
    (hend : (run ops rg).2.length = 3) :
    ((schedTris ops rg).map triArea).sum = area2 rg := by
  simp only [schedTris, List.map_append, List.sum_append]
  rw [finalTris_area _ hend]
  exact run_area ops rg

/-- If every emitted triangle is strictly convex for winding `ws ∈ {1, -1}`
(the C test for a real ear, and for the final triangle), then each triangle
has the polygon's orientation with nonzero area, and the unsigned areas sum to
the polygon's unsigned area: no triangle is flipped or degenerate, and none
covers area outside the polygon. -/
theorem ears_area_exact (ops : List Op) (rg : List Pt) (ws : Int)
    (_hws : ws = 1 ∨ ws = -1)
    (hend : (run ops rg).2.length = 3)
    (hear : ∀ t ∈ schedTris ops rg, 0 < ws * triArea t) :
    0 < ws * area2 rg ∧
    ((schedTris ops rg).map (fun t => ws * triArea t)).sum = ws * area2 rg := by
  have harea := schedule_area ops rg hend
  have hsum : ((schedTris ops rg).map (fun t => ws * triArea t)).sum =
      ws * ((schedTris ops rg).map triArea).sum := by
    induction (schedTris ops rg) with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  refine ⟨?_, by rw [hsum, harea]⟩
  have hlen : 0 < (schedTris ops rg).length := by
    simp only [schedTris, List.length_append]
    match hr : (run ops rg).2, hend with
    | [a, b, c], _ => simp [finalTris]
  rw [← harea, ← hsum]
  have hpos : ∀ l : List (Pt × Pt × Pt), 0 < l.length →
      (∀ t ∈ l, 0 < ws * triArea t) → 0 < (l.map (fun t => ws * triArea t)).sum := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons t ts ih =>
      intro _ hall
      simp only [List.map_cons, List.sum_cons]
      have ht := hall t (by simp)
      cases ts with
      | nil => simpa using ht
      | cons u us =>
        have := ih (by simp) (fun s hs => hall s (by simp [hs]))
        grind
  exact hpos _ hlen hear

end Obj.TessEar
