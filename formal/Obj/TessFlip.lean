/-
  Diagonal flips (`tobj_tess_improve`, tobj_tess_impl.inc).

  The flip pass replaces two triangles sharing the edge `A B`,
  `(A, B, x)` and `(B, A, y)`, by `(A, y, x)` and `(y, B, x)`, at positions
  `i` and `j` of the triangle list. Proved:

  * `flip_area`: the two pairs have the same doubled signed area sum, so
    `flipL_area`: a flip keeps the list's total (`schedule_area` of
    `Obj.TessEar` stays true after any number of flips) and its length.
  * `flipL_pos`: if both new triangles are strictly convex for winding
    `ws` (the exact orientation test the C runs before every flip), every
    triangle of a list that was all strictly convex stays so: flips never
    produce a flipped or degenerate triangle.
  * `decreasing_bound`: a run of steps that each strictly lower a natural
    measure (the AREA pass's sum of squared doubled areas, an `Int` square
    sum over integer points) takes at most the initial measure's value
    steps, so the exact AREA pass terminates. (The C compares in floating
    point with a relative margin and also caps the flip count.)
-/
import Obj.TessIncircle

namespace Obj.TessFlip

open Obj.TessEar

abbrev Tri := Pt × Pt × Pt

theorem flip_area (A B x y : Pt) :
    triArea (A, B, x) + triArea (B, A, y) = triArea (A, y, x) + triArea (y, B, x) := by
  simp only [triArea, orient]; grind

def lift (p : Pt) : Int := p.x * p.x + p.y * p.y

def liftedScore (a b c : Pt) : Int := orient a b c * (lift a + lift b + lift c)

theorem lawson_score (a b x y : Pt) :
    liftedScore a b x + liftedScore b a y -
      (liftedScore a y x + liftedScore y b x) = incircle a b x y := by
  simp only [liftedScore, lift, orient, incircle]
  grind

theorem lawson_decreases (a b x y : Pt) (ws : Int)
    (h : 0 < ws * incircle a b x y) :
    ws * (liftedScore a y x + liftedScore y b x) <
      ws * (liftedScore a b x + liftedScore b a y) := by
  rw [← lawson_score] at h
  rw [Int.mul_sub] at h
  omega

/-- Sum of `f` after `set`: the old entry is replaced by the new one. -/
theorem sum_set (f : Tri → Int) :
    ∀ (L : List Tri) (i : Nat) (v : Tri) (h : i < L.length),
      ((L.set i v).map f).sum = (L.map f).sum - f (L[i]'h) + f v := by
  intro L
  induction L with
  | nil => intro i v h; simp at h
  | cons a L ih =>
    intro i v h
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons,
        List.getElem_cons_succ]
      rw [ih i v (by simp at h; omega)]
      omega

/-- The flip at positions `i ≠ j`. -/
def flipL (L : List Tri) (i j : Nat) (A B x y : Pt) : List Tri :=
  (L.set i (A, y, x)).set j (y, B, x)

theorem flipL_length (L : List Tri) (i j : Nat) (A B x y : Pt) :
    (flipL L i j A B x y).length = L.length := by
  simp [flipL]

theorem flipL_area (L : List Tri) (i j : Nat) (A B x y : Pt)
    (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    (hti : L[i]'hi = (A, B, x)) (htj : L[j]'hj = (B, A, y)) :
    ((flipL L i j A B x y).map triArea).sum = (L.map triArea).sum := by
  unfold flipL
  rw [sum_set _ _ j _ (by simp; omega), sum_set _ _ i _ hi]
  have hj' : (L.set i (A, y, x))[j]'(by simp; omega) = (B, A, y) := by
    simp only [List.getElem_set, if_neg hij]; exact htj
  rw [hj', hti]
  have := flip_area A B x y
  omega

theorem flipL_pos (L : List Tri) (i j : Nat) (A B x y : Pt) (ws : Int)
    (hall : ∀ t ∈ L, 0 < ws * triArea t)
    (h1 : 0 < ws * triArea (A, y, x)) (h2 : 0 < ws * triArea (y, B, x)) :
    ∀ t ∈ flipL L i j A B x y, 0 < ws * triArea t := by
  intro t ht
  unfold flipL at ht
  rcases List.mem_or_eq_of_mem_set ht with ht | ht
  · rcases List.mem_or_eq_of_mem_set ht with ht | ht
    · exact hall t ht
    · rw [ht]; exact h1
  · rw [ht]; exact h2

/-- `run` follows `s` with every step strictly lowering `μ`. -/
def Desc {σ : Type} (μ : σ → Nat) : σ → List σ → Prop
  | _, [] => True
  | s, b :: r => μ b < μ s ∧ Desc μ b r

/-- Such a run has at most `μ s₀` steps. -/
theorem decreasing_bound {σ : Type} (μ : σ → Nat) :
    ∀ (run : List σ) (s₀ : σ), Desc μ s₀ run → run.length ≤ μ s₀ := by
  intro run
  induction run with
  | nil => intro _ _; simp
  | cons s run ih =>
    intro s₀ h
    have := ih s h.2
    simp only [List.length_cons]
    have := h.1
    omega

/-- The AREA objective: the sum of squared doubled areas, a natural number. -/
def sqSum (L : List Tri) : Nat := (L.map fun t => (triArea t).natAbs ^ 2).sum

end Obj.TessFlip
