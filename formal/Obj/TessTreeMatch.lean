/-
  Quad pairing as a maximum matching on the dual tree (`tobj_tess_pair`,
  tobj_tess_impl.inc).

  The dual of a polygon triangulation is a tree: in the interval form of
  `Obj.TessDP.Triang`, triangle `(i, m, j)` has the root triangles of its
  left part `[i, m]` and right part `[m, j]` as children. `BT` is that
  binary tree; `okL` / `okR` say whether a node and its left / right child
  form a strictly convex quad (the only pairs the C accepts).

  `Mt t used k`: some matching of `t`'s subtree uses `k` pairs, every pair a
  parent and child with an `ok` edge, every node in at most one pair;
  `used` says the root is paired with one of its children.

  `dp` is the C's leaf-up recurrence (by pair count; the C breaks ties by
  rectangularity): `free` = best with the root left unpaired, `any` = best
  overall. Proved (`dp_spec`): `any` bounds every matching and is attained,
  and `free` bounds every matching leaving the root unpaired and is
  attained by one. A tree's maximum matching size does not depend on the
  root, so the C (rooted at triangle 0) reaches the same count.
-/

namespace Obj.TessTreeMatch

inductive BT where
  | nil
  | node (okL okR : Bool) (l r : BT)

def BT.isNode : BT → Bool
  | .nil => false
  | .node .. => true

inductive Mt : BT → Bool → Nat → Prop
  | nil : Mt .nil false 0
  | none {okL okR l r ul ur kl kr} :
      Mt l ul kl → Mt r ur kr → Mt (.node okL okR l r) false (kl + kr)
  | left {okL okR l r ur kl kr} :
      okL = true → l.isNode = true → Mt l false kl → Mt r ur kr →
        Mt (.node okL okR l r) true (kl + kr + 1)
  | right {okL okR l r ul kl kr} :
      okR = true → r.isNode = true → Mt l ul kl → Mt r false kr →
        Mt (.node okL okR l r) true (kl + kr + 1)

/-- `(free, any)`. -/
def dp : BT → Nat × Nat
  | .nil => (0, 0)
  | .node okL okR l r =>
    let fl := (dp l).1
    let al := (dp l).2
    let fr := (dp r).1
    let ar := (dp r).2
    let f := al + ar
    let gl := if okL && l.isNode then fl + ar + 1 else 0
    let gr := if okR && r.isNode then al + fr + 1 else 0
    (f, max f (max gl gr))

theorem dp_spec : ∀ t : BT,
    (∀ u k, Mt t u k → k ≤ (dp t).2) ∧
    (∀ k, Mt t false k → k ≤ (dp t).1) ∧
    Mt t false (dp t).1 ∧
    (∃ u, Mt t u (dp t).2) ∧
    (dp t).1 ≤ (dp t).2 := by
  intro t
  induction t with
  | nil =>
    refine ⟨?_, ?_, Mt.nil, ⟨false, Mt.nil⟩, Nat.le_refl _⟩
    · intro u k h; cases h; simp [dp]
    · intro k h; cases h; simp [dp]
  | node okL okR l r ihl ihr =>
    obtain ⟨hlA, hlF, hlMf, ⟨ul, hlMa⟩, hlfa⟩ := ihl
    obtain ⟨hrA, hrF, hrMf, ⟨ur, hrMa⟩, hrfa⟩ := ihr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u k h
      cases h with
      | none hl hr =>
        have := hlA _ _ hl; have := hrA _ _ hr
        simp only [dp]; omega
      | left hok hn hl hr =>
        have := hlF _ hl; have := hrA _ _ hr
        simp only [dp, hok, hn, Bool.and_self, ite_true]; omega
      | right hok hn hl hr =>
        have := hlA _ _ hl; have := hrF _ hr
        simp only [dp, hok, hn, Bool.and_self, ite_true]; omega
    · intro k h
      cases h with
      | none hl hr =>
        have := hlA _ _ hl; have := hrA _ _ hr
        simp only [dp]; omega
    · exact Mt.none hlMa hrMa
    · -- the best of the three options is attained
      simp only [dp]
      by_cases hL : (okL && l.isNode) = true
      · by_cases hR : (okR && r.isNode) = true
        · simp only [hL, hR, ite_true]
          rw [Bool.and_eq_true] at hL hR
          rcases Nat.le_total ((dp l).1 + (dp r).2 + 1) ((dp l).2 + (dp r).1 + 1) with h | h
          · rcases Nat.le_total ((dp l).2 + (dp r).2) ((dp l).2 + (dp r).1 + 1) with h' | h'
            · refine ⟨true, ?_⟩
              rw [show max ((dp l).2 + (dp r).2) (max ((dp l).1 + (dp r).2 + 1)
                    ((dp l).2 + (dp r).1 + 1)) = (dp l).2 + (dp r).1 + 1 by omega]
              exact Mt.right hR.1 hR.2 hlMa hrMf
            · refine ⟨false, ?_⟩
              rw [show max ((dp l).2 + (dp r).2) (max ((dp l).1 + (dp r).2 + 1)
                    ((dp l).2 + (dp r).1 + 1)) = (dp l).2 + (dp r).2 by omega]
              exact Mt.none hlMa hrMa
          · rcases Nat.le_total ((dp l).2 + (dp r).2) ((dp l).1 + (dp r).2 + 1) with h' | h'
            · refine ⟨true, ?_⟩
              rw [show max ((dp l).2 + (dp r).2) (max ((dp l).1 + (dp r).2 + 1)
                    ((dp l).2 + (dp r).1 + 1)) = (dp l).1 + (dp r).2 + 1 by omega]
              exact Mt.left hL.1 hL.2 hlMf hrMa
            · refine ⟨false, ?_⟩
              rw [show max ((dp l).2 + (dp r).2) (max ((dp l).1 + (dp r).2 + 1)
                    ((dp l).2 + (dp r).1 + 1)) = (dp l).2 + (dp r).2 by omega]
              exact Mt.none hlMa hrMa
        · simp only [hL, ite_true]
          rw [if_neg hR]
          rw [Bool.and_eq_true] at hL
          rcases Nat.le_total ((dp l).2 + (dp r).2) ((dp l).1 + (dp r).2 + 1) with h' | h'
          · refine ⟨true, ?_⟩
            rw [show max ((dp l).2 + (dp r).2) (max ((dp l).1 + (dp r).2 + 1) 0)
                  = (dp l).1 + (dp r).2 + 1 by omega]
            exact Mt.left hL.1 hL.2 hlMf hrMa
          · refine ⟨false, ?_⟩
            rw [show max ((dp l).2 + (dp r).2) (max ((dp l).1 + (dp r).2 + 1) 0)
                  = (dp l).2 + (dp r).2 by omega]
            exact Mt.none hlMa hrMa
      · rw [if_neg hL]
        by_cases hR : (okR && r.isNode) = true
        · simp only [hR, ite_true]
          rw [Bool.and_eq_true] at hR
          rcases Nat.le_total ((dp l).2 + (dp r).2) ((dp l).2 + (dp r).1 + 1) with h' | h'
          · refine ⟨true, ?_⟩
            rw [show max ((dp l).2 + (dp r).2) (max 0 ((dp l).2 + (dp r).1 + 1))
                  = (dp l).2 + (dp r).1 + 1 by omega]
            exact Mt.right hR.1 hR.2 hlMa hrMf
          · refine ⟨false, ?_⟩
            rw [show max ((dp l).2 + (dp r).2) (max 0 ((dp l).2 + (dp r).1 + 1))
                  = (dp l).2 + (dp r).2 by omega]
            exact Mt.none hlMa hrMa
        · rw [if_neg hR]
          refine ⟨false, ?_⟩
          rw [show max ((dp l).2 + (dp r).2) (max 0 0) = (dp l).2 + (dp r).2 by omega]
          exact Mt.none hlMa hrMa
    · simp only [dp]; omega

/-- The recurrence's value is the maximum matching size. -/
theorem dp_max (t : BT) :
    (∃ u, Mt t u (dp t).2) ∧ ∀ u k, Mt t u k → k ≤ (dp t).2 :=
  ⟨(dp_spec t).2.2.2.1, (dp_spec t).1⟩

end Obj.TessTreeMatch
