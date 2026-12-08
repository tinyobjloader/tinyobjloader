/-
  The control loop of `tobj_tess_run2d` (tobj_tess.c), for any ear oracle.

  The C walks the ring from `cur` with a guard counter and a relax level:

      while (remaining > 3) {
        kind = relax == 0 ? K0 : relax == 1 ? K1 : clip;
        if (kind) { clip cur; cur = nxt[next]; guard = 0; relax = 0; }
        else { cur = nxt[cur]; if (++guard > remaining) { relax++; guard = 0; } }
      }

  The ring is modelled as the list starting at `prv[cur]`, so `cur` is its
  second element. A clip emits `(prv, cur, nxt)` and the walk resumes two
  corners on: `Op.clip` then `Op.advance` of `Obj.TessEar.run`. A step
  without a clip is one `Op.advance`. `K0`, `K1` are arbitrary (the C uses
  the exact ear test, with or without the z-order index, and the convexity
  test; `tools/walkdiff.sh` checks the C against `WalkDiff.lean`).

  Proved, for every oracle:
  * `go_ends`: with `need` steps of fuel (`walkFuel n`, quadratic in `n`)
    the loop always reduces the ring to three corners (it never loops
    forever: relax level 2 clips unconditionally);
  * `walk_count`, `walk_area`: hence it emits exactly `n - 2` triangles whose
    doubled signed areas sum exactly to the polygon's (`schedule_count`,
    `schedule_area` of `Obj.TessEar`).
-/
import Obj.TessEar

namespace Obj.TessWalk

open Obj.TessEar

variable {α : Type}

/-- The C's choice: relax 0 asks `K0`, relax 1 asks `K1`, relax 2 clips. -/
def dec (K0 K1 : List α → Bool) (l : List α) (r : Nat) : Bool :=
  if r = 0 then K0 l else if r = 1 then K1 l else true

theorem dec_two (K0 K1 : List α → Bool) (l : List α) (r : Nat) (h : 2 ≤ r) :
    dec K0 K1 l r = true := by
  unfold dec; rw [if_neg (by omega), if_neg (by omega)]

/-- The ops the C loop performs from ring `l` (list from `prv[cur]`), guard
`g` and relax level `r`, with `f` steps of fuel. -/
def go (K0 K1 : List α → Bool) : Nat → List α → Nat → Nat → List Op
  | 0, _, _, _ => []
  | f + 1, l, g, r =>
    match l with
    | a :: b :: c :: d :: rest =>
      if dec K0 K1 l r then
        .clip :: .advance :: go K0 K1 f (c :: d :: rest ++ [a]) 0 0
      else if g + 1 > rest.length + 4 then
        .advance :: go K0 K1 f (b :: c :: d :: rest ++ [a]) 0 (r + 1)
      else
        .advance :: go K0 K1 f (b :: c :: d :: rest ++ [a]) (g + 1) r
    | _ => []

/-- Fuel for a whole ring of `m` corners from guard 0, relax 0. -/
def walkFuel : Nat → Nat
  | 0 => 0
  | m + 1 => if m + 1 ≤ 3 then 0 else 3 * (m + 2) + 1 + walkFuel m

/-- Fuel left to finish from guard `g`, relax `r` on `m` corners. -/
def need (m g r : Nat) : Nat := (2 - r) * (m + 1) + (m + 1 - g) + 1 + walkFuel (m - 1)

theorem walkFuel_succ (m : Nat) (h : 4 ≤ m + 1) :
    walkFuel (m + 1) = 3 * (m + 2) + 1 + walkFuel m := by
  simp only [walkFuel]; rw [if_neg (by omega)]

theorem walkFuel_three : walkFuel 3 = 0 := by decide

/-- `need` on `L + 4` corners, unfolded. -/
theorem need_eq (L g r : Nat) :
    need (L + 4) g r = (2 - r) * (L + 5) + (L + 5 - g) + 1 + walkFuel (L + 3) := rfl

/-- From a fresh lap on `L + 3` corners, `walkFuel (L+3)` covers `need`. -/
theorem need_fresh (L : Nat) (h : 4 ≤ L + 3) :
    need (L + 3) 0 0 ≤ walkFuel (L + 3) := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  rw [show M + 1 + 3 = (M + 3) + 1 by omega, walkFuel_succ (M + 3) (by omega)]
  unfold need
  rw [show M + 3 + 1 - 1 = M + 3 by omega]
  omega

theorem go_ends (K0 K1 : List Pt → Bool) :
    ∀ (f : Nat) (l : List Pt) (g r : Nat), 3 ≤ l.length → g ≤ l.length → r ≤ 2 →
      (4 ≤ l.length → need l.length g r ≤ f) →
      (run (go K0 K1 f l g r) l).2.length = 3 := by
  intro f
  induction f with
  | zero =>
    intro l g r h3 _ _ hf
    match l, h3 with
    | [a, b, c], _ => rfl
    | a :: b :: c :: d :: rest, _ =>
      have := hf (by simp); simp [need] at this
  | succ f ih =>
    intro l g r h3 hg hr hf
    match l, h3 with
    | [a, b, c], _ => rfl
    | a :: b :: c :: d :: rest, _ =>
      have hf' : need (rest.length + 4) g r ≤ f + 1 := hf (by simp)
      have hg' : g ≤ rest.length + 4 := by simpa using hg
      rw [need_eq] at hf'
      have hlen1 : (c :: d :: rest ++ [a]).length = rest.length + 3 := by simp
      have hlen2 : (b :: c :: d :: rest ++ [a]).length = rest.length + 4 := by simp
      simp only [go]
      by_cases hk : dec K0 K1 (a :: b :: c :: d :: rest) r = true
      · rw [if_pos hk]
        apply ih
        · omega
        · omega
        · omega
        · intro h4
          rw [hlen1] at h4 ⊢
          have := need_fresh rest.length h4
          have hw := walkFuel_succ (rest.length + 3) (by omega)
          omega
      · rw [if_neg hk]
        have hr2 : r < 2 := by
          rcases Nat.lt_or_ge r 2 with h | h
          · exact h
          · exact absurd (dec_two K0 K1 _ r h) hk
        by_cases hgg : g + 1 > rest.length + 4
        · rw [if_pos hgg]
          apply ih
          · omega
          · omega
          · omega
          · intro _
            rw [hlen2, need_eq]
            have : (2 - r) * (rest.length + 5) =
                (2 - (r + 1)) * (rest.length + 5) + (rest.length + 5) := by
              rw [show 2 - r = (2 - (r + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
        · rw [if_neg hgg]
          apply ih
          · omega
          · omega
          · omega
          · intro _
            rw [hlen2, need_eq]
            omega

theorem go_ends_fresh (K0 K1 : List Pt → Bool) (l : List Pt) (h3 : 3 ≤ l.length) :
    (run (go K0 K1 (walkFuel l.length) l 0 0) l).2.length = 3 := by
  apply go_ends K0 K1 _ l 0 0 h3 (Nat.zero_le _) (by decide)
  intro h4
  obtain ⟨L, hL⟩ : ∃ L, l.length = L + 3 := ⟨l.length - 3, by omega⟩
  rw [hL]
  exact need_fresh L (by omega)

/-- The C loop on an `n`-ring (`n ≥ 3`) from `cur = 0`: emits exactly
`n - 2` triangles, for every ear oracle. -/
theorem walk_count (K0 K1 : List Pt → Bool) (l : List Pt) (h3 : 3 ≤ l.length) :
    (schedTris (go K0 K1 (walkFuel l.length) l 0 0) l).length = l.length - 2 :=
  schedule_count _ _ (go_ends_fresh K0 K1 l h3)

/-- ... and their doubled signed areas sum exactly to the polygon's. -/
theorem walk_area (K0 K1 : List Pt → Bool) (l : List Pt) (h3 : 3 ≤ l.length) :
    ((schedTris (go K0 K1 (walkFuel l.length) l 0 0) l).map triArea).sum = area2 l :=
  schedule_area _ _ (go_ends_fresh K0 K1 l h3)

end Obj.TessWalk
