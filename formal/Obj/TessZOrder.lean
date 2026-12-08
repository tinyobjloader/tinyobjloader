/-
  Soundness of the z-order ear search (`tobj_tess_ear_z`, tobj_tess.c).

  The search may skip a corner only if that corner cannot lie in the
  candidate ear's closed triangle. It visits, from the ear corner `cur` in a
  list of live corners sorted by Morton key, every corner forward while the
  key is `<= hi` and backward while it is `>= lo`, where `lo`/`hi` are the
  keys of the triangle's bounding box corners. Proved here:

  * `zq_eq`: the cast-free quantiser (`tobj_tess_zq`: 15 steps adding
    `16384, 8192, ..., 1` while `t >= acc + step`) returns `t` clamped to
    `[0, 32767]`. A double `t` compares with an integer `v` exactly as its
    floor does, and the partial sums `acc + step` are exact in binary64, so
    `t` is modelled by its floor `T : Int` (NaN behaves as `T < 0`).
    Hence `zq_mono`: the quantiser is monotone.
  * `key_mono` / `key_box`: the Morton interleave `key x y` (`zint`, a
    reference definition; the C bit trick `tobj_tess_spread` is checked
    against it for all 2^15 inputs by `tests/tess_fixtures.c`) is monotone
    in each coordinate, so a point whose quantised coordinates lie in the
    quantised box has a key between the box corners' keys.
  * `takeWhile_complete`: in a list sorted by key, walking from the start
    while `key <= hi` reaches every element with `key <= hi`; applied to the
    corners after `cur` (forward) and before it (backward, reversed), the
    two walks together reach every live corner with key in `[lo, hi]`.

  Together: the pruned search tests every corner that could block the ear,
  so it returns the same answer as the full scan of `tobj_tess_ear_kind`.
-/

namespace Obj.TessZOrder

/-! ### The quantiser -/

/-- One step of the bit search: add `b` if `t >= q + b`. -/
def step (T : Int) (q b : Nat) : Nat :=
  if ((q + b : Nat) : Int) ≤ T then q + b else q

/-- `2^(k-1), ..., 2, 1`. -/
def halves : Nat → List Nat
  | 0 => []
  | k + 1 => 2 ^ k :: halves k

/-- `tobj_tess_zq` on a value whose floor is `T`. -/
def zq (T : Int) : Nat := (halves 15).foldl (step T) 0

/-- Clamp to `[0, 32767]`. -/
def clampQ (T : Int) : Nat := if T < 0 then 0 else if T > 32767 then 32767 else T.toNat

/-- The bit search keeps `q <= M < q + 2^k` for `M` the clamped value. -/
theorem search_inv (T : Int) (M : Nat) (hM : ∀ v : Nat, 1 ≤ v → v ≤ 32767 → (((v : Int) ≤ T) ↔ v ≤ M)) :
    ∀ (k q : Nat), q ≤ M → M < q + 2 ^ k → q + 2 ^ k ≤ 32768 →
      (halves k).foldl (step T) q = M := by
  intro k
  induction k with
  | zero => intro q h1 h2 _; simp [halves]; omega
  | succ k ih =>
    intro q h1 h2 h3
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    simp only [halves, List.foldl_cons]
    rw [hp] at h2 h3
    by_cases hle : q + 2 ^ k ≤ M
    · have hs : step T q (2 ^ k) = q + 2 ^ k := by
        unfold step
        have := (hM (q + 2 ^ k) (by omega) (by omega)).2 hle
        simp only [this, ↓reduceIte]
      rw [hs]
      exact ih _ hle (by omega) (by omega)
    · have hs : step T q (2 ^ k) = q := by
        unfold step
        have : ¬ (((q + 2 ^ k : Nat) : Int) ≤ T) := fun h =>
          hle ((hM (q + 2 ^ k) (by omega) (by omega)).1 h)
        simp only [this, ↓reduceIte]
      rw [hs]
      exact ih _ h1 (by omega) (by omega)

theorem clampQ_le (T : Int) : clampQ T ≤ 32767 := by
  unfold clampQ
  split
  · omega
  · split
    · omega
    · have := Int.toNat_of_nonneg (show 0 ≤ T by omega); omega

theorem clampQ_spec (T : Int) (v : Nat) (hv1 : 1 ≤ v) (hv : v ≤ 32767) :
    ((v : Int) ≤ T) ↔ v ≤ clampQ T := by
  unfold clampQ
  split
  · omega
  · split
    · omega
    · have := Int.toNat_of_nonneg (show 0 ≤ T by omega); omega

theorem zq_eq (T : Int) : zq T = clampQ T :=
  search_inv T (clampQ T) (clampQ_spec T) 15 0 (Nat.zero_le _)
    (by have := clampQ_le T; simp; omega) (by decide)

theorem clampQ_mono {T T' : Int} (h : T ≤ T') : clampQ T ≤ clampQ T' := by
  have h1 := clampQ_le T
  by_cases h0 : clampQ T = 0
  · omega
  · -- clampQ T >= 1 means T >= clampQ T, hence T' >= clampQ T
    have hT : ((clampQ T : Nat) : Int) ≤ T := (clampQ_spec T _ (by omega) h1).2 (Nat.le_refl _)
    exact (clampQ_spec T' _ (by omega) h1).1 (Int.le_trans hT h)

theorem zq_mono {T T' : Int} (h : T ≤ T') : zq T ≤ zq T' := by
  rw [zq_eq, zq_eq]
  exact clampQ_mono h

/-! ### The Morton interleave -/

/-- Reference interleave: bit `i` of `x` goes to bit `2i`, of `y` to `2i+1`. -/
def zint (x y : Nat) : Nat :=
  if h : x = 0 ∧ y = 0 then 0
  else x % 2 + 2 * (y % 2) + 4 * zint (x / 2) (y / 2)
  termination_by x + y
  decreasing_by omega

theorem zint_eq (x y : Nat) :
    zint x y = x % 2 + 2 * (y % 2) + 4 * zint (x / 2) (y / 2) := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [zint]; simp
  · rw [zint]; simp [h]

theorem zint_lt_x : ∀ (n x x' y : Nat), x' ≤ n → x < x' → zint x y < zint x' y := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x x' y hn hlt
    rw [zint_eq x y, zint_eq x' y]
    by_cases hh : x / 2 < x' / 2
    · have := ih (x' / 2) (by omega) (x / 2) (x' / 2) (y / 2) (Nat.le_refl _) hh
      omega
    · have : x / 2 = x' / 2 := by omega
      rw [this]
      omega

theorem zint_lt_y : ∀ (n x y y' : Nat), y' ≤ n → y < y' → zint x y < zint x y' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y y' hn hlt
    rw [zint_eq x y, zint_eq x y']
    by_cases hh : y / 2 < y' / 2
    · have := ih (y' / 2) (by omega) (x / 2) (y / 2) (y' / 2) (Nat.le_refl _) hh
      omega
    · have : y / 2 = y' / 2 := by omega
      rw [this]
      omega

theorem key_mono {x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') :
    zint x y ≤ zint x' y' := by
  have h1 : zint x y ≤ zint x' y := by
    rcases Nat.lt_or_eq_of_le hx with h | h
    · exact Nat.le_of_lt (zint_lt_x x' x x' y (Nat.le_refl _) h)
    · subst h; exact Nat.le_refl _
  have h2 : zint x' y ≤ zint x' y' := by
    rcases Nat.lt_or_eq_of_le hy with h | h
    · exact Nat.le_of_lt (zint_lt_y y' x' y y' (Nat.le_refl _) h)
    · subst h; exact Nat.le_refl _
  omega

/-- A point in the closed box `[X0, X1] x [Y0, Y1]` (floors of the double
coordinates) has a key between the keys of the box's low and high corners. -/
theorem key_box {X0 X1 Y0 Y1 PX PY : Int} (hx0 : X0 ≤ PX) (hx1 : PX ≤ X1)
    (hy0 : Y0 ≤ PY) (hy1 : PY ≤ Y1) :
    zint (zq X0) (zq Y0) ≤ zint (zq PX) (zq PY) ∧
      zint (zq PX) (zq PY) ≤ zint (zq X1) (zq Y1) :=
  ⟨key_mono (zq_mono hx0) (zq_mono hy0), key_mono (zq_mono hx1) (zq_mono hy1)⟩

/-! ### Completeness of the walks -/

/-- In a list sorted by `key`, the prefix taken while `key <= hi` contains
every element whose key is `<= hi`. -/
theorem takeWhile_complete {α : Type} (key : α → Nat) (hi : Nat) :
    ∀ (l : List α), l.Pairwise (fun a b => key a ≤ key b) →
      ∀ a ∈ l, key a ≤ hi → a ∈ l.takeWhile (fun b => decide (key b ≤ hi)) := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons b l ih =>
    intro hs a ha hk
    rw [List.pairwise_cons] at hs
    simp only [List.takeWhile_cons]
    by_cases hb : key b ≤ hi
    · simp only [hb, decide_true]
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hs.2 a ha' hk)
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact absurd hk hb
      · have := hs.1 a ha'
        omega

/-- The backward walk: in a list sorted descending by `key` (the corners
before `cur`, nearest first), the prefix taken while `key >= lo` contains
every element whose key is `>= lo`. -/
theorem takeWhile_complete_desc {α : Type} (key : α → Nat) (lo : Nat) :
    ∀ (l : List α), l.Pairwise (fun a b => key b ≤ key a) →
      ∀ a ∈ l, lo ≤ key a → a ∈ l.takeWhile (fun b => decide (lo ≤ key b)) := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons b l ih =>
    intro hs a ha hk
    rw [List.pairwise_cons] at hs
    simp only [List.takeWhile_cons]
    by_cases hb : lo ≤ key b
    · simp only [hb, decide_true]
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hs.2 a ha' hk)
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact absurd hk hb
      · have := hs.1 a ha'
        omega

/-- The pruned search: with the live corners sorted by key as
`before.reverse ++ cur :: after`, every corner whose key lies in `[lo, hi]`
is `cur` or is reached by one of the two walks. -/
theorem search_complete {α : Type} (key : α → Nat) (lo hi : Nat)
    (before after : List α) (cur : α)
    (hs : (before.reverse ++ cur :: after).Pairwise (fun a b => key a ≤ key b))
    (a : α) (ha : a ∈ before.reverse ++ cur :: after)
    (hlo : lo ≤ key a) (hhi : key a ≤ hi) :
    a = cur ∨ a ∈ after.takeWhile (fun b => decide (key b ≤ hi)) ∨
      a ∈ before.takeWhile (fun b => decide (lo ≤ key b)) := by
  rw [List.pairwise_append] at hs
  obtain ⟨hb, hc, _⟩ := hs
  rw [List.pairwise_cons] at hc
  rcases List.mem_append.1 ha with h | h
  · right; right
    have hb' : before.Pairwise (fun a b => key b ≤ key a) := by
      rw [List.pairwise_reverse] at hb; exact hb
    exact takeWhile_complete_desc key lo before hb' a (List.mem_reverse.1 h) hlo
  · rcases List.mem_cons.1 h with rfl | h'
    · left; rfl
    · right; left
      exact takeWhile_complete key hi after hc.2 a h' hhi

end Obj.TessZOrder
