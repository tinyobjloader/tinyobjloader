import Obj.TessEar

namespace Obj.TessBalance

open Obj.TessEar

abbrev Tri (α : Type) := α × α × α

/-- Clip odd interior positions, preserving the two endpoints. -/
def pass : List α → List (Tri α) × List α
  | a :: b :: c :: rest =>
    let (ts, survivors) := pass (c :: rest)
    ((a, b, c) :: ts, a :: survivors)
  | rest => ([], rest)

theorem pass_count (r : List α) :
    (pass r).1.length + (pass r).2.length = r.length := by
  match r with
  | a :: b :: c :: rest =>
    have h := pass_count (c :: rest)
    simp only [pass, List.length_cons] at *
    omega
  | [] | [_] | [_, _] => rfl

theorem pass_clips (r : List α) (h : 2 < r.length) : 0 < (pass r).1.length := by
  match r with
  | _ :: _ :: _ :: _ => simp [pass]
  | [] | [_] | [_, _] => simp at h

def rounds : Nat → List α → List (Tri α) × List α
  | 0, r => ([], r)
  | fuel + 1, r =>
    if r.length ≤ 2 then ([], r)
    else
      let (ts, survivors) := pass r
      let (later, tail) := rounds fuel survivors
      (ts ++ later, tail)

theorem rounds_count (fuel : Nat) (r : List α) :
    (rounds fuel r).1.length + (rounds fuel r).2.length = r.length := by
  induction fuel generalizing r with
  | zero => simp [rounds]
  | succ fuel ih =>
    by_cases h : r.length ≤ 2
    · simp [rounds, h]
    · have hp := pass_count r
      have hr := ih (pass r).2
      simp [rounds, h]
      omega

theorem rounds_ends (fuel : Nat) (r : List α) (hf : r.length ≤ fuel + 2) :
    (rounds fuel r).2.length ≤ 2 := by
  induction fuel generalizing r with
  | zero => simpa [rounds] using hf
  | succ fuel ih =>
    by_cases h : r.length ≤ 2
    · simp [rounds, h]
    · have hp := pass_count r
      have hc := pass_clips r (by omega)
      simpa [rounds, h] using ih (pass r).2 (by omega)

theorem pass_chain (r : List Pt) :
    chain r = ((pass r).1.map triArea).sum + chain (pass r).2 := by
  match r with
  | a :: b :: c :: rest =>
    have h := pass_chain (c :: rest)
    have he : chain (a :: (pass (c :: rest)).2) =
        cross a c + chain (pass (c :: rest)).2 := by
      cases rest with
      | nil => rfl
      | cons d rest =>
        cases rest <;> rfl
    simp only [pass, List.map_cons, List.sum_cons, triArea, he]
    simp only [chain, orient_eq_cross] at *
    simp only [cross, Int.mul_comm] at *
    omega
  | [] | [_] | [_, _] => simp [pass]

theorem pass_keeps_endpoints (a b : α) (r : List α) :
    2 ≤ (pass (a :: b :: r)).2.length := by
  match r with
  | [] => simp [pass]
  | c :: r =>
    cases r with
    | nil => simp [pass]
    | cons d rest =>
      have h := pass_keeps_endpoints c d rest
      simp only [pass, List.length_cons]
      omega

theorem rounds_keeps_two (fuel : Nat) (r : List α) (h : 2 ≤ r.length) :
    2 ≤ (rounds fuel r).2.length := by
  induction fuel generalizing r with
  | zero => exact h
  | succ fuel ih =>
    by_cases hl : r.length ≤ 2
    · simpa [rounds, hl] using h
    · have hp : 2 ≤ (pass r).2.length := by
        match r with
        | a :: b :: rest => exact pass_keeps_endpoints a b rest
        | [] | [_] => simp at h
      simpa [rounds, hl] using ih (pass r).2 hp

theorem rounds_triangle_count (r : List α) (h : 2 ≤ r.length) :
    (rounds r.length r).1.length = r.length - 2 := by
  have he := rounds_ends r.length r (by omega)
  have hk := rounds_keeps_two r.length r h
  have hc := rounds_count r.length r
  omega

theorem rounds_chain (fuel : Nat) (r : List Pt) :
    chain r = ((rounds fuel r).1.map triArea).sum + chain (rounds fuel r).2 := by
  induction fuel generalizing r with
  | zero => simp [rounds]
  | succ fuel ih =>
    by_cases h : r.length ≤ 2
    · simp [rounds, h]
    · have hp := pass_chain r
      have hr := ih (pass r).2
      simp [rounds, h, List.sum_append]
      omega

theorem pass_head (r : List α) : (pass r).2.head? = r.head? := by
  match r with
  | _ :: _ :: _ :: _ | [] | [_] | [_, _] => rfl

theorem pass_last (r : List α) : (pass r).2.getLast? = r.getLast? := by
  match r with
  | a :: b :: c :: rest =>
    have h := pass_last (c :: rest)
    have hn : (pass (c :: rest)).2 ≠ [] := by
      have hh := pass_head (c :: rest)
      intro e
      simp [e] at hh
    cases hs : (pass (c :: rest)).2 with
    | nil => exact False.elim (hn hs)
    | cons d ds => simpa [pass, hs, List.getLast?_cons_cons] using h
  | [] | [_] | [_, _] => rfl

theorem rounds_endpoints (fuel : Nat) (r : List α) :
    (rounds fuel r).2.head? = r.head? ∧ (rounds fuel r).2.getLast? = r.getLast? := by
  induction fuel generalizing r with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    by_cases h : r.length ≤ 2
    · simp [rounds, h]
    · simpa [rounds, h, pass_head, pass_last] using ih (pass r).2

def closingEdge (r : List Pt) : Int :=
  match r.getLast?, r.head? with
  | some b, some a => cross b a
  | _, _ => 0

theorem rounds_area (fuel : Nat) (r : List Pt) :
    chain r + closingEdge r =
      ((rounds fuel r).1.map triArea).sum +
        (chain (rounds fuel r).2 + closingEdge (rounds fuel r).2) := by
  have h := rounds_endpoints fuel r
  have hc := rounds_chain fuel r
  simp only [closingEdge, h.1, h.2]
  omega

theorem pass_survivors (r : List α) : (pass r).2.Sublist r := by
  match r with
  | a :: b :: c :: rest => exact ((pass_survivors (c :: rest)).cons b).cons_cons a
  | [] | [_] | [_, _] => exact List.Sublist.refl _

theorem pass_order (r : List α) (t : Tri α) (h : t ∈ (pass r).1) :
    [t.1, t.2.1, t.2.2].Sublist r := by
  match r with
  | a :: b :: c :: rest =>
    simp only [pass, List.mem_cons] at h
    rcases h with e | h
    · subst t
      exact ((List.nil_sublist rest).cons_cons c |>.cons_cons b).cons_cons a
    · exact ((pass_order (c :: rest) t h).cons b).cons a
  | [] | [_] | [_, _] => simp [pass] at h

theorem rounds_order (fuel : Nat) (r : List α) (t : Tri α)
    (h : t ∈ (rounds fuel r).1) : [t.1, t.2.1, t.2.2].Sublist r := by
  induction fuel generalizing r with
  | zero => simp [rounds] at h
  | succ fuel ih =>
    by_cases hl : r.length ≤ 2
    · simp [rounds, hl] at h
    · simp only [rounds, ite_eq_right hl, List.mem_append] at h
      exact h.elim (pass_order r t) (fun h => (ih _ h).trans (pass_survivors r))

theorem balanced_area (r : List Pt) (h : 2 ≤ r.length) :
    chain r + closingEdge r = ((rounds r.length r).1.map triArea).sum := by
  have h₁ := rounds_ends r.length r (by omega)
  have h₂ := rounds_keeps_two r.length r h
  have ha := rounds_area r.length r
  generalize (rounds r.length r).2 = tail at h₁ h₂ ha
  match tail with
  | [a, b] =>
    simp [chain, closingEdge, cross, Int.mul_comm] at ha
    simp only [closingEdge, cross, Int.mul_comm]
    omega
  | [] | [_] | _ :: _ :: _ :: _ => simp at h₁ h₂

theorem balanced_indices (n : Nat) (t : Tri Nat)
    (h : t ∈ (rounds n (List.range n)).1) :
    [t.1, t.2.1, t.2.2].Nodup ∧ t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := by
  have hs := rounds_order n (List.range n) t h
  exact ⟨hs.nodup List.nodup_range,
    List.mem_range.mp (hs.subset (by simp)),
    List.mem_range.mp (hs.subset (by simp)),
    List.mem_range.mp (hs.subset (by simp))⟩

theorem balanced_winding (r : List Pt) (ws : Int)
    (strict : ∀ a b c, [a, b, c].Sublist r → 0 < ws * orient a b c)
    (t : Tri Pt) (h : t ∈ (rounds r.length r).1) : 0 < ws * triArea t :=
  strict _ _ _ (rounds_order _ _ _ h)

/-- Active corners at one C stride, followed by the fixed final corner. -/
def grid (a s last : Nat) : Nat → List Nat
  | 0 => [last]
  | k + 1 => a :: grid (a + s) s last k

/-- C's inner loop enumerates consecutive triples starting at even positions. -/
def strideTriangles (a s last : Nat) : Nat → List (Tri Nat)
  | k + 2 =>
    (a, a + s, if k = 0 then last else a + s + s) ::
      strideTriangles (a + s + s) s last k
  | _ => []

theorem pass_stride (a s last k : Nat) :
    pass (grid a s last k) =
      (strideTriangles a s last k, grid a (s + s) last ((k + 1) / 2)) := by
  match k with
  | 0 | 1 => rfl
  | k + 2 =>
    have h := pass_stride (a + s + s) s last k
    have hd : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
    cases k with
    | zero => rfl
    | succ k =>
      simp only [grid, pass, strideTriangles, Nat.succ_ne_zero, ite_false] at h ⊢
      rw [hd]
      simp only [grid]
      change
        ((a, a + s, a + s + s) :: (pass (grid (a + s + s) s last (k + 1))).1,
          a :: (pass (grid (a + s + s) s last (k + 1))).2) = _
      rw [pass_stride (a + s + s) s last (k + 1)]
      rw [show a + s + s = a + (s + s) by omega]

end Obj.TessBalance
