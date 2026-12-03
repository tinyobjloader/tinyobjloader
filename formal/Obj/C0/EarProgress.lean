import Obj.C0.Run2dLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

/-!
# run2d ear-clipping: structural progress invariant

The general `tobj_tess_run2d` branch (no `FORCE_FAN`/`ASSUME_CONVEX`) keeps a
ring of active vertices in `nxt`/`prv` arrays plus a `reflex` bit per vertex.
Each iteration either clips the current corner or advances `guard`/`relax`;
when `guard > remaining` and `relax = 2` a backstop clip is forced.

This module formalises that control structure abstractly: the geometric
decisions are parameters, and the theorems prove the structural invariants the
C code relies on: a clip strictly decreases `remaining`; a non-clipping step
either advances `guard`, raises `relax`, or clips; and the loop terminates with
`remaining ≤ 3`. Floating-point decisions are not modelled.
-/

structure Ear where
  nxt : Array Nat
  prv : Array Nat
  rfx : Array Bool
  rem : Nat
  cur : Nat
  grd : Nat
  rlx : Nat
  sts : Nat

def Ear.clip (e : Ear) (prev next : Nat) : Ear :=
  { nxt := e.nxt.set! prev next
    prv := e.prv.set! next prev
    rfx := e.rfx
    rem := e.rem - 1
    cur := next
    grd := 0
    rlx := 0
    sts := e.sts }

theorem Ear.clip_progress (e : Ear) (prev next : Nat) (hrem : 0 < e.rem) :
    (e.clip prev next).rem < e.rem := by
  simp [Ear.clip]
  exact Nat.sub_lt hrem (by decide)

theorem Ear.clip_cur (e : Ear) (prev next : Nat) : (e.clip prev next).cur = next := rfl
theorem Ear.clip_grd (e : Ear) (prev next : Nat) : (e.clip prev next).grd = 0 := rfl
theorem Ear.clip_rlx (e : Ear) (prev next : Nat) : (e.clip prev next).rlx = 0 := rfl

def Ear.step (decide : Ear → Bool) (e : Ear) : Ear :=
  let prev := e.prv.getD e.cur e.cur
  let next := e.nxt.getD e.cur e.cur
  if e.rem ≤ 3 then e
  else if decide e then e.clip prev next
  else
    let g := e.grd + 1
    if g > e.rem then
      if e.rlx < 2 then { e with cur := next, grd := 0, rlx := e.rlx + 1 }
      else e.clip prev next
    else { e with cur := next, grd := g }

theorem Ear.step_done (decide : Ear → Bool) (e : Ear) (h : e.rem ≤ 3) :
    Ear.step decide e = e := by
  simp [Ear.step, h]

theorem Ear.step_clip (decide : Ear → Bool) (e : Ear)
    (hgt : 3 < e.rem) (hdec : decide e = true) :
    (Ear.step decide e).rem < e.rem := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  simp [Ear.step, hn, hdec, Ear.clip]
  exact Nat.sub_lt (by omega) (by decide)

theorem Ear.step_noClip (decide : Ear → Bool) (e : Ear)
    (hgt : 3 < e.rem) (hdec : decide e = false)
    (hg : e.grd + 1 ≤ e.rem) :
    (Ear.step decide e).grd = e.grd + 1 ∧ (Ear.step decide e).rem = e.rem := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  have hng : ¬ e.grd + 1 > e.rem := Nat.not_lt.mpr hg
  simp [Ear.step, hn, hdec, hng]

theorem Ear.step_escalate (decide : Ear → Bool) (e : Ear)
    (hgt : 3 < e.rem) (hdec : decide e = false)
    (hg : e.grd + 1 > e.rem) (hr : e.rlx < 2) :
    (Ear.step decide e).rlx = e.rlx + 1 ∧
    (Ear.step decide e).grd = 0 ∧ (Ear.step decide e).rem = e.rem := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  simp [Ear.step, hn, hdec, hg, hr]

theorem Ear.step_backstop (decide : Ear → Bool) (e : Ear)
    (hgt : 3 < e.rem) (hdec : decide e = false)
    (hg : e.grd + 1 > e.rem) (hrl : e.rlx ≤ 2) (hr : ¬ e.rlx < 2) :
    (Ear.step decide e).rem < e.rem := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  have hr2 : e.rlx = 2 := by omega
  simp [Ear.step, hn, hdec, hg, hr2, Ear.clip]
  exact Nat.sub_lt (by omega) (by decide)

/-! **Progress invariant.** A clip strictly decreases `remaining`; if no clip
happens, either `guard` advances or `relax` escalates, and at level 2 the
backstop forces a clip. Hence a loop that keeps clipping terminates. -/

def Ear.iterate (decide : Ear → Bool) : Nat → Ear → Ear
  | 0, e => e
  | k + 1, e => Ear.iterate decide k (Ear.step decide e)

theorem Ear.iterate_succ (decide : Ear → Bool) (k : Nat) (e : Ear) :
    Ear.iterate decide (k + 1) e = Ear.iterate decide k (Ear.step decide e) := rfl

theorem clip_loop_terminates (decide : Ear → Bool) (e : Ear)
    (hdec : ∀ e, decide e = true) :
    ∃ k, (Ear.iterate decide k e).rem ≤ 3 := by
  induction h : e.rem using Nat.strongRecOn generalizing e with
  | ind m ih =>
      by_cases hdone : e.rem ≤ 3
      · exact ⟨0, hdone⟩
      · have hgt : 3 < e.rem := Nat.lt_of_not_ge hdone
        have hlt : (Ear.step decide e).rem < e.rem := Ear.step_clip decide e hgt (hdec e)
        obtain ⟨k, hk⟩ := ih (Ear.step decide e).rem (by rw [← h]; exact hlt)
          (Ear.step decide e) rfl
        refine ⟨k + 1, ?_⟩
        simpa [Ear.iterate_succ] using hk

theorem guard_backstop_progress (decide : Ear → Bool) (e : Ear)
    (hgt : 3 < e.rem) (hdec : decide e = false)
    (hg : e.grd + 1 > e.rem) (hrl : e.rlx ≤ 2) (hr : ¬ e.rlx < 2) :
    (Ear.step decide e).rem < e.rem :=
  Ear.step_backstop decide e hgt hdec hg hrl hr

/-! Exact bound: under an always-clip decision, `remaining - 3` iterations
suffice to reach the final triangle. This is the fold invariant used by a loop
refinement. -/

theorem clip_loop_exact_bound (decide : Ear → Bool) (e : Ear)
    (hdec : ∀ e, decide e = true) (hgt : 3 ≤ e.rem) :
    ∃ k, k ≤ e.rem - 3 ∧ (Ear.iterate decide k e).rem ≤ 3 := by
  induction h : e.rem using Nat.strongRecOn generalizing e with
  | ind m ih =>
      by_cases hdone : e.rem ≤ 3
      · exact ⟨0, by omega, hdone⟩
      · have hgt' : 3 < e.rem := Nat.lt_of_not_ge hdone
        have hlt : (Ear.step decide e).rem < e.rem := Ear.step_clip decide e hgt' (hdec e)
        have hsteprem : (Ear.step decide e).rem = e.rem - 1 := by
          simp [Ear.step, Nat.not_le.mpr hgt', hdec e, Ear.clip]
        obtain ⟨k, hk, hkrem⟩ := ih (Ear.step decide e).rem (by rw [← h]; exact hlt)
          (Ear.step decide e) (by omega) rfl
        refine ⟨k + 1, ?_, ?_⟩
        · omega
        · simpa [Ear.iterate_succ] using hkrem

theorem clip_iterate_rem (decide : Ear → Bool) (e : Ear) (k : Nat)
    (hdec : ∀ e, decide e = true) (hk : k ≤ e.rem - 3) :
    (Ear.iterate decide k e).rem = e.rem - k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
      have hgt : 3 < e.rem := by omega
      have hsteprem : (Ear.step decide e).rem = e.rem - 1 := by
        simp [Ear.step, Nat.not_le.mpr hgt, hdec e, Ear.clip]
      have hk' : k ≤ (Ear.step decide e).rem - 3 := by omega
      rw [Ear.iterate_succ]
      rw [ih (Ear.step decide e) hk']
      omega

/-! Clip count: an always-clip decision emits one triangle per iteration,
so after `k` iterations the count is exactly `k`. With `k = n - 3` and the
final survivor triangle this gives `n - 2` emitted triangles. -/

def Ear.clipCount (decide : Ear → Bool) (e : Ear) : Nat → Nat
  | 0 => 0
  | k + 1 => Ear.clipCount decide (Ear.step decide e) k + (if decide e = true then 1 else 0)

theorem Ear.clipCount_eq (decide : Ear → Bool) (e : Ear) (k : Nat)
    (hdec : ∀ e, decide e = true) : Ear.clipCount decide e k = k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
      simp [Ear.clipCount, hdec e, ih]

theorem ear_triangle_count (n : Nat) (hn : 3 ≤ n) :
    (n - 3) + 1 = n - 2 := by omega



/-! The executed ear-body step always clips (emits a triangle, relinks nxt/prv
and decrements remaining). This is exactly `Ear.step` under an always-clip
decision, so the abstract progress lemmas apply to the executed loop. -/

theorem ear_step_always_clip (e : Ear) (hgt : 3 < e.rem) :
    (Ear.step (fun _ => true) e).rem = e.rem - 1 := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  simp [Ear.step, hn, Ear.clip]

theorem ear_step_always_clip_cur (e : Ear) (hgt : 3 < e.rem) :
    (Ear.step (fun _ => true) e).cur = e.nxt.getD e.cur e.cur := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  simp [Ear.step, hn, Ear.clip]

theorem ear_step_always_clip_grd (e : Ear) (hgt : 3 < e.rem) :
    (Ear.step (fun _ => true) e).grd = 0 := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  simp [Ear.step, hn, Ear.clip]



/-! The executed ear loop always clips, so the number of emitted triangles
before the final survivor is exactly `n - 3`, and the abstract `Ear.clipCount`
under an always-true decision records that count. -/

theorem ear_clipCount_n_minus_three (n : Nat) (hn3 : 3 ≤ n) :
    Ear.clipCount (fun _ => true)
      ⟨#[], #[], #[], n, 0, 0, 0, 0⟩ (n - 3) = n - 3 := by
  exact Ear.clipCount_eq (fun _ => true)
    ⟨#[], #[], #[], n, 0, 0, 0, 0⟩ (n - 3) (by intro _; rfl)

theorem ear_iterate_rem_n_minus_three (n : Nat) (hn3 : 3 ≤ n) :
    (Ear.iterate (fun _ => true) (n - 3) ⟨#[], #[], #[], n, 0, 0, 0, 0⟩).rem = 3 := by
  have h := clip_iterate_rem (fun _ => true)
    (⟨#[], #[], #[], n, 0, 0, 0, 0⟩ : Ear) (n - 3) (by intro _; rfl)
    (by omega : n - 3 ≤ n - 3)
  have h2 : n - (n - 3) = 3 := by omega
  rw [h, h2]

/-! General-decision progress: with a bounded guard/relax state, within a finite
budget a clip happens, so `remaining` eventually decreases. -/

def noClipBudget (e : Ear) : Nat :=
  (2 - e.rlx) * (e.rem + 2) + (e.rem + 1 - e.grd)

theorem noClipBudget_step (decide : Ear → Bool) (e : Ear)
    (hgt : 3 < e.rem) (hdec : decide e = false)
    (hrl : e.rlx ≤ 2) (hgrd : e.grd ≤ e.rem + 1)
    (hflow : e.grd + 1 ≤ e.rem ∨ e.rlx < 2) :
    noClipBudget (Ear.step decide e) < noClipBudget e := by
  have hn : ¬ e.rem ≤ 3 := Nat.not_le.mpr hgt
  by_cases hg : e.grd + 1 ≤ e.rem
  · have hng : ¬ e.grd + 1 > e.rem := Nat.not_lt.mpr hg
    simp [Ear.step, hn, hdec, hng, noClipBudget]
    omega
  · by_cases hr : e.rlx < 2
    · have hglt : e.rem < e.grd + 1 := Nat.lt_of_not_ge hg
      have h2l : 2 - e.rlx = (1 - e.rlx) + 1 := by omega
      simp [Ear.step, hn, hdec, hglt, hr, noClipBudget, h2l, Nat.add_mul]
      omega
    · exact False.elim (Or.elim hflow (fun h => hg h) (fun h => hr h))

theorem noClip_then_clip_bounded : ∀ e : Ear,
    3 < e.rem → e.rlx ≤ 2 → e.grd ≤ e.rem + 1 →
    ∃ k, k ≤ noClipBudget e + 1 ∧
      (Ear.iterate (fun _ => false) k e).rem < e.rem := by
  intro e
  induction hb : noClipBudget e using Nat.strongRecOn generalizing e with
  | ind b ih =>
      intro hgt hrl hgrd
      by_cases hg : e.grd + 1 ≤ e.rem
      · have hng : ¬ e.grd + 1 > e.rem := Nat.not_lt.mpr hg
        have hbdec := noClipBudget_step (fun _ => false) e hgt rfl hrl hgrd (Or.inl hg)
        obtain ⟨k, hk, hkrem⟩ := ih (noClipBudget (Ear.step (fun _ => false) e))
          (by rw [← hb]; exact hbdec) (Ear.step (fun _ => false) e) rfl
          (by simpa [Ear.step, Nat.not_le.mpr hgt, hng] using hgt)
          (by simp [Ear.step, Nat.not_le.mpr hgt, hng]; exact hrl)
          (by simp [Ear.step, Nat.not_le.mpr hgt, hng]; omega)
        have hsteprem : (Ear.step (fun _ => false) e).rem = e.rem := by
          simp [Ear.step, Nat.not_le.mpr hgt, hng]
        refine ⟨k + 1, ?_, ?_⟩
        · omega
        · simpa [Ear.iterate_succ, hsteprem] using hkrem
      · by_cases hr : e.rlx < 2
        · have hbdec := noClipBudget_step (fun _ => false) e hgt rfl hrl hgrd (Or.inr hr)
          have hglt : e.rem < e.grd + 1 := Nat.lt_of_not_ge hg
          obtain ⟨k, hk, hkrem⟩ := ih (noClipBudget (Ear.step (fun _ => false) e))
            (by rw [← hb]; exact hbdec) (Ear.step (fun _ => false) e) rfl
            (by simpa [Ear.step, Nat.not_le.mpr hgt, hglt, hr] using hgt)
            (by simp [Ear.step, Nat.not_le.mpr hgt, hglt, hr]; omega)
            (by simp [Ear.step, Nat.not_le.mpr hgt, hglt, hr])
          have hsteprem : (Ear.step (fun _ => false) e).rem = e.rem := by
            simp [Ear.step, Nat.not_le.mpr hgt, hglt, hr]
          refine ⟨k + 1, ?_, ?_⟩
          · omega
          · simpa [Ear.iterate_succ, hsteprem] using hkrem
        · have hglt : e.grd + 1 > e.rem := Nat.lt_of_not_ge hg
          have hlt : (Ear.step (fun _ => false) e).rem < e.rem :=
            Ear.step_backstop (fun _ => false) e hgt rfl hglt hrl hr
          refine ⟨1, ?_, ?_⟩
          · simp [noClipBudget]
          · simpa [Ear.iterate_succ, Ear.iterate] using hlt

theorem any_decide_clip_bounded (decide : Ear → Bool) : ∀ e : Ear,
    3 < e.rem → e.rlx ≤ 2 → e.grd ≤ e.rem + 1 →
    ∃ k, k ≤ noClipBudget e + 1 ∧ (Ear.iterate decide k e).rem < e.rem := by
  intro e
  induction hb : noClipBudget e using Nat.strongRecOn generalizing e with
  | ind b ih =>
      intro hgt hrl hgrd
      by_cases hclip : decide e = true
      · refine ⟨1, ?_, ?_⟩
        · simp [noClipBudget]
        · simpa [Ear.iterate_succ, Ear.iterate] using Ear.step_clip decide e hgt hclip
      · have hfalse : decide e = false := by cases hde : decide e <;> simp_all
        by_cases hg : e.grd + 1 ≤ e.rem
        · have hng : ¬ e.grd + 1 > e.rem := Nat.not_lt.mpr hg
          have hbdec := noClipBudget_step decide e hgt hfalse hrl hgrd (Or.inl hg)
          have hsteprem : (Ear.step decide e).rem = e.rem := by
            simp [Ear.step, Nat.not_le.mpr hgt, hfalse, hng]
          obtain ⟨k, hk, hkrem⟩ := ih (noClipBudget (Ear.step decide e))
            (by rw [← hb]; exact hbdec) (Ear.step decide e) rfl
            (by simpa [hsteprem] using hgt)
            (by simp [Ear.step, Nat.not_le.mpr hgt, hfalse, hng]; exact hrl)
            (by simp [Ear.step, Nat.not_le.mpr hgt, hfalse, hng]; omega)
          refine ⟨k + 1, ?_, ?_⟩
          · omega
          · simpa [Ear.iterate_succ, hsteprem] using hkrem
        · by_cases hr : e.rlx < 2
          · have hbdec := noClipBudget_step decide e hgt hfalse hrl hgrd (Or.inr hr)
            have hglt : e.rem < e.grd + 1 := Nat.lt_of_not_ge hg
            have hsteprem : (Ear.step decide e).rem = e.rem := by
              simp [Ear.step, Nat.not_le.mpr hgt, hfalse, hglt, hr]
            obtain ⟨k, hk, hkrem⟩ := ih (noClipBudget (Ear.step decide e))
              (by rw [← hb]; exact hbdec) (Ear.step decide e) rfl
              (by simpa [hsteprem] using hgt)
              (by simp [Ear.step, Nat.not_le.mpr hgt, hfalse, hglt, hr]; omega)
              (by simp [Ear.step, Nat.not_le.mpr hgt, hfalse, hglt, hr])
            refine ⟨k + 1, ?_, ?_⟩
            · omega
            · simpa [Ear.iterate_succ, hsteprem] using hkrem
          · have hglt : e.grd + 1 > e.rem := Nat.lt_of_not_ge hg
            have hlt : (Ear.step decide e).rem < e.rem :=
              Ear.step_backstop decide e hgt hfalse hglt hrl hr
            refine ⟨1, ?_, ?_⟩
            · simp [noClipBudget]
            · simpa [Ear.iterate_succ, Ear.iterate] using hlt

theorem step_rlx_le_two (decide : Ear → Bool) (e : Ear) (h : e.rlx ≤ 2) :
    (Ear.step decide e).rlx ≤ 2 := by
  by_cases hd : e.rem ≤ 3
  · simp [Ear.step, hd]
    exact h
  · by_cases hdec : decide e = true
    · simp [Ear.step, hd, hdec, Ear.clip]
    · by_cases hg : e.grd + 1 ≤ e.rem
      · have hng : ¬ e.grd + 1 > e.rem := Nat.not_lt.mpr hg
        simpa [Ear.step, hd, hdec, hng] using h
      · have hglt : e.rem < e.grd + 1 := Nat.lt_of_not_ge hg
        by_cases hr : e.rlx < 2
        · simp [Ear.step, hd, hdec, hglt, hr]
          omega
        · simp [Ear.step, hd, hdec, hglt, hr, Ear.clip]

theorem step_grd_le_rem (decide : Ear → Bool) (e : Ear) (h : e.grd ≤ e.rem + 1) :
    (Ear.step decide e).grd ≤ (Ear.step decide e).rem + 1 := by
  by_cases hd : e.rem ≤ 3
  · simpa [Ear.step, hd] using h
  · by_cases hdec : decide e = true
    · simp [Ear.step, hd, hdec, Ear.clip]
    · by_cases hg : e.grd + 1 ≤ e.rem
      · have hng : ¬ e.grd + 1 > e.rem := Nat.not_lt.mpr hg
        simp [Ear.step, hd, hdec, hng]
        omega
      · have hglt : e.rem < e.grd + 1 := Nat.lt_of_not_ge hg
        by_cases hr : e.rlx < 2
        · simp [Ear.step, hd, hdec, hglt, hr]
        · simp [Ear.step, hd, hdec, hglt, hr, Ear.clip]

theorem iterate_rlx_le_two (decide : Ear → Bool) (e : Ear) (k : Nat) (h : e.rlx ≤ 2) :
    (Ear.iterate decide k e).rlx ≤ 2 := by
  induction k generalizing e with
  | zero => exact h
  | succ k ih =>
      rw [Ear.iterate_succ]
      exact ih (Ear.step decide e) (step_rlx_le_two decide e h)

theorem iterate_grd_le_rem (decide : Ear → Bool) (e : Ear) (k : Nat) (h : e.grd ≤ e.rem + 1) :
    (Ear.iterate decide k e).grd ≤ (Ear.iterate decide k e).rem + 1 := by
  induction k generalizing e with
  | zero => exact h
  | succ k ih =>
      rw [Ear.iterate_succ]
      exact ih (Ear.step decide e) (step_grd_le_rem decide e h)

theorem iterate_add (decide : Ear → Bool) (e : Ear) (i j : Nat) :
    Ear.iterate decide (i + j) e = Ear.iterate decide j (Ear.iterate decide i e) := by
  induction i generalizing e with
  | zero => simp [Ear.iterate]
  | succ i ih =>
      rw [Nat.succ_add, Ear.iterate_succ, ih]
      simp [Ear.iterate_succ]

theorem clip_loop_terminates_any (decide : Ear → Bool) (e : Ear)
    (hrl : e.rlx ≤ 2) (hgrd : e.grd ≤ e.rem + 1) :
    ∃ k, (Ear.iterate decide k e).rem ≤ 3 := by
  induction hrem : e.rem using Nat.strongRecOn generalizing e with
  | ind m ih =>
      by_cases hdone : e.rem ≤ 3
      · exact ⟨0, hdone⟩
      · have hgt : 3 < e.rem := Nat.lt_of_not_ge hdone
        by_cases hclip : decide e = true
        · have hlt : (Ear.step decide e).rem < e.rem := Ear.step_clip decide e hgt hclip
          have hrl' : (Ear.step decide e).rlx ≤ 2 := step_rlx_le_two decide e hrl
          have hgrd' : (Ear.step decide e).grd ≤ (Ear.step decide e).rem + 1 :=
            step_grd_le_rem decide e hgrd
          obtain ⟨k, hk⟩ := ih (Ear.step decide e).rem (by rw [← hrem]; exact hlt)
            (Ear.step decide e) hrl' hgrd' rfl
          exact ⟨k + 1, by simpa [Ear.iterate_succ] using hk⟩
        · obtain ⟨j, hj, hjrem⟩ := any_decide_clip_bounded decide e hgt hrl hgrd
          let e' := Ear.iterate decide j e
          have hlt : e'.rem < e.rem := hjrem
          have hrl' : e'.rlx ≤ 2 := iterate_rlx_le_two decide e j hrl
          have hgrd' : e'.grd ≤ e'.rem + 1 := iterate_grd_le_rem decide e j hgrd
          obtain ⟨k, hk⟩ := ih e'.rem (by rw [← hrem]; exact hlt) e' hrl' hgrd' rfl
          refine ⟨j + k, ?_⟩
          rw [iterate_add]
          exact hk



/-! Corrected clip count: counts both decision-driven clips and the relax-2
backstop clip that C emits when the geometric decision said "no clip". -/

def Ear.emitted (decide : Ear → Bool) (e : Ear) : Nat :=
  if e.rem ≤ 3 then 0
  else if decide e then 1
  else if e.grd + 1 ≤ e.rem then 0
  else if e.rlx < 2 then 0 else 1

def Ear.realClipCount (decide : Ear → Bool) (e : Ear) : Nat → Nat
  | 0 => 0
  | k + 1 => Ear.realClipCount decide (Ear.step decide e) k + Ear.emitted decide e

theorem realClipCount_at_termination (decide : Ear → Bool) (e : Ear) (k : Nat)
    (hterm : (Ear.iterate decide k e).rem ≤ 3) (hrem : 3 ≤ e.rem) :
    Ear.realClipCount decide e k = e.rem - 3 := by
  induction k generalizing e with
  | zero =>
      simp [Ear.realClipCount, Ear.iterate] at hterm ⊢
      omega
  | succ k ih =>
      rw [Ear.iterate_succ] at hterm
      rw [Ear.realClipCount, Ear.emitted]
      by_cases hle : e.rem ≤ 3
      · have heq : e.rem = 3 := by omega
        have hstep : Ear.step decide e = e := by simp [Ear.step, hle]
        have hih := ih e (by simpa [hstep] using hterm) hrem
        simp [hle, hstep, hih, heq]
      · have hgt : 3 < e.rem := Nat.lt_of_not_ge hle
        by_cases hdec : decide e = true
        · have hsteprem : (Ear.step decide e).rem = e.rem - 1 := by
            simp [Ear.step, Nat.not_le.mpr hgt, hdec, Ear.clip]
          have h3step : 3 ≤ (Ear.step decide e).rem := by omega
          have hih := ih (Ear.step decide e) hterm h3step
          simp [hle, hdec, hih, hsteprem]
          omega
        · by_cases hg : e.grd + 1 ≤ e.rem
          · have hng : ¬ e.grd + 1 > e.rem := Nat.not_lt.mpr hg
            have hsteprem : (Ear.step decide e).rem = e.rem := by
              simp [Ear.step, Nat.not_le.mpr hgt, hdec, hng]
            have h3step : 3 ≤ (Ear.step decide e).rem := by omega
            have hih := ih (Ear.step decide e) hterm h3step
            simp [hle, hdec, hg, hih, hsteprem, Ear.emitted]
          · have hglt : e.rem < e.grd + 1 := Nat.lt_of_not_ge hg
            by_cases hr : e.rlx < 2
            · have hsteprem : (Ear.step decide e).rem = e.rem := by
                simp [Ear.step, Nat.not_le.mpr hgt, hdec, hglt, hr]
              have h3step : 3 ≤ (Ear.step decide e).rem := by omega
              have hih := ih (Ear.step decide e) hterm h3step
              simp [hle, hdec, hg, hih, hsteprem, Ear.emitted, hr]
            · have hsteprem : (Ear.step decide e).rem = e.rem - 1 := by
                have hb : e.grd + 1 > e.rem := Nat.lt_of_not_ge hg
                simp [Ear.step, Nat.not_le.mpr hgt, hdec, hb, hr, Ear.clip]
              have h3step : 3 ≤ (Ear.step decide e).rem := by omega
              have hih := ih (Ear.step decide e) hterm h3step
              simp [hle, hdec, hglt, hr, hg, Ear.emitted]
              rw [hih, hsteprem]
              have hcalc : (e.rem - 1 - 3) + 1 = e.rem - 3 := by omega
              exact hcalc



theorem ear_full_loop_triangles (decide : Ear → Bool) (n : Nat) (hn : 3 ≤ n) :
    ∃ k, (Ear.iterate decide k ⟨#[], #[], #[], n, 0, 0, 0, 0⟩).rem ≤ 3 ∧
      Ear.realClipCount decide ⟨#[], #[], #[], n, 0, 0, 0, 0⟩ k + 1 = n - 2 := by
  let e0 : Ear := ⟨#[], #[], #[], n, 0, 0, 0, 0⟩
  obtain ⟨k, hk⟩ := clip_loop_terminates_any decide e0 (by simp [e0]) (by simp [e0])
  refine ⟨k, ?_, ?_⟩
  · simpa [e0] using hk
  · have hc := realClipCount_at_termination decide e0 k hk (by simpa [e0] using hn)
    have hc' := congrArg (fun x => x + 1) hc
    simp [e0] at hc'
    omega

end Obj.C0
