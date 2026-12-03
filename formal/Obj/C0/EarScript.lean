import Obj.C0.EarRotPrefix
import Obj.C0.ReflexFillLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # The ear loop as a script of clip / rotate steps

Spec of the decision state (`DS`) of `tobj_tess_run2d`'s ear loop, restricted to relax level 0:
the ring (`nxt`, `prv`), the reflex bits, `prev`, `cur` and the remaining vertex count.  A step is
either a *clip* (remove `cur`) or a *rotate* (advance past `cur`).  The decision values are pure
functions of the state, so a *script* of Booleans (true = clip) is checkable without running the
program. -/

structure DS where
  N : Block
  P : Block
  R : Block
  prev : Nat
  cur : Nat
  rem : Nat

section Spec
variable (no po ro p2o n wind eps : Nat) (P2 : Block)

def dsPt (i : Nat) : Nat × Nat := (pf64d P2 p2o (i * 16), pf64d P2 p2o (i * 16 + 8))

/-- `blocked` of the ear `(prev, cur, next)`. -/
def dsBlocked (σ : DS) : Nat :=
  scanRingC σ.N σ.R P2 no ro p2o σ.prev (dsPt p2o P2 σ.prev) (dsPt p2o P2 σ.cur)
    (dsPt p2o P2 (nxtCell σ.N no σ.cur)) wind eps (σ.rem - 3) (nxtCell σ.N no (nxtCell σ.N no σ.cur)) 0

def dsRaw (σ : DS) : Nat := earRaw P2 p2o σ.prev σ.cur (nxtCell σ.N no σ.cur)

/-- The clip decision `deg | (convex & !blocked)`. -/
def clipVal (σ : DS) : Nat :=
  Nat.lor (if fle (dabsM (dsRaw no p2o P2 σ)) eps then 1 else 0)
    (Nat.land (if fgt' (fmulBits wind (dsRaw no p2o P2 σ)) eps then 1 else 0)
      (1 - dsBlocked no ro p2o wind eps P2 σ))

/-- The ear is rotated past: non-degenerate and (not convex, or blocked). -/
def RotCondDS (σ : DS) : Prop :=
  fle (dabsM (dsRaw no p2o P2 σ)) eps = false ∧
  (fgt' (fmulBits wind (dsRaw no p2o P2 σ)) eps = false ∨ dsBlocked no ro p2o wind eps P2 σ = 1)

/-- The state after clipping `cur`. -/
def dsClip (σ : DS) : DS :=
  let b := nxtCell σ.N no σ.cur
  let c := nxtCell σ.N no b
  let vp := reflexBitOf wind eps (earRaw P2 p2o (nxtCell σ.P po σ.prev) σ.prev b)
  let vn := reflexBitOf wind eps (earRaw P2 p2o σ.prev b c)
  { N := splice σ.N (no + σ.prev * 4) (encodeLE 4 b)
    P := splice σ.P (po + b * 4) (encodeLE 4 σ.prev)
    R := reflexWrite (reflexWrite σ.R ro σ.prev vp) ro b vn
    prev := σ.prev, cur := b, rem := σ.rem - 1 }

/-- The state after rotating past `cur`. -/
def dsRot (σ : DS) : DS :=
  { σ with prev := nxtCell σ.P po (nxtCell σ.N no σ.cur), cur := nxtCell σ.N no σ.cur }

/-- Decisions of a script (`true` = clip, `false` = rotate), checked along the evolving state. -/
def ScriptOK : List Bool → DS → Prop
  | [], _ => True
  | true :: sc, σ => clipVal no ro p2o wind eps P2 σ = 1 ∧ ScriptOK sc (dsClip no po ro p2o wind eps P2 σ)
  | false :: sc, σ => RotCondDS no ro p2o wind eps P2 σ ∧ ScriptOK sc (dsRot no po σ)

end Spec

/-- The ring of the decision state is a simple cycle of length `rem` through `cur`, `prv` inverts
`nxt` on it, and `prev` is the last vertex. -/
structure RingInv (no po n : Nat) (σ : DS) : Prop where
  bnd : ∀ j ≤ σ.rem, iterN (nxtCell σ.N no) j σ.cur < n
  cyc : iterN (nxtCell σ.N no) σ.rem σ.cur = σ.cur
  inj : ∀ i j, i < σ.rem → j < σ.rem →
    iterN (nxtCell σ.N no) i σ.cur = iterN (nxtCell σ.N no) j σ.cur → i = j
  prevEq : σ.prev = iterN (nxtCell σ.N no) (σ.rem - 1) σ.cur
  pn : ∀ j < σ.rem, nxtCell σ.P po (nxtCell σ.N no (iterN (nxtCell σ.N no) j σ.cur)) =
    iterN (nxtCell σ.N no) j σ.cur

theorem iterN_add (f : Nat → Nat) (a b x : Nat) : iterN f (a + b) x = iterN f a (iterN f b x) := by
  induction a generalizing x with
  | zero => simp [iterN]
  | succ a ih =>
      rw [Nat.succ_add, iterN_succ, ih, iterN_succ]

theorem ringInv_rot (no po n : Nat) (σ : DS) (h : RingInv no po n σ) (h4 : 4 ≤ σ.rem) :
    RingInv no po n (dsRot no po σ) := by
  obtain ⟨hbnd, hcyc, hinj, hprev, hpn⟩ := h
  let f := nxtCell σ.N no
  let q : Nat → Nat := fun i => if i + 1 < σ.rem then i + 1 else 0
  have hq : ∀ j, j < σ.rem → iterN f j (f σ.cur) = iterN f (q j) σ.cur := by
    intro j hj
    by_cases h1 : j + 1 < σ.rem
    · simp only [q, if_pos h1]; rw [← iterN_succ_left]
    · have hj' : j + 1 = σ.rem := by omega
      simp only [q, if_neg h1]
      rw [← iterN_succ_left, hj', hcyc]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj : j ≤ σ.rem := hj
    show iterN f j (f σ.cur) < n
    by_cases h1 : j + 1 ≤ σ.rem
    · rw [← iterN_succ_left]; exact hbnd (j + 1) h1
    · have : j = σ.rem := by omega
      subst this
      rw [← iterN_succ_left, iterN_succ, hcyc]
      exact hbnd 1 (by omega)
  · show iterN f σ.rem (f σ.cur) = f σ.cur
    rw [← iterN_succ_left, iterN_succ, hcyc]
  · intro i j hi hj he
    have hi : i < σ.rem := hi
    have hj : j < σ.rem := hj
    have he : iterN f i (f σ.cur) = iterN f j (f σ.cur) := he
    have h1 := hq i hi
    have h2 := hq j hj
    have h3 : iterN f (q i) σ.cur = iterN f (q j) σ.cur := by rw [← h1, ← h2]; exact he
    have hqi : q i < σ.rem := by simp only [q]; split <;> omega
    have hqj : q j < σ.rem := by simp only [q]; split <;> omega
    have := hinj _ _ hqi hqj h3
    simp only [q] at this
    split at this <;> split at this <;> omega
  · show nxtCell σ.P po (f σ.cur) = iterN f (σ.rem - 1) (f σ.cur)
    have e : iterN f (σ.rem - 1) (f σ.cur) = σ.cur := by
      rw [← iterN_succ_left]
      have : σ.rem - 1 + 1 = σ.rem := by omega
      rw [this, hcyc]
    rw [e]
    have := hpn 0 (by omega)
    simpa [iterN] using this
  · intro j hj
    have hj : j < σ.rem := hj
    show nxtCell σ.P po (f (iterN f j (f σ.cur))) = iterN f j (f σ.cur)
    rw [hq j hj]
    exact hpn (q j) (by simp only [q]; split <;> omega)

theorem ringInv_clip (no po n : Nat) (σ : DS) (hn32 : n < 2 ^ 32)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ σ.N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ σ.P.length)
    (h : RingInv no po n σ) (h4 : 4 ≤ σ.rem) :
    RingInv no po n (dsClip no po ro p2o wind eps P2 σ) := by
  obtain ⟨hbnd, hcyc, hinj, hprev, hpn⟩ := h
  let f := nxtCell σ.N no
  let b := f σ.cur
  have hx : ∀ j, iterN f (j + 1) σ.cur = iterN f j b := fun j => iterN_succ_left f j σ.cur
  have hprevn : σ.prev < n := by rw [hprev]; exact hbnd _ (by omega)
  have hbn : b < n := hbnd 1 (by omega)
  have hb256 : b < 256 ^ 4 := by
    have e4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    rw [e4]; omega
  have hbdN : no + σ.prev * 4 + 4 ≤ σ.N.length := hnidx _ hprevn
  have hbdP : po + b * 4 + 4 ≤ σ.P.length := hpidx _ hbn
  let f' := nxtCell (splice σ.N (no + σ.prev * 4) (encodeLE 4 b)) no
  have hf'ne : ∀ y, y < n → y ≠ σ.prev → f' y = f y := fun y hy hne =>
    nxtCell_splice_other hbdN (cell_nxtCell σ.N no y (hnidx y hy)) hne
  have hf'prev : f' σ.prev = b :=
    nxtCell_eq_of_cell _ no σ.prev b (cell_splice_same σ.N (no + σ.prev * 4) 4 b hbdN hb256)
  let g' := nxtCell (splice σ.P (po + b * 4) (encodeLE 4 σ.prev)) po
  have hg'ne : ∀ y, y < n → y ≠ b → g' y = nxtCell σ.P po y := fun y hy hne =>
    nxtCell_splice_other hbdP (cell_nxtCell σ.P po y (hpidx y hy)) hne
  have hg'b : g' b = σ.prev := by
    have hp256 : σ.prev < 256 ^ 4 := by
      have e4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
      rw [e4]; omega
    exact nxtCell_eq_of_cell _ po b σ.prev (cell_splice_same σ.P (po + b * 4) 4 σ.prev hbdP hp256)
  have ha : ∀ j, j ≤ σ.rem - 2 → iterN f' j b = iterN f (j + 1) σ.cur := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        have e1 : iterN f' (j + 1) b = f' (iterN f' j b) := rfl
        rw [e1, ih (by omega)]
        have hne : iterN f (j + 1) σ.cur ≠ σ.prev := by
          intro heq
          rw [hprev] at heq
          have := hinj _ _ (by omega) (by omega) heq
          omega
        rw [hf'ne _ (hbnd _ (by omega)) hne]
        rfl
  have hb1 : iterN f' (σ.rem - 1) b = b := by
    have e : σ.rem - 1 = (σ.rem - 2) + 1 := by omega
    rw [e]
    show f' (iterN f' (σ.rem - 2) b) = b
    rw [ha _ (Nat.le_refl _)]
    have : σ.rem - 2 + 1 = σ.rem - 1 := by omega
    rw [this, ← hprev, hf'prev]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj : j ≤ σ.rem - 1 := hj
    show iterN f' j b < n
    by_cases h1 : j ≤ σ.rem - 2
    · rw [ha j h1]; exact hbnd _ (by omega)
    · have : j = σ.rem - 1 := by omega
      subst this; rw [hb1]; exact hbn
  · exact hb1
  · intro i j hi hj he
    have hi : i < σ.rem - 1 := hi
    have hj : j < σ.rem - 1 := hj
    have he : iterN f' i b = iterN f' j b := he
    rw [ha i (by omega), ha j (by omega)] at he
    have := hinj _ _ (by omega) (by omega) he
    omega
  · show σ.prev = iterN f' (σ.rem - 1 - 1) b
    have e : σ.rem - 1 - 1 = σ.rem - 2 := by omega
    rw [e, ha _ (Nat.le_refl _)]
    have : σ.rem - 2 + 1 = σ.rem - 1 := by omega
    rw [this]; exact hprev
  · intro j hj
    have hj : j < σ.rem - 1 := hj
    show g' (f' (iterN f' j b)) = iterN f' j b
    rw [ha j (by omega)]
    by_cases h1 : j + 1 = σ.rem - 1
    · have e : iterN f (j + 1) σ.cur = σ.prev := by rw [h1]; exact hprev.symm
      rw [e, hf'prev, hg'b]
    · have hne : iterN f (j + 1) σ.cur ≠ σ.prev := by
        intro heq
        rw [hprev] at heq
        have := hinj _ _ (by omega) (by omega) heq
        omega
      rw [hf'ne _ (hbnd _ (by omega)) hne]
      have hne2 : f (iterN f (j + 1) σ.cur) ≠ b := by
        intro heq
        have h2 : iterN f (j + 2) σ.cur = iterN f 1 σ.cur := heq
        have := hinj _ _ (by omega) (by omega) h2
        omega
      have hlt : f (iterN f (j + 1) σ.cur) < n := hbnd (j + 2) (by omega)
      rw [hg'ne _ hlt hne2]
      exact hpn (j + 1) (by omega)

/-- Scripts end exactly when three vertices remain; each clip removes one. -/
def ScriptWF : List Bool → Nat → Prop
  | [], rem => rem = 3
  | true :: sc, rem => 3 < rem ∧ ScriptWF sc (rem - 1)
  | false :: sc, rem => 3 < rem ∧ ScriptWF sc rem

/-- Guard bookkeeping of a script: the guard counter at every loop top is at most `remaining`
(so the loop never escalates `relax`); a clip resets it, a rotation bumps it. -/
def GuardWF : List Bool → Nat → Nat → Prop
  | [], rem, g => g ≤ rem
  | true :: sc, rem, g => g ≤ rem ∧ GuardWF sc (rem - 1) 0
  | false :: sc, rem, g => g ≤ rem ∧ GuardWF sc rem (g + 1)

theorem ringInv_walk (no po n : Nat) (σ : DS) (h : RingInv no po n σ) (h4 : 4 ≤ σ.rem) :
    (∀ j ≤ σ.rem - 2, iterN (nxtCell σ.N no) j σ.cur ≠ σ.prev) ∧
    (∀ j ≤ σ.rem - 2, iterN (nxtCell σ.N no) j σ.cur < n) ∧
    FirstHit σ.N no n (nxtCell σ.N no (nxtCell σ.N no σ.cur)) σ.prev (σ.rem - 3) := by
  obtain ⟨hbnd, hcyc, hinj, hprev, hpn⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj heq
    rw [hprev] at heq
    have := hinj _ _ (by omega) (by omega) heq
    omega
  · intro j hj; exact hbnd j (by omega)
  · have e : ∀ j, iterN (nxtCell σ.N no) j (nxtCell σ.N no (nxtCell σ.N no σ.cur)) =
        iterN (nxtCell σ.N no) (j + 2) σ.cur := by
      intro j
      rw [iterN_succ_left, iterN_succ_left]
    refine ⟨?_, ?_, ?_⟩
    · rw [e, hprev]; congr 1; omega
    · intro j hj heq
      rw [e, hprev] at heq
      have := hinj _ _ (by omega) (by omega) heq
      omega
    · intro j hj; rw [e]; exact hbnd _ (by omega)

/-- Final output/counter blocks of running a script. -/
def scOut (oo ko no po ro p2o wind eps : Nat) (P2 : Block) :
    List Bool → DS → Nat → Block → Block → Block × Block
  | [], σ, k, O, K =>
      (earOFinal O oo k σ.cur (nxtCell σ.N no σ.cur) (nxtCell σ.N no (nxtCell σ.N no σ.cur)),
       splice K ko (encodeLE 4 (emitKN k)))
  | true :: sc, σ, k, O, K =>
      scOut oo ko no po ro p2o wind eps P2 sc (dsClip no po ro p2o wind eps P2 σ) (emitKN k)
        (earOFoldStep O oo k σ.prev σ.cur (nxtCell σ.N no σ.cur))
        (splice K ko (encodeLE 4 (emitKN k)))
  | false :: sc, σ, k, O, K =>
      scOut oo ko no po ro p2o wind eps P2 sc (dsRot no po σ) k O K

theorem scriptWF_count : ∀ (sc : List Bool) (rem : Nat), ScriptWF sc rem → sc.count true + 3 = rem := by
  intro sc
  induction sc with
  | nil => intro rem h; simpa [ScriptWF] using h.symm
  | cons b sc ih =>
      intro rem h
      cases b with
      | true =>
          obtain ⟨h1, h2⟩ := h
          have := ih _ h2
          simp only [List.count_cons]; simp; omega
      | false =>
          obtain ⟨h1, h2⟩ := h
          have := ih _ h2
          simp only [List.count_cons]; simp; omega

theorem scOut_K (oo ko no po ro p2o wind eps : Nat) (P2 : Block) :
    ∀ (sc : List Bool) (σ : DS) (k : Nat) (O K : Block),
      (scOut oo ko no po ro p2o wind eps P2 sc σ k O K).2 = earKSplice K ko k (sc.count true + 1) := by
  intro sc
  induction sc with
  | nil => intro σ k O K; simp [scOut, earKSplice, kIter]
  | cons b sc ih =>
      intro σ k O K
      cases b with
      | true =>
          simp only [scOut]
          rw [ih, earKSplice_succ]
          simp [List.count_cons]
      | false =>
          simp only [scOut]
          rw [ih]
          simp [List.count_cons]

theorem scOut_K_eq_kFold {oo ko no po ro p2o wind eps : Nat} {P2 : Block}
    {sc : List Bool} {n : Nat} (σ : DS) (O K : Block) (hwf : ScriptWF sc n)
    (hkn : ∀ j ≤ n, emitKN j = j + 1) :
    (scOut oo ko no po ro p2o wind eps P2 sc σ 0 O K).2 = kFold K ko (n - 2) := by
  rw [scOut_K]
  have h := scriptWF_count sc n hwf
  have : sc.count true + 1 = n - 2 := by omega
  rw [this]
  exact earKSplice_eq_kFold K ko n (n - 2) (by omega) hkn

end Obj.C0
