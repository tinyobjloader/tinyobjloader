import Obj.C0.EarCycle

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

theorem nxtCell_splice_other {N : Block} {no prev next r : Nat}
    (hbound : no + prev * 4 + 4 ≤ N.length)
    (hr : Cell N (no + r * 4) 4 (nxtCell N no r))
    (hne : r ≠ prev) :
    nxtCell (splice N (no + prev * 4) (encodeLE 4 next)) no r = nxtCell N no r := by
  have hlen : no + prev * 4 + (encodeLE 4 next).length ≤ N.length := by
    simpa [encodeLE_length] using hbound
  have hdisj : no + r * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + r * 4 := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; omega
    · right; omega
  have hcell : Cell (splice N (no + prev * 4) (encodeLE 4 next))
      (no + r * 4) 4 (nxtCell N no r) :=
    cell_splice_other N (no + prev * 4) (encodeLE 4 next) (no + r * 4) 4
      (nxtCell N no r) hlen hr hdisj
  exact nxtCell_eq_of_cell (splice N (no + prev * 4) (encodeLE 4 next)) no r (nxtCell N no r) hcell

/-- `k` is the first index at which the `nxt` walk from `start` reaches `prev`,
and all visited vertices stay below `n`. -/
def FirstHit (N : Block) (no n start prev k : Nat) : Prop :=
  iterN (nxtCell N no) k start = prev ∧
  (∀ j < k, iterN (nxtCell N no) j start ≠ prev) ∧
  (∀ j ≤ k, iterN (nxtCell N no) j start < n)

/-- The walk from `start` reaches `prev` within `n` steps, first at some `k`. -/
def ScanReaches (N : Block) (no n start prev : Nat) : Prop :=
  ∃ k, k ≤ n ∧ FirstHit N no n start prev k

theorem iterN_splice_eq {N : Block} {no n prev next start k : Nat}
    (hbound : no + prev * 4 + 4 ≤ N.length)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hwb : ∀ i < k, iterN (nxtCell N no) i start < n)
    (havoid : ∀ i < k, iterN (nxtCell N no) i start ≠ prev) :
    ∀ j ≤ k,
      iterN (nxtCell (splice N (no + prev * 4) (encodeLE 4 next)) no) j start =
      iterN (nxtCell N no) j start := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
      have hjk : j < k := by omega
      have hprevj : iterN (nxtCell N no) j start ≠ prev := havoid j hjk
      have hih := ih (by omega)
      rw [iterN_succ, iterN_succ, hih]
      exact nxtCell_splice_other hbound
        (cell_nxtCell N no _ (hnidx _ (hwb j hjk))) hprevj

theorem FirstHit_splice {N : Block} {no n start prev next k : Nat}
    (hbound : no + prev * 4 + 4 ≤ N.length)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (h : FirstHit N no n start prev k) :
    FirstHit (splice N (no + prev * 4) (encodeLE 4 next)) no n start prev k := by
  obtain ⟨hk, hfirst, hbnd⟩ := h
  have heq := iterN_splice_eq (next := next) (n := n) hbound hnidx
    (fun i hi => hbnd i (by omega)) hfirst
  refine ⟨?_, ?_, ?_⟩
  · rw [heq k (by omega)]; exact hk
  · intro j hj
    rw [heq j (by omega)]
    exact hfirst j hj
  · intro j hj
    rw [heq j hj]
    exact hbnd j hj

theorem ScanReaches_splice {N : Block} {no n start prev next : Nat}
    (hbound : no + prev * 4 + 4 ≤ N.length)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (h : ScanReaches N no n start prev) :
    ScanReaches (splice N (no + prev * 4) (encodeLE 4 next)) no n start prev := by
  obtain ⟨k, hk, hfirst⟩ := h
  exact ⟨k, hk, FirstHit_splice hbound hnidx hfirst⟩

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- Scan termination from the general first-hit invariant (no `(i+1)%n`
assumption). -/
theorem blockedScan_terminates_reach
    {s : State} {nb no r prev rb ro p2b p2o blocked : Nat}
    {N R P2 : Block} {a0 a1 b0 b1 c0 c1 wind eps : Nat}
    (inv : ScanInv s nb no rb ro p2b p2o r prev blocked N R P2 a0 a1 b0 b1 c0 c1 wind eps)
    (hf : FirstHit N no n r prev k)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hrange : ∀ q < n, ScanRange N R P2 no ro p2o q) :
    ∃ used sF, used ≤ 4 * k + 2 ∧
      LoopAt blockedScanProg blockedScanFunc used s 0 0
        (.ret (some (.int IntTy.u32
          (scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1) wind eps k r blocked)))) sF ∧
      sF.locals 16 = some (.int IntTy.u32
        (scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1) wind eps k r blocked)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  induction k generalizing r blocked s with
  | zero =>
      have hrp : r = prev := hf.1
      obtain ⟨s1, h0run, h16s1, hm1, hr1⟩ :=
        blockedScan_zero_step s r prev inv.h12 inv.h13 hrp
      have h16s1' : s1.locals 16 = some (.int IntTy.u32 blocked) := by
        rw [h16s1]; exact inv.h16
      obtain ⟨s2, hexit, h16s2, hm2, hr2⟩ := blockedScan_exit s1 blocked h16s1'
      refine ⟨2, s2, by omega, ?_, ?_, ?_, ?_⟩
      · exact LoopAt.jump h0run (LoopAt.ret hexit)
      · rw [show scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1)
            wind eps 0 r blocked = blocked from rfl]
        exact h16s2
      · rw [hm2, hm1]
      · rw [hr2, hr1]
  | succ k ih =>
      by_cases hclose : r = prev
      · obtain ⟨s1, h0run, h16s1, hm1, hr1⟩ :=
          blockedScan_zero_step s r prev inv.h12 inv.h13 hclose
        have h16s1' : s1.locals 16 = some (.int IntTy.u32 blocked) := by
          rw [h16s1]; exact inv.h16
        obtain ⟨s2, hexit, h16s2, hm2, hr2⟩ := blockedScan_exit s1 blocked h16s1'
        refine ⟨2, s2, by omega, ?_, ?_, ?_, ?_⟩
        · rw [show scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1)
              wind eps (k + 1) r blocked = blocked by
              rw [scanRingC.eq_2]; simp [hclose]]
          exact LoopAt.jump h0run (LoopAt.ret hexit)
        · rw [show scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1)
              wind eps (k + 1) r blocked = blocked by
              rw [scanRingC.eq_2]; simp [hclose]]
          exact h16s2
        · rw [hm2, hm1]
        · rw [hr2, hr1]
      · have hk' : iterN (nxtCell N no) k (nxtCell N no r) = prev := by
          rw [← iterN_succ_left]; exact hf.1
        have hfirst' : ∀ j < k, iterN (nxtCell N no) j (nxtCell N no r) ≠ prev := by
          intro j hj
          rw [← iterN_succ_left]
          exact hf.2.1 (j + 1) (by omega)
        have hbound' : ∀ j ≤ k, iterN (nxtCell N no) j (nxtCell N no r) < n := by
          intro j hj
          rw [← iterN_succ_left]
          exact hf.2.2 (j + 1) (by omega)
        have hf' : FirstHit N no n (nxtCell N no r) prev k := ⟨hk', hfirst', hbound'⟩
        have hr' : nxtCell N no r < n := by
          have := hf.2.2 1 (by omega)
          simpa [iterN_succ, iterN_zero] using this
        have hrn : r < n := by
          have := hf.2.2 0 (by omega)
          simpa [iterN_zero] using this
        rcases hbit01 r with hb0 | hb1
        · obtain ⟨s1, hiter, inv1, hm1, hr1⟩ := blockedScan_iter_false_inv inv hb0 hclose (hrange r hrn)
          obtain ⟨used, s2, hle, hrest, h16, hm2, hr2⟩ := ih inv1 hf' 
          have hstep := scanRingC_iter_skip N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1)
            wind eps k r blocked hclose hb0
          refine ⟨3 + used, s2, by omega, ?_, ?_, ?_, ?_⟩
          · rw [hstep]; exact LoopAt.trans hiter hrest
          · rw [hstep]; exact h16
          · rw [hm2, hm1]
          · rw [hr2, hr1]
        · obtain ⟨s1, hiter, inv1, hm1, hr1⟩ := blockedScan_iter_inv inv hb1 hclose (hrange r hrn)
          obtain ⟨used, s2, hle, hrest, h16, hm2, hr2⟩ := ih inv1 hf'
          have hstep := scanRingC_iter_eq N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1)
            wind eps k r blocked hclose hb1
          refine ⟨4 + used, s2, by omega, ?_, ?_, ?_, ?_⟩
          · rw [hstep]; exact LoopAt.trans hiter hrest
          · rw [hstep]; exact h16
          · rw [hm2, hm1]
          · rw [hr2, hr1]

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- The scan value is unchanged by a splice at `prev` as long as the walk avoids
`prev` for the first `m` steps. -/
theorem scanRingC_splice_eq_of_avoid
    {N R P : Block} {no ro po n prev next start blocked m : Nat}
    (pp pc pn : Nat × Nat) (wind eps : Nat)
    (hbound : no + prev * 4 + 4 ≤ N.length)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hwb : ∀ j ≤ m, iterN (nxtCell N no) j start < n)
    (havoid : ∀ j < m, iterN (nxtCell N no) j start ≠ prev) :
    scanRingC (splice N (no + prev * 4) (encodeLE 4 next)) R P no ro po prev
        pp pc pn wind eps m start blocked =
      scanRingC N R P no ro po prev pp pc pn wind eps m start blocked := by
  induction m generalizing start blocked with
  | zero => rfl
  | succ m ih =>
      by_cases h : start = prev
      · rw [scanRingC.eq_2, scanRingC.eq_2]
        simp [h]
      · have hnxt : nxtCell (splice N (no + prev * 4) (encodeLE 4 next)) no start =
            nxtCell N no start :=
          nxtCell_splice_other hbound
            (cell_nxtCell N no _ (hnidx _ (by simpa [iterN_zero] using hwb 0 (by omega)))) h
        rw [scanRingC.eq_2, scanRingC.eq_2]
        simp only [h, if_false, hnxt]
        apply ih
        · intro j hj
          rw [← iterN_succ_left]
          exact hwb (j + 1) (by omega)
        · intro j hj
          rw [← iterN_succ_left]
          exact havoid (j + 1) (by omega)

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- Fold transport: the first-hit invariant for the *actual* start
`nxtCell NF no b` after the clip splice. -/
theorem FirstHit_splice_start {N : Block} {no n b prev next k : Nat}
    (hb : b ≠ prev) (hbn : b < n) (hbound : no + prev * 4 + 4 ≤ N.length)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (h : FirstHit N no n (nxtCell N no b) prev k) :
    FirstHit (splice N (no + prev * 4) (encodeLE 4 next)) no n
      (nxtCell (splice N (no + prev * 4) (encodeLE 4 next)) no b) prev k := by
  have h' := FirstHit_splice (next := next) hbound hnidx h
  rwa [← nxtCell_splice_other hbound (cell_nxtCell N no b (hnidx b hbn)) hb] at h'


/-- General-ring variant of `blockedScan_call`: termination and the returned
value are driven by `FirstHit` instead of the too-rigid `CyclicRing`. -/
theorem blockedScan_call_reach
    {s : State} {nb no r prev rb ro p2b p2o : Nat}
    {N R P2 : Block} {a0 a1 b0 b1 c0 c1 wind eps k : Nat}
    (pre : ScanPre s nb no rb ro p2b p2o r prev N R P2 a0 a1 b0 b1 c0 c1 wind eps)
    (hf : FirstHit N no n r prev k)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hrange : ∀ q < n, ScanRange N R P2 no ro p2o q) :
    ∃ used sF, used ≤ 4 * k + 3 ∧
      BlockRunsCall blockedScanProg s blockedScanFunc 5
        (.ret (some (.int IntTy.u32
          (scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1) wind eps k r 0)))) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨s1, hinit, hm1, hr1, inv1⟩ := blockedScan_init_inv pre
  obtain ⟨used, sF, hle, hloop, _h16, hmF, hrF⟩ :=
    blockedScan_terminates_reach inv1 hf hbit01 hrange
  refine ⟨used, sF, by omega, ?_, ?_, ?_⟩
  · exact LoopAt.toBlockRunsCall (LoopAt.jump hinit hloop) (by simp)
  · rw [hmF, hm1]
  · rw [hrF, hr1]

end Obj.C0
