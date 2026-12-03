import Obj.C0.EarRotScan

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # Several rotations at the start of the ear loop

A rotation (`ear_mem_iter_rot_reach`) does not change the ring, the reflex bits or the output:
it only moves `(prev, cur, next)` along the ring (`prev := prv[next]`, `cur := next`) and bumps the
guard.  So `r` consecutive rotations are described state-independently by the walk along the
original ring. -/

/-- `(prev, cur)` after `r` rotations. -/
def rotEnd (N P : Block) (no po : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, prev, cur => (prev, cur)
  | r + 1, _, cur => rotEnd N P no po r (nxtCell P po (nxtCell N no cur)) (nxtCell N no cur)

/-- Conditions of `r` successive rotated ears (`ks` is the scan length of each). -/
def RotSeq (N P R P2 : Block) (no po ro p2o n wind eps ks : Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | r + 1, prev, cur =>
      prev < n ∧ cur < n ∧ nxtCell N no cur < n ∧ nxtCell P po (nxtCell N no cur) < n ∧
      FirstHit N no n (nxtCell N no (nxtCell N no cur)) prev ks ∧
      fle (dabsM (earRaw P2 p2o prev cur (nxtCell N no cur))) eps = false ∧
      (fgt' (fmulBits wind (earRaw P2 p2o prev cur (nxtCell N no cur))) eps = false ∨
        scanRingC N R P2 no ro p2o prev
          (pf64d P2 p2o (prev * 16), pf64d P2 p2o (prev * 16 + 8))
          (pf64d P2 p2o (cur * 16), pf64d P2 p2o (cur * 16 + 8))
          (pf64d P2 p2o (nxtCell N no cur * 16), pf64d P2 p2o (nxtCell N no cur * 16 + 8))
          wind eps ks (nxtCell N no (nxtCell N no cur)) 0 = 1) ∧
      RotSeq N P R P2 no po ro p2o n wind eps ks r
        (nxtCell P po (nxtCell N no cur)) (nxtCell N no cur)

theorem ear_mem_rot_prefix (n : Nat)
    (ob oo kb ko nb no pb po p2b p2o rb ro : Nat) (O K N P P2 R : Block)
    (k rem wind eps ks : Nat)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRlen : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hgt : 3 < rem)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1) :
    ∀ (r : Nat) (s : State) (prev cur g b68 : Nat),
      s.locals 0 = some (.ptr ob oo) → s.locals 1 = some (.ptr kb ko) →
      s.locals 2 = some (.ptr nb no) → s.locals 3 = some (.ptr pb po) →
      s.locals 12 = some (.int IntTy.u32 rem) →
      s.locals 13 = some (.int IntTy.u32 0) → s.locals 14 = some (.int IntTy.u32 0) →
      s.locals 15 = some (.int IntTy.u32 cur) →
      s.locals 20 = some (.int IntTy.u32 prev) → s.locals 21 = some (.int IntTy.u32 cur) →
      s.locals 22 = some (.int IntTy.u32 (nxtCell N no cur)) →
      s.locals 60 = some (.int IntTy.u32 0) → s.locals 61 = some (.int IntTy.u32 0) →
      s.locals 62 = some (.int IntTy.u32 g) → s.locals 63 = some (.int IntTy.u32 0) →
      s.locals 66 = some (.f64 wind) → s.locals 67 = some (.f64 eps) →
      s.locals 68 = some (.int IntTy.i32 b68) →
      s.locals 81 = some (.ptr p2b p2o) → s.locals 89 = some (.ptr rb ro) →
      s.mem ob = some O → s.mem kb = some K → s.mem nb = some N → s.mem pb = some P →
      s.mem p2b = some P2 → s.mem rb = some R →
      Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k) →
      g + r < 2 ^ 32 → g + r ≤ rem → s.ro = false →
      RotSeq N P R P2 no po ro p2o n wind eps ks r prev cur →
      ∃ sR b68',
        (∀ sFin o, BlockRunsCall blockedScanProg sR earMemLoopFunc 0 o sFin →
          BlockRunsCall blockedScanProg s earMemLoopFunc 0 o sFin) ∧
        sR.locals 20 = some (.int IntTy.u32 (rotEnd N P no po r prev cur).1) ∧
        sR.locals 21 = some (.int IntTy.u32 (rotEnd N P no po r prev cur).2) ∧
        sR.locals 15 = some (.int IntTy.u32 (rotEnd N P no po r prev cur).2) ∧
        sR.locals 22 = some (.int IntTy.u32 (nxtCell N no (rotEnd N P no po r prev cur).2)) ∧
        sR.locals 62 = some (.int IntTy.u32 (g + r)) ∧
        sR.locals 12 = some (.int IntTy.u32 rem) ∧
        sR.locals 0 = some (.ptr ob oo) ∧ sR.locals 1 = some (.ptr kb ko) ∧
        sR.locals 2 = some (.ptr nb no) ∧ sR.locals 3 = some (.ptr pb po) ∧
        sR.locals 13 = some (.int IntTy.u32 0) ∧ sR.locals 14 = some (.int IntTy.u32 0) ∧
        sR.locals 60 = some (.int IntTy.u32 0) ∧ sR.locals 61 = some (.int IntTy.u32 0) ∧
        sR.locals 63 = some (.int IntTy.u32 0) ∧
        sR.locals 66 = some (.f64 wind) ∧ sR.locals 67 = some (.f64 eps) ∧
        sR.locals 68 = some (.int IntTy.i32 b68') ∧
        sR.locals 81 = some (.ptr p2b p2o) ∧ sR.locals 89 = some (.ptr rb ro) ∧
        sR.mem = s.mem ∧ sR.ro = s.ro := by
  intro r
  induction r with
  | zero =>
      intro s prev cur g b68 h0 h1 h2 h3 h12 h13 h14 h15 h20 h21 h22 h60 h61 h62 h63 h66 h67 h68 h81 h89
        hO hK hN hP hP2 hR hload hg hgl hro hseq
      exact ⟨s, b68, fun _ _ h => h, by simpa [rotEnd] using h20, by simpa [rotEnd] using h21,
        by simpa [rotEnd] using h15, by simpa [rotEnd] using h22, by simpa using h62, h12, h0, h1, h2, h3, h13, h14,
        h60, h61, h63, h66, h67, h68, h81, h89, rfl, rfl⟩
  | succ r ih =>
      intro s prev cur g b68 h0 h1 h2 h3 h12 h13 h14 h15 h20 h21 h22 h60 h61 h62 h63 h66 h67 h68 h81 h89
        hO hK hN hP hP2 hR hload hg hgl hro hseq
      obtain ⟨hprev, hcur, hb, hpb, hfirst, hdeg0, hnc, hrest⟩ := hseq
      obtain ⟨sD, sGeo, sScan, sD', sF, b68', hG, hGeo, hScan, hDisc, hBody, h21F, h15F, h22F,
        h20F, h62F, h12F, h0F, h1F, h2F, h3F, h13F, h14F, h60F, h61F, h63F, h66F, h67F, h68F,
        h81F, h89F, hmemF, hroF⟩ :=
        ear_mem_iter_rot_reach n s ob oo kb ko nb no pb po p2b p2o rb ro O K N P P2 R
          k prev cur (nxtCell N no cur) rem g wind eps b68 ks h0 h1 h2 h3 h12 h13 h14 h20 h21 h22
          h60 h61 h62 h63 h66 h67 h68 h81 h89 hO hK hN hP hP2 hR hload hnidx hpidx hp2idx hRlen
          hprev hcur hb hgt (by omega) (by omega) hfirst hbit01 hdeg0 hnc hro
      obtain ⟨sR, b68'', hcont, e20, e21, e15, e22, e62, e12, e0, e1, e2, e3, e13, e14, e60, e61,
        e63, e66, e67, e68, e81, e89, emem, ero⟩ :=
        ih sF (nxtCell P po (nxtCell N no cur)) (nxtCell N no cur) (g + 1) b68'
          h0F h1F h2F h3F h12F h13F h14F h15F h20F h21F h22F h60F h61F h62F h63F h66F h67F h68F h81F h89F
          (by rw [hmemF]; exact hO) (by rw [hmemF]; exact hK) (by rw [hmemF]; exact hN)
          (by rw [hmemF]; exact hP) (by rw [hmemF]; exact hP2) (by rw [hmemF]; exact hR)
          (by rw [hmemF]; exact hload) (by omega) (by omega) (by rw [hroF]; exact hro) hrest
      refine ⟨sR, b68'', ?_, ?_, ?_, ?_, ?_, ?_, e12, e0, e1, e2, e3, e13, e14, e60, e61, e63,
        e66, e67, e68, e81, e89, ?_, ?_⟩
      · intro sFin o hb7
        exact BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hG)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hGeo)
          (BlockRunsCall.jump (by simpa [earMemLoopFunc_block7] using hScan)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hDisc)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hBody)
          (hcont sFin o hb7)))))
      · simpa [rotEnd] using e20
      · simpa [rotEnd] using e21
      · simpa [rotEnd] using e15
      · simpa [rotEnd] using e22
      · have : g + 1 + r = g + (r + 1) := by omega
        rw [← this]; exact e62
      · rw [emem, hmemF]
      · rw [ero, hroF]

/-- `r` rotated ears followed by the clip fold, at the `earMemLoopFunc` level. The `r`
rotations are `RotSeq`; the fold then runs from the final `(pR, cR)`. -/
theorem ear_mem_loop_with_rotN_reach
    (m n r : Nat) (s : State) (ob oo kb ko nb no pb po p2b p2o rb ro : Nat)
    (O K N P P2 R : Block)
    (k prev cur rem g wind eps b68 ks ks' pR cR : Nat)
    (hkm : m + 3 = rem)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h15 : s.locals 15 = some (.int IntTy.u32 cur))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 (nxtCell N no cur)))
    (h60 : s.locals 60 = some (.int IntTy.u32 0))
    (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 b68))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2)
    (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk : k ≤ n)
    (hkIter : ∀ j ≤ n - 1, emitKN j < 2 ^ 32)
    (hkEqFn : ∀ j ≤ n - 1, emitKN j = j + 1) (hksum : k + rem = n)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRlen : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n) (hn32 : n < 2 ^ 32)
    (hg32 : g + r < 2 ^ 32) (hgt : 3 < rem) (hgle : g + r ≤ rem)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hneRO : rb ≠ ob) (hneRK : rb ≠ kb) (hneRN : rb ≠ nb) (hneRP : rb ≠ pb)
    (hneRP2 : rb ≠ p2b)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hseq : RotSeq N P R P2 no po ro p2o n wind eps ks r prev cur)
    (hend : rotEnd N P no po r prev cur = (pR, cR))
    (hcR : cR < n) (hbR : nxtCell N no cR < n) (hpR : pR < n)
    (hdn : nxtCell N no (nxtCell N no cR) < n) (hppn : nxtCell P po pR < n)
    (hwalk : ∀ j ≤ m + 1, iterN (nxtCell N no) j cR ≠ pR)
    (hwalkN : ∀ j ≤ m + 1, iterN (nxtCell N no) j cR < n)
    (hfirst' : FirstHit N no n (nxtCell N no (nxtCell N no cR)) pR ks')
    (hclip : ∀ j < m, ClipCond P2 p2o pR (iterN (nxtCell N no) j cR)
      (nxtCell N no (iterN (nxtCell N no) j cR)) n wind eps)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall blockedScanProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldAdv (nxtCell N no) oo pR m cR k O)
        oo (k + m) (iterN (nxtCell N no) m cR) (nxtCell N no (iterN (nxtCell N no) m cR))
        (nxtCell N no (nxtCell N no (iterN (nxtCell N no) m cR)))) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  obtain ⟨sR, b68', hcont, e20, e21, e15, e22, e62, e12, e0, e1, e2, e3, e13, e14, e60, e61, e63,
    e66, e67, e68, e81, e89, emem, ero⟩ :=
    ear_mem_rot_prefix n ob oo kb ko nb no pb po p2b p2o rb ro O K N P P2 R k rem wind eps ks
      hnidx hpidx hp2idx hRlen hgt hbit01 r s prev cur g b68 h0 h1 h2 h3 h12 h13 h14 h15 h20 h21
      h22 h60 h61 h62 h63 h66 h67 h68 h81 h89 hO hK hN hP hP2 hR hload hg32 hgle hro hseq
  rw [hend] at e20 e21 e15 e22
  obtain ⟨sF, hTail, hOf, hKf, _h63f, _h32f, _h38f, NF, PF, hNF, hPF⟩ :=
    ear_mem_loop_reach_clip m n sR ob oo kb ko nb no pb po O K N P
      k pR cR (nxtCell N no cR) (nxtCell N no (nxtCell N no cR)) rem (g + r) wind eps b68'
      p2b p2o P2 hkm e0 e1 e2 e3 e12 e13 e14 e15 e20 e21 e22 e60 e61 e62
      hg32 hgle e63 e81 (by rw [emem]; exact hP2) hp2idx hneOP2 hneKP2 hneNP2 hnePP2 hclip hn32
      e66 e67 e68 (by rw [emem]; exact hO) (by rw [emem]; exact hK) (by rw [emem]; exact hN)
      (by rw [emem]; exact hP) (by rw [emem]; exact hload)
      (cell_nxtCell N no cR (hnidx cR hcR)) (cell_nxtCell N no _ (hnidx _ hbR))
      hb0 hb1 hb2 hbk hk hkIter hkEqFn hksum hnidx hpidx hcR hbR hpR hwalk hwalkN
      hrem32 hremn hneOK hneON hneOP hneKN hneKP hneNP
      rb ro R e89 (by rw [emem]; exact hR) hneRO hneRK hneRN hneRP hneRP2
      ks' hfirst' hbit01 hRlen _ hppn (cell_nxtCell P po pR (hpidx pR hpR))
      (by rw [ero]; exact hro)
  exact ⟨sF, hcont sF _ hTail, hOf, hKf, NF, PF, hNF, hPF⟩

end Obj.C0
