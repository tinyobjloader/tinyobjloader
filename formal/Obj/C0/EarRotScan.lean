import Obj.C0.EarNoClipScan

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Rotate decisions: an ear that is not clipped because it is reflex/flat (`convex = 0`) **or**
convex but blocked by a reflex vertex inside (scan result 1), followed by the clip fold. -/

theorem ear_mem_iter_rot_reach (n : Nat) (s : State)
    (ob oo kb ko nb no pb po p2b p2o rb ro : Nat) (O K N P P2 R : Block)
    (k prev cur b rem g wind eps b68 ks : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 b))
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
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRlen : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hprev : prev < n) (hcur : cur < n) (hbnd : b < n)
    (hgt : 3 < rem) (hg32 : g + 1 < 2 ^ 32)
    (hgle : g ≤ rem)
    (hfirst : FirstHit N no n (nxtCell N no b) prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hdeg0 : fle (dabsM (earRaw P2 p2o prev cur b)) eps = false)
    (hnc : fgt' (fmulBits wind (earRaw P2 p2o prev cur b)) eps = false ∨
      scanRingC N R P2 no ro p2o prev
        (pf64d P2 p2o (prev * 16), pf64d P2 p2o (prev * 16 + 8))
        (pf64d P2 p2o (cur * 16), pf64d P2 p2o (cur * 16 + 8))
        (pf64d P2 p2o (b * 16), pf64d P2 p2o (b * 16 + 8))
        wind eps ks (nxtCell N no b) 0 = 1)
    (hro : s.ro = false) :
    ∃ sD sGeo sScan sD' sF b68',
      RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 5) sD ∧
      RunsCall earMemLoopProg sD (earMemLoopFunc.block 5) (.jump 7) sGeo ∧
      RunsCall blockedScanProg sGeo (earMemLoopFunc.block 7) (.jump 1) sScan ∧
      RunsCall earMemLoopProg sScan (earMemLoopFunc.block 1) (.jump 4) sD' ∧
      RunsCall earMemLoopProg sD' (earMemLoopFunc.block 4) (.jump 0) sF ∧
      sF.locals 21 = some (.int IntTy.u32 b) ∧
      sF.locals 15 = some (.int IntTy.u32 b) ∧
      sF.locals 22 = some (.int IntTy.u32 (nxtCell N no b)) ∧
      sF.locals 20 = some (.int IntTy.u32 (nxtCell P po b)) ∧
      sF.locals 62 = some (.int IntTy.u32 (g + 1)) ∧
      sF.locals 12 = some (.int IntTy.u32 rem) ∧
      sF.locals 0 = some (.ptr ob oo) ∧ sF.locals 1 = some (.ptr kb ko) ∧
      sF.locals 2 = some (.ptr nb no) ∧ sF.locals 3 = some (.ptr pb po) ∧
      sF.locals 13 = some (.int IntTy.u32 0) ∧ sF.locals 14 = some (.int IntTy.u32 0) ∧
      sF.locals 60 = some (.int IntTy.u32 0) ∧ sF.locals 61 = some (.int IntTy.u32 0) ∧
      sF.locals 63 = some (.int IntTy.u32 0) ∧
      sF.locals 66 = some (.f64 wind) ∧ sF.locals 67 = some (.f64 eps) ∧
      sF.locals 68 = some (.int IntTy.i32 b68') ∧ sF.locals 81 = some (.ptr p2b p2o) ∧
      sF.locals 89 = some (.ptr rb ro) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  have hcellP2x : ∀ q, q < n → Cell P2 (p2o + q * 16) 8 (pf64d P2 p2o (q * 16)) :=
    fun q hq => cell_pf64d P2 p2o (q * 16) (by have := hp2idx q hq; omega)
  have hcellP2y : ∀ q, q < n → Cell P2 (p2o + q * 16 + 8) 8 (pf64d P2 p2o (q * 16 + 8)) :=
    fun q hq => by
      simpa [Nat.add_assoc] using cell_pf64d P2 p2o (q * 16 + 8) (by have := hp2idx q hq; omega)
  have hrange : ∀ q < n, ScanRange N R P2 no ro p2o q := fun q hq =>
    ⟨hnidx q (by omega), hRlen q (by omega), by have := hp2idx q (by omega); omega,
     by have := hp2idx q (by omega); omega⟩
  obtain ⟨raw, hrawEq⟩ : ∃ raw, raw = earRaw P2 p2o prev cur b := ⟨_, rfl⟩
  obtain ⟨blocked, hblockedDef⟩ : ∃ x, x = scanRingC N R P2 no ro p2o prev
      (pf64d P2 p2o (prev * 16), pf64d P2 p2o (prev * 16 + 8))
      (pf64d P2 p2o (cur * 16), pf64d P2 p2o (cur * 16 + 8))
      (pf64d P2 p2o (b * 16), pf64d P2 p2o (b * 16 + 8))
      wind eps ks (nxtCell N no b) 0 := ⟨_, rfl⟩
  have hblocked : blocked = 0 ∨ blocked = 1 := by
    rw [hblockedDef]; exact scanRingC_01 N R P2 no ro p2o prev _ _ _ wind eps ks _ 0 (Or.inl rfl)
  have hdeg : (0 : Nat) = if fle (dabsM raw) eps then 1 else 0 := by
    rw [hrawEq, hdeg0]; rfl
  obtain ⟨convex, hconvDef⟩ : ∃ x, x = (if fgt' (fmulBits wind raw) eps then 1 else 0) := ⟨_, rfl⟩
  have hclipEq : (0 : Nat) = Nat.lor 0 (Nat.land convex (1 - blocked)) := by
    rcases hnc with h | h
    · have : convex = 0 := by rw [hconvDef, hrawEq, h]; rfl
      rw [this]; simp
    · have : blocked = 1 := by rw [hblockedDef]; exact h
      rw [this]; simp
  obtain ⟨sD, hG, hl12, h32new, h38new, h63new, hlocG, hmD, hroD, h62G, h97G, h96G⟩ := ear_mem_guard_continue_canon s rem g eps h12 hgt h62 h63 h67 hgle (by omega) hro
  obtain ⟨sGeo, hGeo, h65Geo, h0Geo, h1Geo, h2Geo, h3Geo, hmemGeo, hroGeo, hlocGeo⟩ :=
    ear_geometry_step sD ob oo kb ko nb no pb po p2b p2o O K N P P2
      prev cur b (pf64d P2 p2o (prev * 16)) (pf64d P2 p2o (prev * 16 + 8))
      (pf64d P2 p2o (cur * 16)) (pf64d P2 p2o (cur * 16 + 8))
      (pf64d P2 p2o (b * 16)) (pf64d P2 p2o (b * 16 + 8)) raw
      (by rw [hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
      (by rw [hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
      (by rw [hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
      (by rw [hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
      (by rw [hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
      (by rw [hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
      (by rw [hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
      (by rw [hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
      (by simpa [hmD] using hP2)
      (hp2idx prev hprev) (hp2idx cur hcur) (hp2idx b hbnd)
      rfl rfl rfl rfl rfl rfl
      (by simpa [earRaw] using hrawEq)
      (by rw [hroD]; exact hro)
      (.ptr rb ro) true (by rw [hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89) (by simp [Memory.truthy])
  have h12Geo : sGeo.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocGeo 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  have h13Geo : sGeo.locals 13 = some (.int IntTy.u32 0) := by
    rw [hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h13
  have h14Geo : sGeo.locals 14 = some (.int IntTy.u32 0) := by
    rw [hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h14
  have h20Geo : sGeo.locals 20 = some (.int IntTy.u32 prev) := by
    rw [hlocGeo 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h20
  have h21Geo : sGeo.locals 21 = some (.int IntTy.u32 cur) := by
    rw [hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h21
  have h22Geo : sGeo.locals 22 = some (.int IntTy.u32 b) := by
    rw [hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h22
  have h81Geo : sGeo.locals 81 = some (.ptr p2b p2o) := by
    rw [hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h81
  have h89Geo : sGeo.locals 89 = some (.ptr rb ro) := by
    rw [hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h89
  have h66Geo : sGeo.locals 66 = some (.f64 wind) := by
    rw [hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h66
  have h67Geo : sGeo.locals 96 = some (.f64 eps) := by
    rw [hlocGeo 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h96G
  have hNGeo : sGeo.mem nb = some N := by rw [hmemGeo, hmD]; exact hN
  have hRGeo : sGeo.mem rb = some R := by rw [hmemGeo, hmD]; exact hR
  have hP2Geo : sGeo.mem p2b = some P2 := by rw [hmemGeo, hmD]; exact hP2
  obtain ⟨sScan, hScan, h68Scan, hr0, hr1, hr2, hr3, hr12, hr13, hr14,
    hp20, hp21, hp22, hp60, hp61, hp62, hp63, hp65, hp66, hp67, hp81, hp15, hp89, hp93, hp94, hmemScan, hroScan⟩ :=
    ear_scan_exec_step_reach sGeo ob oo kb ko nb no rb ro p2b p2o prev cur b (nxtCell N no b) N R P2
      (pf64d P2 p2o (prev * 16)) (pf64d P2 p2o (prev * 16 + 8))
      (pf64d P2 p2o (cur * 16)) (pf64d P2 p2o (cur * 16 + 8))
      (pf64d P2 p2o (b * 16)) (pf64d P2 p2o (b * 16 + 8)) wind eps
      (.int IntTy.u32 rem) (.int IntTy.u32 0) (.int IntTy.u32 0)
      h0Geo h1Geo h2Geo h3Geo h89Geo h12Geo h13Geo h14Geo
      h20Geo h21Geo h22Geo h81Geo h66Geo h67Geo
      hNGeo hRGeo hP2Geo (by rw [hroGeo, hroD]; exact hro)
      (cell_nxtCell N no b (hnidx b hbnd))
      (hcellP2x prev hprev) (hcellP2y prev hprev) (hcellP2x cur hcur) (hcellP2y cur hcur)
      (hcellP2x b hbnd) (hcellP2y b hbnd)
      ks hfirst hbit01 hrange
  have h68ss : sScan.locals 68 = some (.int IntTy.i32 blocked) := by
    rw [h68Scan, hblockedDef]
  have hL0 : sScan.locals 0 = sGeo.locals 0 := hr0.trans h0Geo.symm
  have hL1 : sScan.locals 1 = sGeo.locals 1 := hr1.trans h1Geo.symm
  have hL2 : sScan.locals 2 = sGeo.locals 2 := hr2.trans h2Geo.symm
  have hL3 : sScan.locals 3 = sGeo.locals 3 := hr3.trans h3Geo.symm
  have hL12 : sScan.locals 12 = sGeo.locals 12 := hr12.trans h12Geo.symm
  have hL13 : sScan.locals 13 = sGeo.locals 13 := hr13.trans h13Geo.symm
  have hL14 : sScan.locals 14 = sGeo.locals 14 := hr14.trans h14Geo.symm
  have hL15 : sScan.locals 15 = sGeo.locals 15 := hp15
  have hL20 : sScan.locals 20 = sGeo.locals 20 := hp20
  have hL21 : sScan.locals 21 = sGeo.locals 21 := hp21
  have hL22 : sScan.locals 22 = sGeo.locals 22 := hp22
  have hL60 : sScan.locals 60 = sGeo.locals 60 := hp60
  have hL61 : sScan.locals 61 = sGeo.locals 61 := hp61
  have hL62 : sScan.locals 62 = sGeo.locals 62 := hp62
  have hL63 : sScan.locals 63 = sGeo.locals 63 := hp63
  have hL65 : sScan.locals 65 = sGeo.locals 65 := hp65
  have hL66 : sScan.locals 66 = sGeo.locals 66 := hp66
  have hL67 : sScan.locals 67 = sGeo.locals 67 := hp67
  have hL81 : sScan.locals 81 = sGeo.locals 81 := hp81
  have hL89 : sScan.locals 89 = sGeo.locals 89 := hp89
  have hL93 : sScan.locals 93 = sGeo.locals 93 := hp93
  have hL94 : sScan.locals 94 = sGeo.locals 94 := hp94
  obtain ⟨sD', hDisc, h38D, hlocD', hmemD', hroD'⟩ :=
    ear_mem_decision_step_noclip sScan raw wind eps blocked 0 convex 0
      (by rw [hp65, h65Geo])
      (by rw [hp66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
      (by rw [hp63, hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simpa using h63new)
          (by rw [hp67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hp60, hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h97G)
      h68ss hblocked hdeg hconvDef hclipEq rfl
      (by rw [hroScan, hroGeo, hroD]; exact hro)
  obtain ⟨sN, hBody, h21N, h15N, h20N, h22N, h62N, hmemN, hroN, hlocN⟩ :=
    ear_mem_no_clip_step sD' nb no pb po N P cur b (nxtCell N no b) (nxtCell P po b) g
      (by rw [hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL2, hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
      (by rw [hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL3, hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
      (by rw [hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL21, hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
      (by rw [hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL22, hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
      (by rw [hlocD' 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL62, hlocGeo 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , h62G])
      (by rw [hmemD', hmemScan, hmemGeo]; simpa [hmD] using hN)
      (by rw [hmemD', hmemScan, hmemGeo]; simpa [hmD] using hP)
      (cell_nxtCell N no b (hnidx b hbnd)) (cell_nxtCell P po b (hpidx b hbnd)) hg32
  have hbody0 : RunsCall earMemLoopProg sD' (earMemLoopFunc.block 4) (.jump 0) sN := hBody
  refine ⟨sD, sGeo, sScan, sD', sN, blocked, hG, ?_, hScan, hDisc, hbody0, h21N, h15N, h22N, h20N, h62N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hGeo
  · rw [hlocN 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL12, hlocGeo 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  · rw [hlocN 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL0, hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h0
  · rw [hlocN 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL1, hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h1
  · rw [hlocN 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL2, hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h2
  · rw [hlocN 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL3, hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h3
  · rw [hlocN 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL13, hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h13
  · rw [hlocN 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL14, hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h14
  · rw [hlocN 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL60, hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , h97G]
  · rw [hlocN 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL61, hlocGeo 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h61
  · rw [hlocN 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL63, hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ]
    exact h63new
  · rw [hlocN 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h66
  · rw [hlocN 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h67
  · rw [hlocN 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h68ss
  · rw [hlocN 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL81, hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h81
  · rw [hlocN 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL89, hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h89
  · refine ⟨?_, ?_⟩
    · rw [hmemN, hmemD', hmemScan, hmemGeo, hmD]
    · simpa [hroN, hroD', hroScan, hroGeo, hroD] using hro



/-- A scan-path no-clip iteration followed by the advancing clip fold. -/
theorem ear_mem_loop_with_rot_reach
    (m n : Nat) (s : State) (ob oo kb ko nb no pb po p2b p2o rb ro : Nat)
    (O K N P P2 R : Block)
    (k prev cur b rem g wind eps b68 ks ks2 : Nat)
    (hkm : m + 3 = rem)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 b))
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
    (hprev : prev < n) (hcur : cur < n) (hbnd : b < n)
    (hdn : nxtCell N no b < n) (hp_n : nxtCell P po b < n)
    (hpp_n : nxtCell P po (nxtCell P po b) < n)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n) (hn32 : n < 2 ^ 32)
    (hg32 : g + 1 < 2 ^ 32) (hgt : 3 < rem) (hgle : g + 1 ≤ rem)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hneRO : rb ≠ ob) (hneRK : rb ≠ kb) (hneRN : rb ≠ nb) (hneRP : rb ≠ pb)
    (hneRP2 : rb ≠ p2b)
    (hfirst : FirstHit N no n (nxtCell N no b) prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hdeg0 : fle (dabsM (earRaw P2 p2o prev cur b)) eps = false)
    (hnc : fgt' (fmulBits wind (earRaw P2 p2o prev cur b)) eps = false ∨
      scanRingC N R P2 no ro p2o prev
        (pf64d P2 p2o (prev * 16), pf64d P2 p2o (prev * 16 + 8))
        (pf64d P2 p2o (cur * 16), pf64d P2 p2o (cur * 16 + 8))
        (pf64d P2 p2o (b * 16), pf64d P2 p2o (b * 16 + 8))
        wind eps ks (nxtCell N no b) 0 = 1)
    (hfirst2 : FirstHit N no n (nxtCell N no (nxtCell N no b)) (nxtCell P po b) ks2)
    (hwalk2 : ∀ j ≤ m + 1, iterN (nxtCell N no) j b ≠ nxtCell P po b)
    (hwalkN2 : ∀ j ≤ m + 1, iterN (nxtCell N no) j b < n)
    (hclipWalk2 : ∀ j < m, ClipCond P2 p2o (nxtCell P po b) (iterN (nxtCell N no) j b)
      (nxtCell N no (iterN (nxtCell N no) j b)) n wind eps)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall blockedScanProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldAdv (nxtCell N no) oo (nxtCell P po b) m b k O)
        oo (k + m) (iterN (nxtCell N no) m b) (nxtCell N no (iterN (nxtCell N no) m b))
        (nxtCell N no (nxtCell N no (iterN (nxtCell N no) m b)))) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  obtain ⟨sD, sGeo, sScan, sD', sN, b68', hG, hGeo, hScan, hDisc, hBody, h21N, h15N, h22N, h20N,
    h62N, h12N, h0N, h1N, h2N, h3N, h13N, h14N, h60N, h61N, h63N, h66N, h67N, h68N, h81N, h89N,
    hmemN, hroN⟩ :=
    ear_mem_iter_rot_reach n s ob oo kb ko nb no pb po p2b p2o rb ro O K N P P2 R
      k prev cur b rem g wind eps b68 ks h0 h1 h2 h3 h12 h13 h14 h20 h21 h22 h60 h61 h62 h63
      h66 h67 h68 h81 h89 hO hK hN hP hP2 hR hload hnidx hpidx hp2idx hRlen hprev hcur hbnd
      hgt hg32 (by omega) hfirst hbit01 hdeg0 hnc hro
  have hcellPp : Cell P (po + nxtCell P po b * 4) 4 (nxtCell P po (nxtCell P po b)) :=
    cell_nxtCell P po _ (hpidx _ hp_n)
  obtain ⟨sF, hTail, hOf, hKf, _h63f, _h32f, _h38f, NF, PF, hNF, hPF⟩ :=
    ear_mem_loop_reach_clip m n sN ob oo kb ko nb no pb po O K N P
      k (nxtCell P po b) b (nxtCell N no b) (nxtCell N no (nxtCell N no b)) rem (g + 1) wind eps b68'
      p2b p2o P2 hkm h0N h1N h2N h3N h12N h13N h14N h15N h20N h21N h22N h60N h61N
      (by simpa using h62N) hg32 hgle h63N h81N (by rw [hmemN]; exact hP2) hp2idx
      hneOP2 hneKP2 hneNP2 hnePP2 hclipWalk2 hn32 h66N h67N h68N
      (by rw [hmemN]; exact hO) (by rw [hmemN]; exact hK) (by rw [hmemN]; exact hN)
      (by rw [hmemN]; exact hP) (by rw [hmemN]; exact hload)
      (cell_nxtCell N no b (hnidx b hbnd)) (cell_nxtCell N no _ (hnidx _ hdn))
      hb0 hb1 hb2 hbk hk hkIter hkEqFn hksum hnidx hpidx hbnd hdn hp_n hwalk2 hwalkN2
      hrem32 hremn hneOK hneON hneOP hneKN hneKP hneNP
      rb ro R h89N (by rw [hmemN]; exact hR) hneRO hneRK hneRN hneRP hneRP2
      ks2 hfirst2 hbit01 hRlen _ hpp_n hcellPp (by rw [hroN]; exact hro)
  refine ⟨sF, BlockRunsCall.jump
    (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hG)
    (BlockRunsCall.jump
    (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hGeo)
    (BlockRunsCall.jump (by simpa [earMemLoopFunc_block7] using hScan)
    (BlockRunsCall.jump
    (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hDisc)
    (BlockRunsCall.jump
    (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hBody)
    hTail)))), hOf, hKf, NF, PF, hNF, hPF⟩


end Obj.C0
