import Obj.C0.EarScript2

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

theorem ear_mem_loop_script2
    (sc : List Bool) (n : Nat) (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur b c rem : Nat) (g relax wind eps b68 : Nat)
    (p2b p2o : Nat) (P2 : Block)
    (hwf : ScriptWF sc rem)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h15 : s.locals 15 = some (.int IntTy.u32 cur))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 b))
    (h62 : s.locals 62 = some (.int IntTy.u32 g)) (hg32 : g ≤ rem + 1)
    (h63 : s.locals 63 = some (.int IntTy.u32 relax)) (hrl : relax ≤ 2)
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hP2 : s.mem p2b = some P2)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hn32 : n < 2 ^ 32) (hn1 : n + 1 < 2 ^ 32)
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps)) (h68 : s.locals 68 = some (.int IntTy.i32 b68))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hcellA : Cell N (no + cur * 4) 4 b)
    (hcellB : Cell N (no + b * 4) 4 c)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk : k ≤ n)
    (hkIter : ∀ j ≤ n - 1, emitKN j < 2 ^ 32)
    (hkEqFn : ∀ j ≤ n - 1, emitKN j = j + 1) (hksum : k + rem = n)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hcur : cur < n) (hbnd : b < n) (hprev : prev < n)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (rb ro : Nat) (R : Block)
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hR : s.mem rb = some R)
    (hring : RingInv no po n ⟨N, P, R, prev, cur, rem⟩)
    (hscript : ScriptOK2 no po ro p2o wind eps P2 sc ⟨N, P, R, prev, cur, rem⟩ g relax)
    (hneRO : rb ≠ ob) (hneRK : rb ≠ kb) (hneRN : rb ≠ nb) (hneRP : rb ≠ pb)
    (hneRP2 : rb ≠ p2b)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hRlen : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (pp : Nat) (hppn : pp < n) (hcellPp : Cell P (po + prev * 4) 4 pp)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall blockedScanProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (scOut oo ko no po ro p2o wind eps P2 sc ⟨N, P, R, prev, cur, rem⟩ k O K).1 ∧
      sF.mem kb = some (scOut oo ko no po ro p2o wind eps P2 sc ⟨N, P, R, prev, cur, rem⟩ k O K).2 ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  induction sc generalizing R hR hbit01 hRlen b68 s O K N P k prev cur b c rem g relax pp with
  | nil =>
      have hrem : rem = 3 := by simpa [ScriptWF] using hwf
      subst rem
      obtain ⟨sD, hG, hl12, h62G, h63G, h60G, h96G, hlocG, hmD, hroD⟩ := ear_mem_guard_exit_gen s 3 g relax eps h12 (by omega) h62 h63 h67 hrl (by omega) hro
      have hcellAD : Cell N (no + cur * 4) 4 b := by simpa [hmD] using hcellA
      have hcellBD : Cell N (no + b * 4) 4 c := by simpa [hmD] using hcellB
      have hloadA : Memory.load sD.mem (.int IntTy.u32) (.ptr nb (no + cur * 4)) =
          .ok (.int IntTy.u32 b) := by
        have hrb : readBytes sD.mem nb (no + cur * 4) IntTy.u32.bytes =
            .ok (encodeLE IntTy.u32.bytes b) := by
          exact readBytes_cell sD.mem nb (no + cur * 4) IntTy.u32.bytes b N
            (by simpa [hmD] using hN) hcellAD
        rw [Memory.load, hrb]
        simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
        simpa [IntTy.u32, IntTy.bytes] using hcellAD.2.2
      have hloadBc : Memory.load sD.mem (.int IntTy.u32) (.ptr nb (no + b * 4)) =
          .ok (.int IntTy.u32 c) := by
        have hrb : readBytes sD.mem nb (no + b * 4) IntTy.u32.bytes =
            .ok (encodeLE IntTy.u32.bytes c) := by
          exact readBytes_cell sD.mem nb (no + b * 4) IntTy.u32.bytes c N
            (by simpa [hmD] using hN) hcellBD
        rw [Memory.load, hrb]
        simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
        simpa [IntTy.u32, IntTy.bytes] using hcellBD.2.2
      obtain ⟨sF, hF, hOf, hKf, hNf, hPf, hlenO, hlenK, hlenN, hloc63F, hloc32F, hloc38F⟩ :=
        ear_mem_finish_step sD ob oo kb ko nb no pb po O K N P k cur b c
          (by simpa [hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h0)
          (by simpa [hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h1)
          (by simpa [hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h2)
          (by simpa [hlocG 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h15)
          (by simpa [hmD] using hO) (by simpa [hmD] using hK) (by simpa [hmD] using hN)
          (by simpa [hmD] using hP)
          hcellAD.1 hcellBD.1 hloadA hloadBc
          (by simpa [hmD] using hload)
          (hb0 k (by omega)) (hb1 k (by omega)) (hb2 k (by omega)) hbk
          hneOK hneON hneOP hneKN hneKP (by simpa [hroD] using hro)
      exact ⟨sF, BlockRunsCall.jump
        (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hG)
        (blockRunsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hF),
        (by
          have e1 : nxtCell N no cur = b := nxtCell_eq_of_cell N no cur b hcellAD
          have e2 : nxtCell N no b = c := nxtCell_eq_of_cell N no b c hcellBD
          show sF.mem ob = some (earOFinal O oo k cur (nxtCell N no cur)
            (nxtCell N no (nxtCell N no cur)))
          rw [e1, e2]
          simpa [earOFinal] using hOf),
        (by
          show sF.mem kb = some (splice K ko (encodeLE 4 (emitKN k)))
          simpa [earKSplice, kIter] using hKf),         _, _, hNf, hPf⟩
  | cons hd sc' ih =>
    cases hd with
    | true =>
        have hfb : nxtCell N no cur = b := nxtCell_eq_of_cell N no cur b hcellA
        have hfc : nxtCell N no b = c := nxtCell_eq_of_cell N no b c hcellB
        obtain ⟨hrem4, hwf2⟩ := hwf
        obtain ⟨m, hm⟩ : ∃ m, m + 1 + 3 = rem := ⟨rem - 4, by omega⟩
        have hkm : m + 1 + 3 = rem := hm
        obtain ⟨hwalk0, hwalkN0, hfirst0⟩ :=
          ringInv_walk no po n ⟨N, P, R, prev, cur, rem⟩ hring (by show 4 ≤ rem; omega)
        have hwalk : ∀ j ≤ m + 1 + 1, iterN (nxtCell N no) j cur ≠ prev :=
          fun j hj => hwalk0 j (by show j ≤ rem - 2; omega)
        have hwalkN : ∀ j ≤ m + 1 + 1, iterN (nxtCell N no) j cur < n :=
          fun j hj => hwalkN0 j (by show j ≤ rem - 2; omega)
        have hfirst : FirstHit N no n (nxtCell N no b) prev (rem - 3) := by
          have := hfirst0
          simp only [] at this
          rw [hfb] at this
          exact this
        have hc0 : cur ≠ prev := hwalk 0 (by omega)
        have hb_ne : b ≠ prev := by
          have := hwalk 1 (by omega); simpa [iterN_succ, iterN_zero, hfb] using this
        have hc_ne : c ≠ prev := by
          have := hwalk 2 (by omega); simpa [iterN_succ, iterN_zero, hfb, hfc] using this
        have hc2 : c < n := by
          have := hwalkN 2 (by omega); simpa [iterN_succ, iterN_zero, hfb, hfc] using this
        have hposA : no + cur * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cur * 4 := by
          rcases Nat.lt_or_gt_of_ne hc0 with h | h
          · left; omega
          · right; omega
        have hposB : no + b * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + b * 4 := by
          rcases Nat.lt_or_gt_of_ne hb_ne with h | h
          · left; omega
          · right; omega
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
            wind (epsR rem g relax eps) (rem - 3) (nxtCell N no b) 0 := ⟨_, rfl⟩
        have hblocked : blocked = 0 ∨ blocked = 1 := by
          rw [hblockedDef]; exact scanRingC_01 N R P2 no ro p2o prev _ _ _ wind (epsR rem g relax eps) (rem - 3) _ 0 (Or.inl rfl)
        obtain ⟨convex, hconv⟩ : ∃ x, x = (if fgt' (fmulBits wind raw) (epsR rem g relax eps) then 1 else 0) := ⟨_, rfl⟩
        have hconv01 : convex = 0 ∨ convex = 1 := by
          rw [hconv]; split <;> simp
        obtain ⟨deg, hdegDef⟩ : ∃ x, x = (if fle (dabsM raw) (epsR rem g relax eps) then 1 else 0) := ⟨_, rfl⟩
        have hdeg01 : deg = 0 ∨ deg = 1 := by rw [hdegDef]; split <;> simp
        obtain ⟨clip, hclipEq⟩ : ∃ x, x = Nat.lor deg (Nat.land convex (1 - blocked)) := ⟨_, rfl⟩
        have hgt : 3 < rem := by omega
        obtain ⟨sD, hG, hl12, h62G, h63G, h60G, h96G, hlocG, hmD, hroD⟩ := ear_mem_guard_continue_gen s rem g relax eps h12 hgt h62 h63 h67 hrl (by omega) hro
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
        have h67Geo : sGeo.locals 96 = some (.f64 (epsR rem g relax eps)) := by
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
            (pf64d P2 p2o (b * 16)) (pf64d P2 p2o (b * 16 + 8)) wind (epsR rem g relax eps)
            (.int IntTy.u32 rem) (.int IntTy.u32 0) (.int IntTy.u32 0)
            h0Geo h1Geo h2Geo h3Geo h89Geo h12Geo h13Geo h14Geo
            h20Geo h21Geo h22Geo h81Geo h66Geo h67Geo
            hNGeo hRGeo hP2Geo (by rw [hroGeo, hroD]; exact hro)
            (cell_nxtCell N no b (hnidx b hbnd))
            (hcellP2x prev hprev) (hcellP2y prev hprev) (hcellP2x cur hcur) (hcellP2y cur hcur)
            (hcellP2x b hbnd) (hcellP2y b hbnd)
            (rem - 3) hfirst hbit01 hrange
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
        obtain ⟨sD', hDisp, h38D, hlocD', hmemD', hroD'⟩ : ∃ sD', RunsCall earMemLoopProg sScan
            (earMemLoopFunc.block 1) (.jump 3) sD' ∧ sD'.locals 38 = some (.int IntTy.i32 1) ∧
            (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 →
              r ≠ 78 → r ≠ 96 → sD'.locals r = sScan.locals r) ∧
            sD'.mem = sScan.mem ∧ sD'.ro = sScan.ro := by
          by_cases hfo : guardForced rem g relax = 1
          · exact ear_mem_decision_gen_forced sScan raw wind eps blocked deg convex (guardRelax rem g relax)
              (by rw [hp65, h65Geo])
              (by rw [hp66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
              (by rw [hp63, hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h63G)
              (guardRelax_le rem g relax hrl)
              (by rw [hp67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
              (by rw [hp60, hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h60G, hfo])
              h68ss hblocked hdegDef hconv
              (by rw [hroScan, hroGeo, hroD]; exact hro)
          · have hcv := hscript.1.resolve_left hfo
            have hclip1 : clip = 1 := by
              simp only [clipVal, dsRaw, dsBlocked, dsPt, hfb] at hcv
              rw [hclipEq, hdegDef, hconv, hblockedDef, hrawEq]
              exact hcv
            have hfz : guardForced rem g relax = 0 := by
              have := guardForced_le rem g relax
              omega
            obtain ⟨sX, hX1, hX2, hX3, hX4, hX5⟩ := ear_mem_decision_gen_clip sScan raw wind eps blocked deg convex clip (guardRelax rem g relax)
              (by rw [hp65, h65Geo])
              (by rw [hp66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
              (by rw [hp63, hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h63G)
              (guardRelax_le rem g relax hrl)
              (by rw [hp67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
              (by rw [hp60, hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h60G, hfz])
              h68ss hblocked hdegDef hconv hclipEq hclip1
              (by rw [hroScan, hroGeo, hroD]; exact hro)
            exact ⟨sX, hX1, by rw [hX2, hclip1], hX3, hX4, hX5⟩
        let hBodyEx := ear_mem_body_step sD' ob oo kb ko nb no pb po O K N P k prev cur b c rem
            (by rw [hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL0, hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
            (by rw [hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL1, hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
            (by rw [hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL2, hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
            (by rw [hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL3, hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
            (by rw [hlocD' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL12, hlocGeo 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
            (by rw [hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL13, hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
            (by rw [hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL14, hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
            (by rw [hlocD' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL20, hlocGeo 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
            (by rw [hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL21, hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
            (by rw [hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL22, hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
            (by rw [hmemD', hmemScan, hmemGeo]; simpa [hmD] using hO) (by rw [hmemD', hmemScan, hmemGeo]; simpa [hmD] using hK)
            (by rw [hmemD', hmemScan, hmemGeo]; simpa [hmD] using hN) (by rw [hmemD', hmemScan, hmemGeo]; simpa [hmD] using hP)
            (by rw [hmemD', hmemScan, hmemGeo]; simpa [hmD] using hload)
            (hb0 k (by omega)) (hb1 k (by omega)) (hb2 k (by omega)) hbk (hkIter k (by omega))
            (hnidx prev hprev) hcellA hcellB hposA hposB (hpidx b hbnd)
            hgt hrem32 hneOK hneON hneOP hneKN hneKP hneNP
            (.ptr rb ro) true
            (by rw [hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL89, hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89)
            (by simp [Memory.truthy])
            (by rw [hroD', hroScan, hroGeo, hroD]; exact hro)
        let sB := Classical.choose hBodyEx
        have hBodySpec := Classical.choose_spec hBodyEx
        have hBody : RunsCall earMemLoopProg sD' (earMemLoopFunc.block 3) (.jump 8) sB := by simpa using hBodySpec.1
        have hres : EarIterResult sD' sB ob oo kb ko nb no pb po O K N P rem k prev cur b c := hBodySpec.2
        have hl12B : sB.locals 12 = some (.int IntTy.u32 (rem - 1)) := hres.remLocal
        have hloc : LocalPres sB sD' := hres.pres
        let KF : Block := splice K ko (encodeLE 4 (emitKN k))
        let OF : Block := earOFoldStep O oo k prev cur b
        obtain ⟨NF, PF, hOF, hKF, hNF, hPF, hOFlRaw, hKFlRaw, hNFlRaw, hPFlRaw, hloadB, hcellAnext, hcellBnext, hNFEq, hPFEq⟩ := hres.blocks
        have hOFl' : OF.length = O.length := by
          have h := congrArg (fun x : Option Block => (x.getD ([] : Block)).length) hOF
          simpa using h.symm.trans hOFlRaw
        have hKFl' : KF.length = K.length := by
          have h := congrArg (fun x : Option Block => (x.getD ([] : Block)).length) hKF
          simpa using h.symm.trans hKFlRaw
        have hNFl' : NF.length = N.length := by
          have h := congrArg (fun x : Option Block => (x.getD ([] : Block)).length) hNF
          simpa using h.symm.trans hNFlRaw
        have hPFl' : PF.length = P.length := by
          have h := congrArg (fun x : Option Block => (x.getD ([] : Block)).length) hPF
          simpa using h.symm.trans hPFlRaw
        have hb0' : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ OF.length := by
          intro j hj; rw [hOFl']; exact hb0 j hj
        have hb1' : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ OF.length := by
          intro j hj; rw [hOFl']; exact hb1 j hj
        have hb2' : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ OF.length := by
          intro j hj; rw [hOFl']; exact hb2 j hj
        have hbk' : ko + 4 ≤ KF.length := by rw [hKFl']; exact hbk
        have hnidx' : ∀ j < n, no + j * 4 + 4 ≤ NF.length := by
          intro j hj; rw [hNFl']; exact hnidx j hj
        have hpidx' : ∀ j < n, po + j * 4 + 4 ≤ PF.length := by
          intro j hj; rw [hPFl']; exact hpidx j hj
        have hkm' : ScriptWF sc' (rem - 1) := hwf2
        have hboundP : no + prev * 4 + 4 ≤ N.length := hnidx prev hprev
        have hnext32 : b < 256 ^ 4 := hcellA.2.2
        have h89B : sB.locals 89 = some (.ptr rb ro) := by
          rw [hloc.get 89 (by decide) (by decide) (by decide) (by decide), hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL89, hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89
        have h20B : sB.locals 20 = some (.int IntTy.u32 prev) := by
          rw [hloc.get 20 (by decide) (by decide) (by decide) (by decide), hlocD' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL20, hlocGeo 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20
        have h22B : sB.locals 22 = some (.int IntTy.u32 b) := by
          rw [hloc.get 22 (by decide) (by decide) (by decide) (by decide), hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL22, hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22
        have h0B : sB.locals 0 = some (.ptr ob oo) := by
          rw [hloc.get 0 (by decide) (by decide) (by decide) (by decide), hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL0, hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0
        have h1B : sB.locals 1 = some (.ptr kb ko) := by
          rw [hloc.get 1 (by decide) (by decide) (by decide) (by decide), hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL1, hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
        have h2B : sB.locals 2 = some (.ptr nb no) := by
          rw [hloc.get 2 (by decide) (by decide) (by decide) (by decide), hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL2, hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
        have h3B : sB.locals 3 = some (.ptr pb po) := by
          rw [hloc.get 3 (by decide) (by decide) (by decide) (by decide), hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL3, hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
        have h81B : sB.locals 81 = some (.ptr p2b p2o) := by
          rw [hloc.get 81 (by decide) (by decide) (by decide) (by decide), hlocD' 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL81, hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81
        have h66B : sB.locals 66 = some (.f64 wind) := by
          rw [hloc.get 66 (by decide) (by decide) (by decide) (by decide), hlocD' 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66
        have h67B : sB.locals 67 = some (.f64 eps) := by
          rw [hloc.get 67 (by decide) (by decide) (by decide) (by decide), hlocD' 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) , hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67
        obtain ⟨vp, hvp⟩ : ∃ x, x = reflexBitOf wind eps (earRaw P2 p2o pp prev b) := ⟨_, rfl⟩
        obtain ⟨vn, hvn⟩ : ∃ x, x = reflexBitOf wind eps (earRaw P2 p2o prev b c) := ⟨_, rfl⟩
        have hP2B : sB.mem p2b = some P2 := by
          rw [hres.memOther p2b (Ne.symm hneOP2) (Ne.symm hneKP2) (Ne.symm hneNP2) (Ne.symm hnePP2), hmemD', hmemScan, hmemGeo]; simpa [hmD] using hP2
        have hcppF : Cell PF (po + prev * 4) 4 pp := by
          rw [hPFEq]
          exact cell_splice_other P (po + b * 4) (encodeLE 4 prev) (po + prev * 4) 4 pp
            (by simpa [encodeLE_length] using hpidx b hbnd) hcellPp
            (by
              simp only [encodeLE_length]
              rcases Nat.lt_or_gt_of_ne hb_ne with hlt | hgt
              · first | (left; omega) | (right; omega)
              · first | (left; omega) | (right; omega))
        have hRB : sB.mem rb = some R := by
          rw [hres.memOther rb hneRO hneRK hneRN hneRP, hmemD', hmemScan, hmemGeo]; simpa [hmD] using hR
        have hroB : sB.ro = false := by
          rw [hres.roSame, hroD', hroScan, hroGeo, hroD]; exact hro
        obtain ⟨newp, hnewp_def⟩ : ∃ x, x = (if vp = 0 then clearNew (reflexByte R ro prev) ((1 <<< (prev &&& 7)) % 2 ^ 32)
            else setNew (reflexByte R ro prev) ((1 <<< (prev &&& 7)) % 2 ^ 32)) := ⟨_, rfl⟩
        have hnewp : newp < 256 := by
          rw [hnewp_def]; split
          · exact clearNew_lt _ _
          · exact setNew_lt _ _
        obtain ⟨R1, hR1def⟩ : ∃ R1, R1 = splice R (ro + (prev >>> 3)) (encodeLE 1 newp) := ⟨_, rfl⟩
        have hboundp : ro + (prev >>> 3) + 1 ≤ R.length := hRlen prev hprev
        have hR1len : R1.length = R.length := by
          rw [hR1def]; exact splice_length R _ _ (by simpa [encodeLE_length] using hboundp)
        have hbit01_1 := hbit01_setReflex R ro prev newp hboundp hnewp hbit01
        obtain ⟨newn, hnewn_def⟩ : ∃ x, x = (if vn = 0 then clearNew (reflexByte R1 ro b) ((1 <<< (b &&& 7)) % 2 ^ 32)
            else setNew (reflexByte R1 ro b) ((1 <<< (b &&& 7)) % 2 ^ 32)) := ⟨_, rfl⟩
        have hnewn : newn < 256 := by
          rw [hnewn_def]; split
          · exact clearNew_lt _ _
          · exact setNew_lt _ _
        obtain ⟨R2, hR2def⟩ : ∃ R2, R2 = splice R1 (ro + (b >>> 3)) (encodeLE 1 newn) := ⟨_, rfl⟩
        have hboundb : ro + (b >>> 3) + 1 ≤ R1.length := by rw [hR1len]; exact hRlen b hbnd
        have hR2len : R2.length = R.length := by
          rw [hR2def, ← hR1len]; exact splice_length R1 _ _ (by simpa [encodeLE_length] using hboundb)
        have hRlen2 : ∀ q < n, ro + (q >>> 3) + 1 ≤ R2.length := by
          intro q hq; rw [hR2len]; exact hRlen q hq
        have hbit01_2 : ∀ q, (reflexByte R2 ro q >>> (q &&& 7)) % 2 = 0 ∨
                             (reflexByte R2 ro q >>> (q &&& 7)) % 2 = 1 := by
          rw [hR2def]; exact hbit01_setReflex R1 ro b newn hboundb hnewn (by rw [hR1def]; exact hbit01_1)
        obtain ⟨sR, hReflex, hR2mem, hl0R, hl1R, hl2R, hl3R, hlocR, hroR, hothR⟩ :=
          ear_mem_reflex_step sB ob oo kb ko nb no pb po rb ro p2b p2o prev b c pp NF PF P2 R R1
            wind eps vp vn (reflexByte R ro prev) (reflexByte R1 ro b)
            h0B h1B h2B h3B h20B h22B h66B h67B h81B h89B hNF hcellBnext hPF hcppF hP2B
            n hp2idx hppn hprev hbnd hc2 hvp hvn hRB (cell_reflexByte R ro prev hboundp)
            (by rw [hR1def, hnewp_def]) (cell_reflexByte R1 ro b hboundb) hroB
        have hR2R : sR.mem rb = some R2 := by
          rw [hR2mem, hR2def, hnewn_def]
        have hcpbF : Cell PF (po + b * 4) 4 prev := by
          rw [hPFEq]
          exact cell_splice_same P (po + b * 4) 4 prev (hpidx b hbnd)
            (by
              have h256 : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
              omega)
        have hOFR : sR.mem ob = some OF := by rw [hothR ob (Ne.symm hneRO)]; exact hOF
        have hKFR : sR.mem kb = some KF := by rw [hothR kb (Ne.symm hneRK)]; exact hKF
        have hNFR : sR.mem nb = some NF := by rw [hothR nb (Ne.symm hneRN)]; exact hNF
        have hPFR : sR.mem pb = some PF := by rw [hothR pb (Ne.symm hneRP)]; exact hPF
        have hloadBR : Memory.load sR.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 (emitKN k)) := by
          have hk : sR.mem kb = sB.mem kb := hothR kb (Ne.symm hneRK)
          simpa [Memory.load, readBytes, hk] using hloadB
        obtain ⟨sA, hAdv, hA21, hA15, hA20, hA22, hAm, hAr, hAf⟩ :=
          ear_mem_advance_step sR nb no pb po prev b c NF PF
            (by rw [hl2R]; exact h2B) (by rw [hl3R]; exact h3B)
            (by rw [hlocR 22 (by decide)]; exact h22B) hNFR hcellBnext hPFR hcpbF
        have hpp : nxtCell P po prev = pp := nxtCell_eq_of_cell P po prev pp hcellPp
        have hσ' : dsClip no po ro p2o wind eps P2 ⟨N, P, R, prev, cur, rem⟩ =
            ⟨NF, PF, R2, prev, b, rem - 1⟩ := by
          simp only [dsClip, hNFEq, hPFEq, hR2def, hR1def, hnewn_def, hnewp_def, hvp, hvn, hfb, hfc,
            hpp, reflexWrite]
        have hring' : RingInv no po n ⟨NF, PF, R2, prev, b, rem - 1⟩ := by
          rw [← hσ']
          exact ringInv_clip no po n _ hn32 hnidx hpidx hring (by show 4 ≤ rem; omega)
        have hscript' : ScriptOK2 no po ro p2o wind eps P2 sc' ⟨NF, PF, R2, prev, b, rem - 1⟩ 0 0 := by
          rw [← hσ']; exact hscript.2
        have hOFA : sA.mem ob = some OF := by rw [hAm]; exact hOFR
        have hKFA : sA.mem kb = some KF := by rw [hAm]; exact hKFR
        have hNFA : sA.mem nb = some NF := by rw [hAm]; exact hNFR
        have hPFA : sA.mem pb = some PF := by rw [hAm]; exact hPFR
        have hloadBA : Memory.load sA.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 (emitKN k)) := by
          rw [hAm]; exact hloadBR
        have hR2A : sA.mem rb = some R2 := by rw [hAm]; exact hR2R
        let hEx := ih sA OF KF NF PF (emitKN k) prev b c (nxtCell NF no c) (rem - 1) 0 0 blocked hkm'
            (by rw [hAf 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl0R, hloc.get 0 (by decide) (by decide) (by decide) (by decide), hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL0, hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
            (by rw [hAf 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl1R, hloc.get 1 (by decide) (by decide) (by decide) (by decide), hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL1, hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
            (by rw [hAf 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl2R, hloc.get 2 (by decide) (by decide) (by decide) (by decide), hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL2, hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
            (by rw [hAf 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl3R, hloc.get 3 (by decide) (by decide) (by decide) (by decide), hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL3, hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
             (by rw [hAf 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR 12 (by decide)]; exact hl12B)
            (by rw [hAf 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 13 (by decide) (by decide) (by decide) (by decide), hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL13, hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
            (by rw [hAf 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 14 (by decide) (by decide) (by decide) (by decide), hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL14, hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
            hA15
            hA20
            hA21
            hA22
            (by rw [hAf 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide)]; exact hres.guardReset)
            (by omega)
             (by rw [hAf 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide)]; exact hres.relaxReset) (by omega)
             (by rw [hAf 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 81 (by decide) (by decide) (by decide) (by decide), hlocD' 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL81, hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
             (by rw [hAm, hothR p2b (Ne.symm hneRP2), hres.memOther p2b (Ne.symm hneOP2) (Ne.symm hneKP2) (Ne.symm hneNP2) (Ne.symm hnePP2), hmemD', hmemScan, hmemGeo]; simpa [hmD] using hP2)
            (by rw [hAf 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 66 (by decide) (by decide) (by decide) (by decide), hlocD' 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
            (by rw [hAf 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 67 (by decide) (by decide) (by decide) (by decide), hlocD' 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
            (by rw [hAf 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 68 (by decide) (by decide) (by decide) (by decide), hlocD' 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68ss)
             hOFA hKFA hNFA hPFA hloadBA hcellBnext (cell_nxtCell NF no c (by rw [hNFl']; exact hnidx c hc2))
            hb0' hb1' hb2' hbk' (by rw [hkEqFn k (by omega)]; omega)
            (by rw [hkEqFn k (by omega)]; omega)
            hnidx' hpidx' hbnd hc2 hprev
            (by omega) (by omega) R2
            (by rw [hAf 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 89 (by decide) (by decide) (by decide) (by decide), hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL89, hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89)
            hR2A hring' hscript' hbit01_2 hRlen2 pp hppn hcppF
            (by rw [hAr, hroR]; exact hroB)
        let sF := Classical.choose hEx
        have hExSpec := Classical.choose_spec hEx
        have hTail := hExSpec.1
        obtain ⟨hOF', hKF', NF', PF', hNF', hPF'⟩ := hExSpec.2
        exact ⟨sF, BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hG)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hGeo)
          (BlockRunsCall.jump (by simpa [earMemLoopFunc_block7] using hScan)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hDisp)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hBody)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hReflex)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hAdv) hTail)))))),
          (by
            have e : scOut oo ko no po ro p2o wind eps P2 (true :: sc') ⟨N, P, R, prev, cur, rem⟩ k O K =
                scOut oo ko no po ro p2o wind eps P2 sc' ⟨NF, PF, R2, prev, b, rem - 1⟩ (emitKN k) OF KF := by
              simp only [scOut]; rw [hσ', hfb]
            rw [e]; exact hOF'), (by
            have e : scOut oo ko no po ro p2o wind eps P2 (true :: sc') ⟨N, P, R, prev, cur, rem⟩ k O K =
                scOut oo ko no po ro p2o wind eps P2 sc' ⟨NF, PF, R2, prev, b, rem - 1⟩ (emitKN k) OF KF := by
              simp only [scOut]; rw [hσ', hfb]
            rw [e]; exact hKF'), NF', PF', hNF', hPF'⟩


    | false =>
        obtain ⟨hrem4, hwf2⟩ := hwf
        have hfb : nxtCell N no cur = b := nxtCell_eq_of_cell N no cur b hcellA
        have hfc : nxtCell N no b = c := nxtCell_eq_of_cell N no b c hcellB
        obtain ⟨hwalk0, hwalkN0, hfirst0⟩ :=
          ringInv_walk no po n ⟨N, P, R, prev, cur, rem⟩ hring (by show 4 ≤ rem; omega)
        have hc2 : c < n := by
          have := hwalkN0 2 (by show 2 ≤ rem - 2; omega)
          simpa [iterN_succ, iterN_zero, hfb, hfc] using this
        have hfirst : FirstHit N no n (nxtCell N no b) prev (rem - 3) := by
          have := hfirst0
          simp only [] at this
          rw [hfb] at this
          exact this
        have hrot := hscript.2.1
        simp only [RotCondDS, dsRaw, dsBlocked, dsPt, hfb] at hrot
        have hg32' : (if rem < g then 0 else g) + 1 ≤ rem + 1 := by
          split <;> omega
        obtain ⟨sD, sGeo, sScan, sD', sF, b68', hG, hGeo, hScan, hDisc, hBody, h21F, h15F, h22F,
          h20F, h62F, h12F, h0F, h1F, h2F, h3F, h13F, h14F, h63F, h66F, h67F, h68F,
          h81F, h89F, hmemF, hroF⟩ :=
          ear_mem_iter_rot_gen n s ob oo kb ko nb no pb po p2b p2o rb ro O K N P P2 R
            k prev cur b rem g relax wind eps b68 (rem - 3) h0 h1 h2 h3 h12 h13 h14 h20 h21 h22
            h62 h63 h66 h67 h68 h81 h89 hO hK hN hP hP2 hR hload hnidx hpidx hp2idx hRlen
            hprev hcur hbnd (by omega) (by omega) hrl hscript.1
            (by split <;> omega) hfirst hbit01 hrot.1 hrot.2 hro
        have hpb : nxtCell P po b = cur := by
          have := hring.pn 0 (by show 0 < rem; omega)
          simpa [iterN, hfb] using this
        have hσ' : dsRot no po ⟨N, P, R, prev, cur, rem⟩ = ⟨N, P, R, cur, b, rem⟩ := by
          simp [dsRot, hfb, hpb]
        have hring' : RingInv no po n ⟨N, P, R, cur, b, rem⟩ := by
          rw [← hσ']; exact ringInv_rot no po n _ hring (by show 4 ≤ rem; omega)
        have hscript' : ScriptOK2 no po ro p2o wind eps P2 sc' ⟨N, P, R, cur, b, rem⟩ ((if rem < g then 0 else g) + 1) (guardRelax rem g relax) := by
          rw [← hσ']; exact hscript.2.2
        have hppC : Cell P (po + cur * 4) 4 prev := by
          have hcl := cell_nxtCell P po cur (hpidx cur hcur)
          have hgc : nxtCell P po cur = prev := by
            have := hring.pn (rem - 1) (by show rem - 1 < rem; omega)
            have hcyc := hring.cyc
            have hpe := hring.prevEq
            simp only [] at this hcyc hpe
            have e1 : nxtCell N no (iterN (nxtCell N no) (rem - 1) cur) = cur := by
              have h := iterN_succ (nxtCell N no) (rem - 1) cur
              rw [show rem - 1 + 1 = rem by omega] at h
              rw [← h]; exact hcyc
            rw [e1] at this
            rw [this]; exact hpe.symm
          rw [hgc] at hcl
          exact hcl
        obtain ⟨sFin, hrun, hOk, hKk, NFk, PFk, hNFk, hPFk⟩ :=
          ih (s := sF) (O := O) (K := K) (N := N) (P := P) (k := k) (prev := cur) (cur := b)
            (b := c) (c := nxtCell N no c) (rem := rem) (g := (if rem < g then 0 else g) + 1) (relax := guardRelax rem g relax) (b68 := b68') (R := R)
            (pp := prev)
            (hwf := hwf2)
            (h0 := h0F) (h1 := h1F) (h2 := h2F) (h3 := h3F) (h12 := h12F) (h13 := h13F)
            (h14 := h14F) (h15 := h15F) (h20 := by rw [h20F, hpb]) (h21 := h21F)
            (h22 := by rw [h22F, hfc])
            (h62 := by simpa using h62F) (hg32 := hg32') (h63 := h63F) (hrl := guardRelax_le rem g relax hrl) (h81 := h81F)
            (h66 := h66F) (h67 := h67F) (h68 := h68F)
            (hP2 := by rw [hmemF]; exact hP2) (hb0 := hb0) (hb1 := hb1) (hb2 := hb2) (hbk := hbk)
            (hk := hk) (hksum := hksum) (hnidx := hnidx) (hpidx := hpidx) (hrem32 := hrem32)
            (hremn := hremn) (hbit01 := hbit01) (hRlen := hRlen)
            (hO := by rw [hmemF]; exact hO) (hK := by rw [hmemF]; exact hK)
            (hN := by rw [hmemF]; exact hN) (hP := by rw [hmemF]; exact hP)
            (hload := by rw [hmemF]; exact hload)
            (hcellA := hcellB) (hcellB := cell_nxtCell N no c (hnidx c hc2))
            (hcur := hbnd) (hbnd := hc2) (hprev := hcur)
            (h89 := h89F) (hR := by rw [hmemF]; exact hR)
            (hring := hring') (hscript := hscript')
            (hppn := hprev) (hcellPp := hppC)
            (hro := by rw [hroF]; exact hro)
        refine ⟨sFin, BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hG)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hGeo)
          (BlockRunsCall.jump (by simpa [earMemLoopFunc_block7] using hScan)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hDisc)
          (BlockRunsCall.jump
          (runsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc, blockedScanFunc]) hBody)
          hrun)))), ?_, ?_, NFk, PFk, hNFk, hPFk⟩
        · have e : scOut oo ko no po ro p2o wind eps P2 (false :: sc') ⟨N, P, R, prev, cur, rem⟩ k O K =
              scOut oo ko no po ro p2o wind eps P2 sc' ⟨N, P, R, cur, b, rem⟩ k O K := by
            simp only [scOut]; rw [hσ']
          rw [e]; exact hOk
        · have e : scOut oo ko no po ro p2o wind eps P2 (false :: sc') ⟨N, P, R, prev, cur, rem⟩ k O K =
              scOut oo ko no po ro p2o wind eps P2 sc' ⟨N, P, R, cur, b, rem⟩ k O K := by
            simp only [scOut]; rw [hσ']
          rw [e]; exact hKk

end Obj.C0
