import Obj.C0.EarGuardCanon
import Obj.C0.EarGeometryBlock
import Obj.C0.EarCompare
import Obj.C0.EarRingCycle
import Obj.C0.EarScanPrologue
import Obj.C0.EarScanReflex
import Obj.C0.EarReflexVal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen


def earOFoldFrom (O : Block) (oo k prev cur next : Nat) : Nat → Block
  | 0 => O
  | d + 1 => earOFoldFrom (earOFoldStep O oo k prev cur next) oo (k + 1) prev cur next d

theorem earOFoldFrom_succ (O : Block) (oo k prev cur next d : Nat) :
    earOFoldFrom (earOFoldStep O oo k prev cur next) oo (k + 1) prev cur next d =
      earOFoldFrom O oo k prev cur next (d + 1) := by
  rfl

def earOFinal (O : Block) (oo k cur b c : Nat) : Block :=
  let O1 := splice O (oo + emitI k * 4) (encodeLE 4 cur)
  let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b)
  splice O2 (oo + emitI2 k * 4) (encodeLE 4 c)

def kIter (k : Nat) : Nat → Nat
  | 0 => k
  | d + 1 => emitKN (kIter k d)

theorem kIter_succ (k d : Nat) : kIter (emitKN k) d = kIter k (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [kIter, ih]

def earKSplice (K : Block) (ko k0 : Nat) : Nat → Block
  | 0 => K
  | d + 1 => splice (earKSplice K ko k0 d) ko (encodeLE 4 (kIter k0 (d + 1)))

theorem earKSplice_succ (K : Block) (ko k d : Nat) :
    earKSplice (splice K ko (encodeLE 4 (emitKN k))) ko (emitKN k) d =
      earKSplice K ko k (d + 1) := by
  induction d with
  | zero => simp [earKSplice, kIter]
  | succ d ih => simp [earKSplice, kIter_succ, ih]



theorem kIter_zero_eq (n : Nat) :
    ∀ d, d ≤ n → (∀ j ≤ n, emitKN j = j + 1) → kIter 0 d = d := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
      intro hd hkn
      simp only [kIter]
      rw [ih (by omega) hkn, hkn d (by omega)]

theorem earKSplice_eq_kFold (K : Block) (ko n d : Nat) (hd : d ≤ n)
    (hkn : ∀ j ≤ n, emitKN j = j + 1) :
    earKSplice K ko 0 d = kFold K ko d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp [earKSplice, kFold, ih (by omega), kIter_zero_eq n (d + 1) hd hkn]

theorem ear_mem_loop
    (m n : Nat) (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur b c rem : Nat) (g raw wind eps blocked deg convex clip : Nat)
    (p2b p2o : Nat) (P2 : Block)
    (hkm : m + 3 = rem)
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
    (h60 : s.locals 60 = some (.int IntTy.u32 0))
    (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 g)) (hg32 : g < 2 ^ 32) (hgle : g ≤ rem)
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hP2 : s.mem p2b = some P2)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hrawEq : raw = earRaw P2 p2o prev cur b)
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps)) (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclipEq : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip1 : clip = 1)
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
    (hposA : no + cur * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cur * 4)
    (hposB : no + b * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + b * 4)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (h89 : s.locals 89 = some (.int IntTy.u32 0))
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earMemLoopProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldFrom O oo k prev cur b m) oo (k + m) cur b c) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      sF.locals 63 = some (.int IntTy.u32 0) ∧
      (∃ v, sF.locals 32 = some (.int IntTy.u32 v)) ∧
      sF.locals 38 = some (.int IntTy.u32 0) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  induction m generalizing s O K N P k prev cur b c rem g with
  | zero =>
      have hrem : rem = 3 := by omega
      subst rem
      obtain ⟨sD, hG, hl12, h32new, h38new, h63new, hlocG, hmD, hroD, h62G, h97G, h96G⟩ := ear_mem_guard_exit_canon s 3 g eps h12 (by omega) h62 h63 h67 hgle (by omega) hro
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
      exact ⟨sF, BlockRunsCall.jump hG hF,
        (by simpa [earOFinal, earOFoldFrom] using hOf),
        (by simpa [earKSplice, kIter] using hKf), (by rw [hloc63F]; simpa using h63new),
        ⟨g, by rw [hloc32F]; simpa using h32new⟩, (by rw [hloc38F]; simpa using h38new),
        _, _, hNf, hPf⟩
  | succ m ih =>
      have hgt : 3 < rem := by omega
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
          (.int IntTy.u32 0) false (by rw [hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89) (by simp [Memory.truthy])
      obtain ⟨sD', hDisp, h38D, hlocD', hmemD', hroD'⟩ :=
        ear_mem_decision_step_general sGeo raw wind eps blocked deg convex clip
          h65Geo
          (by rw [hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
          (by rw [hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simpa using h63new)
          (by rw [hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h97G)
          (by rw [hlocGeo 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68)
          hblocked hdeg hconv hclipEq hclip1
          (by rw [hroGeo, hroD]; exact hro)
      let hBodyEx := ear_mem_body_step sD' ob oo kb ko nb no pb po O K N P k prev cur b c rem
          (by rw [hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
          (by rw [hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
          (by rw [hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
          (by rw [hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
          (by rw [hlocD' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
          (by rw [hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
          (by rw [hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
          (by rw [hlocD' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
          (by rw [hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
          (by rw [hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
          (by rw [hmemD', hmemGeo]; simpa [hmD] using hO) (by rw [hmemD', hmemGeo]; simpa [hmD] using hK)
          (by rw [hmemD', hmemGeo]; simpa [hmD] using hN) (by rw [hmemD', hmemGeo]; simpa [hmD] using hP)
          (by rw [hmemD', hmemGeo]; simpa [hmD] using hload)
          (hb0 k (by omega)) (hb1 k (by omega)) (hb2 k (by omega)) hbk (hkIter k (by omega))
          (hnidx prev hprev) hcellA hcellB hposA hposB (hpidx b hbnd)
          hgt hrem32 hneOK hneON hneOP hneKN hneKP hneNP
          (.int IntTy.u32 0) false
          (by rw [hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89)
          (by simp [Memory.truthy])
          (by rw [hroD', hroGeo, hroD]; exact hro)
      let sB := Classical.choose hBodyEx
      have hBodySpec := Classical.choose_spec hBodyEx
      have hBody : RunsCall earMemLoopProg sD' (earMemLoopFunc.block 3) (.jump 0) sB := by simpa using hBodySpec.1
      have hres : EarIterResult sD' sB ob oo kb ko nb no pb po O K N P rem k prev cur b c := hBodySpec.2
      have hl12B : sB.locals 12 = some (.int IntTy.u32 (rem - 1)) := hres.remLocal
      have hloc : LocalPres sB sD' := hres.pres
      let KF : Block := splice K ko (encodeLE 4 (emitKN k))
      let OF : Block := earOFoldStep O oo k prev cur b
      obtain ⟨NF, PF, hOF, hKF, hNF, hPF, hOFlRaw, hKFlRaw, hNFlRaw, hPFlRaw, hloadB, hcellAnext, hcellBnext, _, _⟩ := hres.blocks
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
      have hkm' : m + 3 = rem - 1 := by omega
      let hEx := ih sB OF KF NF PF (emitKN k) prev cur b c (rem - 1) 0 hkm'
          (by rw [hloc.get 0 (by decide) (by decide) (by decide) (by decide), hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
          (by rw [hloc.get 1 (by decide) (by decide) (by decide) (by decide), hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
          (by rw [hloc.get 2 (by decide) (by decide) (by decide) (by decide), hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
          (by rw [hloc.get 3 (by decide) (by decide) (by decide) (by decide), hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
           hl12B
          (by rw [hloc.get 13 (by decide) (by decide) (by decide) (by decide), hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
          (by rw [hloc.get 14 (by decide) (by decide) (by decide) (by decide), hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
          (by rw [hloc.get 15 (by decide) (by decide) (by decide) (by decide), hlocD' 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15)
          (by rw [hloc.get 20 (by decide) (by decide) (by decide) (by decide), hlocD' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
          (by rw [hloc.get 21 (by decide) (by decide) (by decide) (by decide), hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
          (by rw [hloc.get 22 (by decide) (by decide) (by decide) (by decide), hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
          (by rw [hloc.get 60 (by decide) (by decide) (by decide) (by decide), hlocD' 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h97G])
          (by rw [hloc.get 61 (by decide) (by decide) (by decide) (by decide), hlocD' 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h61)
          hres.guardReset (by omega) (by omega)
           hres.relaxReset
           (by rw [hloc.get 81 (by decide) (by decide) (by decide) (by decide), hlocD' 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
           (by rw [hres.memOther p2b (Ne.symm hneOP2) (Ne.symm hneKP2) (Ne.symm hneNP2) (Ne.symm hnePP2), hmemD', hmemGeo]; simpa [hmD] using hP2)
           hrawEq
          (by rw [hloc.get 66 (by decide) (by decide) (by decide) (by decide), hlocD' 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
          (by rw [hloc.get 67 (by decide) (by decide) (by decide) (by decide), hlocD' 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hloc.get 68 (by decide) (by decide) (by decide) (by decide), hlocD' 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68)
           hOF hKF hNF hPF hloadB hcellAnext hcellBnext
          hb0' hb1' hb2' hbk' (by rw [hkEqFn k (by omega)]; omega)
          (by rw [hkEqFn k (by omega)]; omega)
          hnidx' hpidx' hcur hbnd hprev hposA hposB
          (by omega) (by omega)
          (by rw [hloc.get 89 (by decide) (by decide) (by decide) (by decide), hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89)
          (by rw [hres.roSame, hroD', hroGeo, hroD]; exact hro)
      let sF := Classical.choose hEx
      have hExSpec := Classical.choose_spec hEx
      have hTail := hExSpec.1
      obtain ⟨hOF', hKF', hloc63', hloc32', hloc38', NF', PF', hNF', hPF'⟩ := hExSpec.2
      exact ⟨sF, BlockRunsCall.jump hG (BlockRunsCall.jump hGeo (BlockRunsCall.jump hDisp (BlockRunsCall.jump hBody hTail))),
        (by
          have hk1 : emitKN k = k + 1 := hkEqFn k (by omega)
          have hOFeq : earOFoldFrom OF oo (emitKN k) prev cur b m =
              earOFoldFrom O oo k prev cur b (m + 1) := by
            rw [hk1]
            simpa [OF] using (earOFoldFrom_succ O oo k prev cur b m)
          have hidx : emitKN k + m = k + (m + 1) := by
            rw [hk1]
            omega
          simpa [sF, hidx, hOFeq] using hOF'), (by
          rw [show sF.mem kb = some (earKSplice KF ko (emitKN k) (m + 1)) from hKF']
          simp [KF, earKSplice_succ]), (by simpa [sF] using hloc63'), (by simpa [sF] using hloc32'), (by simpa [sF] using hloc38'), NF', PF', hNF', hPF'⟩



/-! ### Advancing fold (scan path)

After each clip the C loop sets `cur := next` and re-reads `prev`/`next` from the
rings.  The emitted triangles are therefore `(prev, x_j, x_{j+1})` where
`x_j = iterN f j cur` walks the `nxt` ring (`f = nxtCell N no`). -/

def earOFoldAdv (f : Nat → Nat) (oo prev : Nat) : Nat → Nat → Nat → Block → Block
  | 0, _, _, O => O
  | m + 1, cur, k, O =>
      earOFoldAdv f oo prev m (f cur) (k + 1) (earOFoldStep O oo k prev cur (f cur))

theorem iterN_congr_walk (f g : Nat → Nat) (x : Nat) :
    ∀ m, (∀ j < m, g (iterN f j x) = f (iterN f j x)) →
      iterN g m x = iterN f m x := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [iterN_succ, iterN_succ, ih (fun j hj => h j (by omega))]
      exact h m (by omega)

theorem earOFoldAdv_congr (f g : Nat → Nat) (oo prev : Nat) :
    ∀ m cur k O, (∀ j < m, g (iterN f j cur) = f (iterN f j cur)) →
      earOFoldAdv g oo prev m cur k O = earOFoldAdv f oo prev m cur k O := by
  intro m
  induction m with
  | zero => intro cur k O _; rfl
  | succ m ih =>
      intro cur k O h
      have h0 : g cur = f cur := h 0 (by omega)
      simp only [earOFoldAdv]
      rw [h0]
      apply ih
      intro j hj
      have := h (j + 1) (by omega)
      rwa [iterN_succ_left] at this

theorem FirstHit_succ {N : Block} {no n start prev k : Nat}
    (h : FirstHit N no n start prev (k + 1)) :
    FirstHit N no n (nxtCell N no start) prev k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← iterN_succ_left]; exact h1
  · intro j hj; rw [← iterN_succ_left]; exact h2 (j + 1) (by omega)
  · intro j hj; rw [← iterN_succ_left]; exact h3 (j + 1) (by omega)

theorem clip_one_of_deg (blocked convex : Nat) (hb : blocked = 0 ∨ blocked = 1)
    (hc : convex = 0 ∨ convex = 1) :
    Nat.lor 1 (Nat.land convex (1 - blocked)) = 1 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

def ClipCond (P2 : Block) (p2o prev c nx n wind eps : Nat) : Prop :=
  fle (dabsM (earRaw P2 p2o prev c nx)) eps = true ∨
  (fgt' (fmulBits wind (earRaw P2 p2o prev c nx)) eps = true ∧
   ∀ q < n, q ≠ prev → pointInTriPt (p2dPt P2 p2o q) (p2dPt P2 p2o prev) (p2dPt P2 p2o c)
     (p2dPt P2 p2o nx) wind eps = false)

/-- If no vertex lies in the candidate ear, the blocked scan returns 0 whatever the ring
and reflex bits are (only the visited ring vertices matter). -/
theorem scanRingC_zero_of_noIn (N R P : Block) (no ro po prev : Nat)
    (pp pc pn : Nat × Nat) (wind eps n k start : Nat)
    (hf : FirstHit N no n start prev k)
    (hno : ∀ q < n, q ≠ prev → pointInTriPt (p2dPt P po q) pp pc pn wind eps = false) :
    scanRingC N R P no ro po prev pp pc pn wind eps k start 0 = 0 := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
      have hne : start ≠ prev := by
        have := hf.2.1 0 (by omega); simpa [iterN_zero] using this
      have hlt : start < n := by
        have := hf.2.2 0 (by omega); simpa [iterN_zero] using this
      rw [scanRingC.eq_2, if_neg hne]
      dsimp only
      have hp := hno start hlt hne
      simp only [hp]
      simp only [Bool.false_eq_true, if_false, ite_self]
      exact ih (nxtCell N no start) (FirstHit_succ hf)

theorem ear_mem_loop_reach_clip
    (m n : Nat) (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur b c rem : Nat) (g wind eps b68 : Nat)
    (p2b p2o : Nat) (P2 : Block)
    (hkm : m + 3 = rem)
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
    (h60 : s.locals 60 = some (.int IntTy.u32 0))
    (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 g)) (hg32 : g < 2 ^ 32) (hgle : g ≤ rem)
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hP2 : s.mem p2b = some P2)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hclipWalk : ∀ j < m, ClipCond P2 p2o prev (iterN (nxtCell N no) j cur)
      (nxtCell N no (iterN (nxtCell N no) j cur)) n wind eps)
    (hn32 : n < 2 ^ 32)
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
    (hwalk : ∀ j ≤ m + 1, iterN (nxtCell N no) j cur ≠ prev)
    (hwalkN : ∀ j ≤ m + 1, iterN (nxtCell N no) j cur < n)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (rb ro : Nat) (R : Block)
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hR : s.mem rb = some R)
    (hneRO : rb ≠ ob) (hneRK : rb ≠ kb) (hneRN : rb ≠ nb) (hneRP : rb ≠ pb)
    (hneRP2 : rb ≠ p2b)
    (ks : Nat)
    (hfirst : FirstHit N no n (nxtCell N no b) prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hRlen : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (pp : Nat) (hppn : pp < n) (hcellPp : Cell P (po + prev * 4) 4 pp)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall blockedScanProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldAdv (nxtCell N no) oo prev m cur k O) oo (k + m)
        (iterN (nxtCell N no) m cur) (nxtCell N no (iterN (nxtCell N no) m cur))
        (nxtCell N no (nxtCell N no (iterN (nxtCell N no) m cur)))) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      sF.locals 63 = some (.int IntTy.u32 0) ∧
      (∃ v, sF.locals 32 = some (.int IntTy.u32 v)) ∧
      sF.locals 38 = some (.int IntTy.u32 0) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  induction m generalizing R hR hbit01 hRlen ks b68 s O K N P k prev cur b c rem g with
  | zero =>
      have hrem : rem = 3 := by omega
      subst rem
      obtain ⟨sD, hG, hl12, h32new, h38new, h63new, hlocG, hmD, hroD, h62G, h97G, h96G⟩ := ear_mem_guard_exit_canon s 3 g eps h12 (by omega) h62 h63 h67 hgle (by omega) hro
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
          simp only [earOFoldAdv, iterN_zero, e1, e2]
          simpa [earOFinal] using hOf),
        (by simpa [earKSplice, kIter] using hKf), (by rw [hloc63F]; simpa using h63new),
        ⟨g, by rw [hloc32F]; simpa using h32new⟩, (by rw [hloc38F]; simpa using h38new),
        _, _, hNf, hPf⟩
  | succ m ih =>
      have hfb : nxtCell N no cur = b := nxtCell_eq_of_cell N no cur b hcellA
      have hfc : nxtCell N no b = c := nxtCell_eq_of_cell N no b c hcellB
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
          wind eps ks (nxtCell N no b) 0 := ⟨_, rfl⟩
      have hblocked : blocked = 0 ∨ blocked = 1 := by
        rw [hblockedDef]; exact scanRingC_01 N R P2 no ro p2o prev _ _ _ wind eps ks _ 0 (Or.inl rfl)
      obtain ⟨convex, hconv⟩ : ∃ x, x = (if fgt' (fmulBits wind raw) eps then 1 else 0) := ⟨_, rfl⟩
      have hconv01 : convex = 0 ∨ convex = 1 := by
        rw [hconv]; split <;> simp
      obtain ⟨deg, hdegDef⟩ : ∃ x, x = (if fle (dabsM raw) eps then 1 else 0) := ⟨_, rfl⟩
      have hdeg01 : deg = 0 ∨ deg = 1 := by rw [hdegDef]; split <;> simp
      obtain ⟨clip, hclipEq⟩ : ∃ x, x = Nat.lor deg (Nat.land convex (1 - blocked)) := ⟨_, rfl⟩
      have hclip1 : clip = 1 := by
        have hc0 := hclipWalk 0 (by omega)
        simp only [iterN_zero, hfb] at hc0
        rcases hc0 with hd | ⟨hcv, hnoIn⟩
        · have hd1 : deg = 1 := by rw [hdegDef, hrawEq]; simp [hd]
          rw [hclipEq, hd1]
          exact clip_one_of_deg blocked convex hblocked hconv01
        · have hcv1 : convex = 1 := by rw [hconv, hrawEq]; simp [hcv]
          have hb0' : blocked = 0 := by
            rw [hblockedDef]
            exact scanRingC_zero_of_noIn N R P2 no ro p2o prev _ _ _ wind eps n ks (nxtCell N no b)
              hfirst hnoIn
          rw [hclipEq, hcv1, hb0']
          rcases hdeg01 with h | h <;> rw [h] <;> decide
      have hgt : 3 < rem := by omega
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
      obtain ⟨sD', hDisp, h38D, hlocD', hmemD', hroD'⟩ :=
        ear_mem_decision_step_general sScan raw wind eps blocked deg convex clip
          (by rw [hp65, h65Geo])
          (by rw [hp66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
          (by rw [hp63, hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simpa using h63new)
          (by rw [hp67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hp60, hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h97G)
          h68ss
          hblocked hdegDef hconv hclipEq hclip1
          (by rw [hroScan, hroGeo, hroD]; exact hro)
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
      have hkm' : m + 3 = rem - 1 := by omega
      have hboundP : no + prev * 4 + 4 ≤ N.length := hnidx prev hprev
      have hnext32 : b < 256 ^ 4 := hcellA.2.2
      obtain ⟨ks', hks'⟩ : ∃ ks', ks = ks' + 1 := by
        cases ks with
        | zero =>
            exfalso
            have h1 := hfirst.1
            simp only [iterN_zero] at h1
            rw [hfc] at h1
            exact hc_ne h1
        | succ ks' => exact ⟨ks', rfl⟩
      have hfirst' : FirstHit (splice N (no + prev * 4) (encodeLE 4 b)) no n
          (nxtCell (splice N (no + prev * 4) (encodeLE 4 b)) no c) prev ks' := by
        have h1 : FirstHit N no n (nxtCell N no b) prev (ks' + 1) := by rw [← hks']; exact hfirst
        have h2 := FirstHit_succ h1
        rw [hfc] at h2
        exact FirstHit_splice_start (next := b) hc_ne hc2 hboundP hnidx h2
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
      have hwalkB : ∀ i ≤ m + 1, iterN (nxtCell N no) i b ≠ prev := by
        intro i hi
        have := hwalk (i + 1) (by omega)
        rwa [iterN_succ_left, hfb] at this
      have hwalkNB : ∀ i ≤ m + 1, iterN (nxtCell N no) i b < n := by
        intro i hi
        have := hwalkN (i + 1) (by omega)
        rwa [iterN_succ_left, hfb] at this
      have hfNF : ∀ r, r < n → r ≠ prev →
          nxtCell (splice N (no + prev * 4) (encodeLE 4 b)) no r = nxtCell N no r :=
        fun r hrn hr => nxtCell_splice_other hboundP (cell_nxtCell N no r (hnidx r hrn)) hr
      have hitB : ∀ i ≤ m + 1, iterN (nxtCell (splice N (no + prev * 4) (encodeLE 4 b)) no) i b =
          iterN (nxtCell N no) i b := by
        intro i hi
        apply iterN_congr_walk (nxtCell N no) (nxtCell (splice N (no + prev * 4) (encodeLE 4 b)) no) b i
        intro j hj
        exact hfNF _ (hwalkNB j (by omega)) (hwalkB j (by omega))
      have hwalk' : ∀ j ≤ m + 1,
          iterN (nxtCell NF no) j b ≠ prev := by
        intro j hj; rw [hNFEq, hitB j hj]; exact hwalkB j hj
      have hwalkN' : ∀ j ≤ m + 1,
          iterN (nxtCell NF no) j b < n := by
        intro j hj; rw [hNFEq, hitB j hj]; exact hwalkNB j hj
      have hOFA : sA.mem ob = some OF := by rw [hAm]; exact hOFR
      have hKFA : sA.mem kb = some KF := by rw [hAm]; exact hKFR
      have hNFA : sA.mem nb = some NF := by rw [hAm]; exact hNFR
      have hPFA : sA.mem pb = some PF := by rw [hAm]; exact hPFR
      have hloadBA : Memory.load sA.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 (emitKN k)) := by
        rw [hAm]; exact hloadBR
      have hR2A : sA.mem rb = some R2 := by rw [hAm]; exact hR2R
      have hdegW' : ∀ j < m, ClipCond P2 p2o prev (iterN (nxtCell NF no) j b)
          (nxtCell NF no (iterN (nxtCell NF no) j b)) n wind eps := by
        intro j hj
        have hit' : iterN (nxtCell NF no) j b = iterN (nxtCell N no) j b := by
          rw [hNFEq]; exact hitB j (by omega)
        have hf' : nxtCell NF no (iterN (nxtCell N no) j b) = nxtCell N no (iterN (nxtCell N no) j b) := by
          rw [hNFEq]; exact hfNF _ (hwalkNB j (by omega)) (hwalkB j (by omega))
        rw [hit', hf']
        have h := hclipWalk (j + 1) (by omega)
        rwa [iterN_succ_left, hfb] at h
      let hEx := ih sA OF KF NF PF (emitKN k) prev b c (nxtCell NF no c) (rem - 1) 0 blocked hkm'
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
          (by rw [hAf 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 60 (by decide) (by decide) (by decide) (by decide), hlocD' 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL60, hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h97G])
          (by rw [hAf 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 61 (by decide) (by decide) (by decide) (by decide), hlocD' 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL61, hlocGeo 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h61)
          (by rw [hAf 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide)]; exact hres.guardReset) (by omega) (by omega)
           (by rw [hAf 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide)]; exact hres.relaxReset)
           (by rw [hAf 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 81 (by decide) (by decide) (by decide) (by decide), hlocD' 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL81, hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
           (by rw [hAm, hothR p2b (Ne.symm hneRP2), hres.memOther p2b (Ne.symm hneOP2) (Ne.symm hneKP2) (Ne.symm hneNP2) (Ne.symm hnePP2), hmemD', hmemScan, hmemGeo]; simpa [hmD] using hP2)
          hdegW'
          (by rw [hAf 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 66 (by decide) (by decide) (by decide) (by decide), hlocD' 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL66, hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
          (by rw [hAf 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 67 (by decide) (by decide) (by decide) (by decide), hlocD' 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL67, hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hAf 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 68 (by decide) (by decide) (by decide) (by decide), hlocD' 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68ss)
           hOFA hKFA hNFA hPFA hloadBA hcellBnext (cell_nxtCell NF no c (by rw [hNFl']; exact hnidx c hc2))
          hb0' hb1' hb2' hbk' (by rw [hkEqFn k (by omega)]; omega)
          (by rw [hkEqFn k (by omega)]; omega)
          hnidx' hpidx' hbnd hc2 hprev hwalk' hwalkN'
          (by omega) (by omega) R2
          (by rw [hAf 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocR _ (by decide), hloc.get 89 (by decide) (by decide) (by decide) (by decide), hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL89, hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89)
          hR2A ks' (by simpa [hNFEq] using hfirst') hbit01_2 hRlen2 hcppF
          (by rw [hAr, hroR]; exact hroB)
      let sF := Classical.choose hEx
      have hExSpec := Classical.choose_spec hEx
      have hTail := hExSpec.1
      obtain ⟨hOF', hKF', hloc63', hloc32', hloc38', NF', PF', hNF', hPF'⟩ := hExSpec.2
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
          have hk1 : emitKN k = k + 1 := hkEqFn k (by omega)
          have hidx : emitKN k + m = k + (m + 1) := by rw [hk1]; omega
          have hcg : earOFoldAdv (nxtCell NF no) oo prev m b (emitKN k) OF =
              earOFoldAdv (nxtCell N no) oo prev m b (k + 1) OF := by
            rw [hk1]
            apply earOFoldAdv_congr (nxtCell N no) (nxtCell NF no)
            intro j hj
            rw [hNFEq]
            exact hfNF _ (hwalkNB j (by omega)) (hwalkB j (by omega))
          have hit : iterN (nxtCell NF no) m b = iterN (nxtCell N no) m b := by
            rw [hNFEq]; exact hitB m (by omega)
          have hf1 : nxtCell NF no (iterN (nxtCell N no) m b) = nxtCell N no (iterN (nxtCell N no) m b) := by
            rw [hNFEq]; exact hfNF _ (hwalkNB m (by omega)) (hwalkB m (by omega))
          have hf2 : nxtCell NF no (nxtCell N no (iterN (nxtCell N no) m b)) =
              nxtCell N no (nxtCell N no (iterN (nxtCell N no) m b)) := by
            rw [hNFEq]
            apply hfNF
            · have := hwalkN (m + 2) (by omega)
              rwa [iterN_succ, iterN_succ_left, hfb] at this
            · have := hwalk (m + 2) (by omega)
              rwa [iterN_succ, iterN_succ_left, hfb] at this
          have hsh : iterN (nxtCell N no) (m + 1) cur = iterN (nxtCell N no) m b := by
            rw [iterN_succ_left, hfb]
          have hfold : earOFoldAdv (nxtCell N no) oo prev (m + 1) cur k O =
              earOFoldAdv (nxtCell N no) oo prev m b (k + 1) OF := by
            simp only [earOFoldAdv, hfb]
            rfl
          rw [hfold, hsh]
          refine hOF'.trans (congrArg some ?_)
          rw [hcg, hit, hf1, hf2, hidx]), (by
          rw [show sF.mem kb = some (earKSplice KF ko (emitKN k) (m + 1)) from hKF']
          simp [KF, earKSplice_succ]), (by simpa [sF] using hloc63'), (by simpa [sF] using hloc32'), (by simpa [sF] using hloc38'), NF', PF', hNF', hPF'⟩

theorem ear_mem_loop_reach
    (m n : Nat) (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur b c rem : Nat) (g wind eps b68 : Nat)
    (p2b p2o : Nat) (P2 : Block)
    (hkm : m + 3 = rem)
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
    (h60 : s.locals 60 = some (.int IntTy.u32 0))
    (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 g)) (hg32 : g < 2 ^ 32) (hgle : g ≤ rem)
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hP2 : s.mem p2b = some P2)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hdegWalk : ∀ j < m, fle (dabsM (earRaw P2 p2o prev (iterN (nxtCell N no) j cur)
      (nxtCell N no (iterN (nxtCell N no) j cur)))) eps = true)
    (hn32 : n < 2 ^ 32)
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
    (hwalk : ∀ j ≤ m + 1, iterN (nxtCell N no) j cur ≠ prev)
    (hwalkN : ∀ j ≤ m + 1, iterN (nxtCell N no) j cur < n)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (rb ro : Nat) (R : Block)
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hR : s.mem rb = some R)
    (hneRO : rb ≠ ob) (hneRK : rb ≠ kb) (hneRN : rb ≠ nb) (hneRP : rb ≠ pb)
    (hneRP2 : rb ≠ p2b)
    (ks : Nat)
    (hfirst : FirstHit N no n (nxtCell N no b) prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hRlen : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (pp : Nat) (hppn : pp < n) (hcellPp : Cell P (po + prev * 4) 4 pp)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall blockedScanProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldAdv (nxtCell N no) oo prev m cur k O) oo (k + m)
        (iterN (nxtCell N no) m cur) (nxtCell N no (iterN (nxtCell N no) m cur))
        (nxtCell N no (nxtCell N no (iterN (nxtCell N no) m cur)))) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      sF.locals 63 = some (.int IntTy.u32 0) ∧
      (∃ v, sF.locals 32 = some (.int IntTy.u32 v)) ∧
      sF.locals 38 = some (.int IntTy.u32 0) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  exact ear_mem_loop_reach_clip m n s ob oo kb ko nb no pb po O K N P k prev cur b c rem g wind eps b68 p2b p2o P2 hkm h0 h1 h2 h3 h12 h13 h14 h15 h20 h21 h22 h60 h61 h62 hg32 hgle h63 h81 hP2 hp2idx hneOP2 hneKP2 hneNP2 hnePP2 (fun j hj => Or.inl (hdegWalk j hj)) hn32 h66 h67 h68 hO hK hN hP hload hcellA hcellB hb0 hb1 hb2 hbk hk hkIter hkEqFn hksum hnidx hpidx hcur hbnd hprev hwalk hwalkN hrem32 hremn hneOK hneON hneOP hneKN hneKP hneNP rb ro R h89 hR hneRO hneRK hneRN hneRP hneRP2 ks hfirst hbit01 hRlen pp hppn hcellPp hro

theorem ear_branch_final_k_cell (K : Block) (ko n : Nat) (hn2 : 2 ≤ n)
    (hbk : ko + 4 ≤ K.length)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0) :
    List.take 4 (List.drop ko (kFold K ko (n - 2))) = encodeLE 4 (n - 2) := by
  simpa using kFold_take K ko (n - 2) hbk hcnt

theorem earOFoldFrom_length (O : Block) (oo k prev cur next : Nat) (d : Nat)
    (hkpos : 1 ≤ k)
    (h : ∀ j, 1 ≤ j → j ≤ k + d - 1 →
      oo + emitI j * 4 + 4 ≤ O.length ∧
      oo + emitI1 j * 4 + 4 ≤ O.length ∧
      oo + emitI2 j * 4 + 4 ≤ O.length) :
    (earOFoldFrom O oo k prev cur next d).length = O.length := by
  induction d generalizing O k with
  | zero => rfl
  | succ d ih =>
      dsimp [earOFoldFrom]
      have hk := h k hkpos (by omega)
      have hstep : (earOFoldStep O oo k prev cur next).length = O.length := by
        dsimp [earOFoldStep]
        exact splice3_length O
          (oo + emitI k * 4) (oo + emitI1 k * 4) (oo + emitI2 k * 4)
          (encodeLE 4 prev) (encodeLE 4 cur) (encodeLE 4 next)
          (by simpa [encodeLE_length] using hk.1)
          (by simpa [encodeLE_length] using hk.2.1)
          (by simpa [encodeLE_length] using hk.2.2)
      simpa [hstep] using ih (earOFoldStep O oo k prev cur next) (k + 1) (by omega) (by
        intro j hj hjle
        rw [hstep]
        exact h j hj (by omega))

theorem earOFinal_length (O : Block) (oo k prev cur b c d : Nat) (hkpos : 1 ≤ k)
    (h : ∀ j, 1 ≤ j → j ≤ k + d →
      oo + emitI j * 4 + 4 ≤ O.length ∧
      oo + emitI1 j * 4 + 4 ≤ O.length ∧
      oo + emitI2 j * 4 + 4 ≤ O.length) :
    (earOFinal (earOFoldFrom O oo k prev cur b d) oo (k + d) cur b c).length = O.length := by
  have hlen := earOFoldFrom_length O oo k prev cur b d hkpos (by
    intro j hj hjle
    exact h j hj (by omega))
  dsimp [earOFinal]
  exact (splice3_length (earOFoldFrom O oo k prev cur b d)
    (oo + emitI (k + d) * 4) (oo + emitI1 (k + d) * 4) (oo + emitI2 (k + d) * 4)
    (encodeLE 4 cur) (encodeLE 4 b) (encodeLE 4 c)
    (by simpa [encodeLE_length, hlen] using (h (k + d) (by omega) (by omega)).1)
    (by simpa [encodeLE_length, hlen] using (h (k + d) (by omega) (by omega)).2.1)
    (by simpa [encodeLE_length, hlen] using (h (k + d) (by omega) (by omega)).2.2)).trans hlen




theorem earOFoldAdv_length (f : Nat → Nat) (oo prev : Nat) :
    ∀ (m cur k : Nat) (O : Block),
    (∀ j, k ≤ j → j < k + m →
      oo + emitI j * 4 + 4 ≤ O.length ∧
      oo + emitI1 j * 4 + 4 ≤ O.length ∧
      oo + emitI2 j * 4 + 4 ≤ O.length) →
    (earOFoldAdv f oo prev m cur k O).length = O.length := by
  intro m
  induction m with
  | zero => intro cur k O _; rfl
  | succ m ih =>
      intro cur k O h
      have hk := h k (Nat.le_refl k) (by omega)
      have hstep : (earOFoldStep O oo k prev cur (f cur)).length = O.length := by
        dsimp [earOFoldStep]
        exact splice3_length O
          (oo + emitI k * 4) (oo + emitI1 k * 4) (oo + emitI2 k * 4)
          (encodeLE 4 prev) (encodeLE 4 cur) (encodeLE 4 (f cur))
          (by simpa [encodeLE_length] using hk.1)
          (by simpa [encodeLE_length] using hk.2.1)
          (by simpa [encodeLE_length] using hk.2.2)
      simp only [earOFoldAdv]
      rw [ih (f cur) (k + 1) (earOFoldStep O oo k prev cur (f cur)) (by
        intro j hj hjle
        rw [hstep]
        exact h j (by omega) (by omega))]
      exact hstep

theorem earOFinalAdv_length (f : Nat → Nat) (O : Block) (oo prev cur k m : Nat)
    (h : ∀ j, k ≤ j → j ≤ k + m →
      oo + emitI j * 4 + 4 ≤ O.length ∧
      oo + emitI1 j * 4 + 4 ≤ O.length ∧
      oo + emitI2 j * 4 + 4 ≤ O.length) (x y z : Nat) :
    (earOFinal (earOFoldAdv f oo prev m cur k O) oo (k + m) x y z).length = O.length := by
  have hlen := earOFoldAdv_length f oo prev m cur k O (by
    intro j hj hjle
    exact h j hj (by omega))
  dsimp [earOFinal]
  exact (splice3_length (earOFoldAdv f oo prev m cur k O)
    (oo + emitI (k + m) * 4) (oo + emitI1 (k + m) * 4) (oo + emitI2 (k + m) * 4)
    (encodeLE 4 x) (encodeLE 4 y) (encodeLE 4 z)
    (by simpa [encodeLE_length, hlen] using (h (k + m) (by omega) (by omega)).1)
    (by simpa [encodeLE_length, hlen] using (h (k + m) (by omega) (by omega)).2.1)
    (by simpa [encodeLE_length, hlen] using (h (k + m) (by omega) (by omega)).2.2)).trans hlen

theorem ear_mem_loop_is_always_clip_model :
    Ear.clipCount (fun _ => true)
      ⟨#[], #[], #[], 0, 0, 0, 0, 0⟩ 0 = 0 := by
  rfl

end Obj.C0
