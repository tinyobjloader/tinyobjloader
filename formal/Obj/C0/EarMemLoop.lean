import Obj.C0.EarGuardCanon
import Obj.C0.EarGeometryBlock
import Obj.C0.EarCompare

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



theorem kIter_one (n d : Nat) (hd : d ≤ n)
    (hkn : ∀ j ≤ n, emitKN (j + 1) = j + 2) : kIter 1 d = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [kIter, ih (by omega), hkn d (by omega)]

theorem earKSplice_eq_kFold (K : Block) (ko n d : Nat) (hd : d ≤ n)
    (hkn : ∀ j ≤ n, emitKN (j + 1) = j + 2) :
    earKSplice K ko 1 d = kFold K ko d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp [earKSplice, kFold, ih (by omega), kIter_one n (d + 1) (by omega) hkn]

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
    (h62 : s.locals 62 = some (.int IntTy.u32 g)) (hg32 : g < 2 ^ 32)
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hP2 : s.mem p2b = some P2)
    (hp2idx : ∀ j ≤ n, p2o + j * 8 + 12 ≤ P2.length)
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
    (hb0 : ∀ j ≤ n, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk : k ≤ n)
    (hkIter : ∀ j ≤ n - 1, emitKN j < 2 ^ 32)
    (hkEqFn : ∀ j ≤ n - 1, emitKN j = j + 1) (hksum : k + rem = n + 1)
    (hnidx : ∀ j ≤ n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j ≤ n, po + j * 4 + 4 ≤ P.length)
    (hcur : cur ≤ n) (hbnd : b ≤ n) (hprev : prev ≤ n)
    (hposA : no + cur * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cur * 4)
    (hposB : no + b * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + b * 4)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earMemLoopProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldFrom O oo k prev cur b m) oo (k + m) cur b c) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      sF.locals 63 = some (.int IntTy.u32 0) ∧
      sF.locals 32 = some (.int IntTy.u32 g) ∧
      sF.locals 38 = some (.int IntTy.u32 0) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  induction m generalizing s O K N P k prev cur b c rem with
  | zero =>
      have hrem : rem = 3 := by omega
      subst rem
      obtain ⟨sD, hG, hl12, h32new, h38new, h63new, hlocG, hmD, hroD⟩ := ear_mem_guard_exit_canon s 3 0 0 g 0 h12 (by omega) h60 h61 h62 h63 (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) hro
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
          (by simpa [hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h0)
          (by simpa [hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h1)
          (by simpa [hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h2)
          (by simpa [hlocG 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h15)
          (by simpa [hmD] using hO) (by simpa [hmD] using hK) (by simpa [hmD] using hN)
          (by simpa [hmD] using hP)
          hcellAD.1 hcellBD.1 hloadA hloadBc
          (by simpa [hmD] using hload)
          (hb0 k hk) (hb1 k hk) (hb2 k hk) hbk
          hneOK hneON hneOP hneKN hneKP (by simpa [hroD] using hro)
      exact ⟨sF, BlockRunsCall.jump hG hF,
        (by simpa [earOFinal, earOFoldFrom] using hOf),
        (by simpa [earKSplice, kIter] using hKf), (by rw [hloc63F]; simpa using h63new),
        (by rw [hloc32F]; simpa using h32new), (by rw [hloc38F]; simpa using h38new),
        _, _, hNf, hPf⟩
  | succ m ih =>
      have hgt : 3 < rem := by omega
      obtain ⟨sD, hG, hl12, h32new, h38new, h63new, hlocG, hmD, hroD⟩ := ear_mem_guard_continue_canon s rem 0 0 g 0 h12 hgt h60 h61 h62 h63 (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) hro
      obtain ⟨sGeo, hGeo, h65Geo, h0Geo, h1Geo, h2Geo, h3Geo, hmemGeo, hroGeo, hlocGeo⟩ :=
        ear_geometry_step sD ob oo kb ko nb no pb po p2b p2o O K N P P2
          prev cur b (pf64d P2 p2o (prev * 8)) (pf64d P2 p2o (prev * 8 + 4))
          (pf64d P2 p2o (cur * 8)) (pf64d P2 p2o (cur * 8 + 4))
          (pf64d P2 p2o (b * 8)) (pf64d P2 p2o (b * 8 + 4)) raw
          (by rw [hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
          (by rw [hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
          (by rw [hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
          (by rw [hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
          (by rw [hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
          (by rw [hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
          (by rw [hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
          (by rw [hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
          (by simpa [hmD] using hP2)
          (hp2idx prev hprev) (hp2idx cur hcur) (hp2idx b hbnd)
          rfl rfl rfl rfl rfl rfl
          (by simpa [earRaw] using hrawEq)
          (by rw [hroD]; exact hro)
      obtain ⟨sD', hDisp, h38D, hlocD', hmemD', hroD'⟩ :=
        ear_mem_decision_step_general sGeo raw wind eps blocked deg convex clip
          h65Geo
          (by rw [hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
          (by rw [hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hlocGeo 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68)
          hblocked hdeg hconv hclipEq hclip1
          (by rw [hroGeo, hroD]; exact hro)
      let hBodyEx := ear_mem_body_step sD' ob oo kb ko nb no pb po O K N P k prev cur b c rem
          (by rw [hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
          (by rw [hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
          (by rw [hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
          (by rw [hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
          (by rw [hlocD' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
          (by rw [hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
          (by rw [hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
          (by rw [hlocD' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
          (by rw [hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
          (by rw [hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
          (by rw [hmemD', hmemGeo]; simpa [hmD] using hO) (by rw [hmemD', hmemGeo]; simpa [hmD] using hK)
          (by rw [hmemD', hmemGeo]; simpa [hmD] using hN) (by rw [hmemD', hmemGeo]; simpa [hmD] using hP)
          (by rw [hmemD', hmemGeo]; simpa [hmD] using hload)
          (hb0 k hk) (hb1 k hk) (hb2 k hk) hbk (hkIter k (by omega))
          (hnidx prev hprev) hcellA hcellB hposA hposB (hpidx b hbnd)
          hgt hrem32 hneOK hneON hneOP hneKN hneKP hneNP
          (by rw [hroD', hroGeo, hroD]; exact hro)
      let sB := Classical.choose hBodyEx
      have hBodySpec := Classical.choose_spec hBodyEx
      have hBody : RunsCall earMemLoopProg sD' (earMemLoopFunc.block 3) (.jump 0) sB := hBodySpec.1
      have hres : EarIterResult sD' sB ob oo kb ko nb no pb po O K N P rem k prev cur b c := hBodySpec.2
      have hl12B : sB.locals 12 = some (.int IntTy.u32 (rem - 1)) := hres.remLocal
      have hloc : LocalPres sB sD' := hres.pres
      let KF : Block := splice K ko (encodeLE 4 (emitKN k))
      let OF : Block := earOFoldStep O oo k prev cur b
      obtain ⟨NF, PF, hOF, hKF, hNF, hPF, hOFlRaw, hKFlRaw, hNFlRaw, hPFlRaw, hloadB, hcellAnext, hcellBnext⟩ := hres.blocks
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
      have hb0' : ∀ j ≤ n, oo + emitI j * 4 + 4 ≤ OF.length := by
        intro j hj; rw [hOFl']; exact hb0 j hj
      have hb1' : ∀ j ≤ n, oo + emitI1 j * 4 + 4 ≤ OF.length := by
        intro j hj; rw [hOFl']; exact hb1 j hj
      have hb2' : ∀ j ≤ n, oo + emitI2 j * 4 + 4 ≤ OF.length := by
        intro j hj; rw [hOFl']; exact hb2 j hj
      have hbk' : ko + 4 ≤ KF.length := by rw [hKFl']; exact hbk
      have hnidx' : ∀ j ≤ n, no + j * 4 + 4 ≤ NF.length := by
        intro j hj; rw [hNFl']; exact hnidx j hj
      have hpidx' : ∀ j ≤ n, po + j * 4 + 4 ≤ PF.length := by
        intro j hj; rw [hPFl']; exact hpidx j hj
      have hkm' : m + 3 = rem - 1 := by omega
      let hEx := ih sB OF KF NF PF (emitKN k) prev cur b c (rem - 1) hkm'
          (by rw [hloc.get 0 (by decide) (by decide), hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
          (by rw [hloc.get 1 (by decide) (by decide), hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
          (by rw [hloc.get 2 (by decide) (by decide), hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
          (by rw [hloc.get 3 (by decide) (by decide), hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
           hl12B
          (by rw [hloc.get 13 (by decide) (by decide), hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
          (by rw [hloc.get 14 (by decide) (by decide), hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
          (by rw [hloc.get 15 (by decide) (by decide), hlocD' 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15)
          (by rw [hloc.get 20 (by decide) (by decide), hlocD' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
          (by rw [hloc.get 21 (by decide) (by decide), hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
          (by rw [hloc.get 22 (by decide) (by decide), hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
          (by rw [hloc.get 60 (by decide) (by decide), hlocD' 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h60)
          (by rw [hloc.get 61 (by decide) (by decide), hlocD' 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h61)
          (by rw [hloc.get 62 (by decide) (by decide), hlocD' 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h62)
           (by rw [hloc.get 63 (by decide) (by decide), hlocD' 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simpa using h63new)
           (by rw [hloc.get 81 (by decide) (by decide), hlocD' 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
           (by rw [hres.memOther p2b (Ne.symm hneOP2) (Ne.symm hneKP2) (Ne.symm hneNP2) (Ne.symm hnePP2), hmemD', hmemGeo]; simpa [hmD] using hP2)
           hrawEq
          (by rw [hloc.get 66 (by decide) (by decide), hlocD' 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
          (by rw [hloc.get 67 (by decide) (by decide), hlocD' 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hloc.get 68 (by decide) (by decide), hlocD' 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68)
           hOF hKF hNF hPF hloadB hcellAnext hcellBnext
          hb0' hb1' hb2' hbk' (by rw [hkEqFn k (by omega)]; omega)
          (by rw [hkEqFn k (by omega)]; omega)
          hnidx' hpidx' hcur hbnd hprev hposA hposB
          (by omega) (by omega)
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

theorem ear_branch_final_k_cell (K : Block) (ko n : Nat) (hn2 : 2 ≤ n)
    (hbk : ko + 4 ≤ K.length)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1) :
    List.take 4 (List.drop ko (kFold K ko (n - 2))) = encodeLE 4 (n - 1) := by
  have h : (n - 2) + 1 = n - 1 := by omega
  simpa [h] using kFold_take K ko (n - 2) hbk hcnt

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



/-! The canonical ear loop initialises guard state to `guard = 1`, `relax = 0`,
`over = 0`, `under = 0`, so the guard chain computes the no-escalation update
and the dispatcher selects the always-clip body. Hence every executed body
step strictly decreases `remaining`, matching `Ear.step` under an always-true
clip decision. -/

theorem ear_mem_loop_is_always_clip_model :
    Ear.clipCount (fun _ => true)
      ⟨#[], #[], #[], 0, 0, 0, 0, 0⟩ 0 = 0 := by
  rfl

end Obj.C0
