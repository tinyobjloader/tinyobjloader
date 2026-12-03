import Obj.C0.EarMemLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! One executed no-clip iteration: guard block, geometry block, no-clip
decision, then the no-clip body. The resulting state has `cur` advanced to the
stored next vertex, the following vertex loaded from `N`, and the guard
incremented, ready to re-enter the loop. -/

theorem ear_mem_iter_noclip (n : Nat) (s : State)
    (ob oo kb ko nb no pb po p2b p2o : Nat) (O K N P P2 : Block)
    (prev cur next d p_ rem g raw wind eps blocked deg convex clip : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h60 : s.locals 60 = some (.int IntTy.u32 0))
    (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hcellNext : Cell N (no + next * 4) 4 d)
    (hcellPrev : Cell P (po + next * 4) 4 p_)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hprev : prev < n) (hcur : cur < n) (hnext : next < n)
    (hgt : 3 < rem) (hg32 : g + 1 < 2 ^ 32)
    (hgle : g ≤ rem)
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclipEq : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip0 : clip = 0)
    (hrawEq : raw = earRaw P2 p2o prev cur next)
    (h89 : s.locals 89 = some (.int IntTy.u32 0))
    (hro : s.ro = false) :
    ∃ sD sGeo sD' sF,
      RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 5) sD ∧
      RunsCall earMemLoopProg sD (earMemLoopFunc.block 5) (.jump 1) sGeo ∧
      RunsCall earMemLoopProg sGeo (earMemLoopFunc.block 1) (.jump 4) sD' ∧
      RunsCall earMemLoopProg sD' (earMemLoopFunc.block 4) (.jump 0) sF ∧
      sF.locals 21 = some (.int IntTy.u32 next) ∧
      sF.locals 15 = some (.int IntTy.u32 next) ∧
      sF.locals 22 = some (.int IntTy.u32 d) ∧
      sF.locals 62 = some (.int IntTy.u32 (g + 1)) ∧
      sF.locals 12 = some (.int IntTy.u32 rem) ∧
      sF.locals 20 = some (.int IntTy.u32 p_) ∧
      sF.locals 0 = some (.ptr ob oo) ∧ sF.locals 1 = some (.ptr kb ko) ∧
      sF.locals 2 = some (.ptr nb no) ∧ sF.locals 3 = some (.ptr pb po) ∧
      sF.locals 13 = some (.int IntTy.u32 0) ∧ sF.locals 14 = some (.int IntTy.u32 0) ∧
      sF.locals 60 = some (.int IntTy.u32 0) ∧ sF.locals 61 = some (.int IntTy.u32 0) ∧
      sF.locals 63 = some (.int IntTy.u32 0) ∧
      sF.locals 66 = some (.f64 wind) ∧ sF.locals 67 = some (.f64 eps) ∧
      sF.locals 68 = some (.int IntTy.i32 blocked) ∧ sF.locals 81 = some (.ptr p2b p2o) ∧
      sF.mem ob = some O ∧ sF.mem kb = some K ∧ sF.mem pb = some P ∧
      Memory.load sF.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k) ∧
      sF.mem nb = some N ∧ sF.mem p2b = some P2 ∧ sF.ro = s.ro ∧
      sF.mem = s.mem ∧ sF.locals 89 = s.locals 89 := by
  obtain ⟨sD, hG, _, _, _, h63new, hlocG, hmD, hroD, h62G, h97G, h96G⟩ :=
    ear_mem_guard_continue_canon s rem g eps h12 hgt h62 h63 h67 hgle (by omega) hro
  obtain ⟨sGeo, hGeo, h65Geo, _, _, _, _, hmemGeo, hroGeo, hlocGeo⟩ :=
    ear_geometry_step sD ob oo kb ko nb no pb po p2b p2o O K N P P2
      prev cur next
      (pf64d P2 p2o (prev * 16)) (pf64d P2 p2o (prev * 16 + 8))
      (pf64d P2 p2o (cur * 16)) (pf64d P2 p2o (cur * 16 + 8))
      (pf64d P2 p2o (next * 16)) (pf64d P2 p2o (next * 16 + 8)) raw
      (by rw [hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0) (by rw [hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
      (by rw [hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2) (by rw [hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
      (by rw [hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20) (by rw [hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
      (by rw [hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22) (by rw [hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
      (by simpa [hmD] using hP2)
      (hp2idx prev hprev) (hp2idx cur hcur) (hp2idx next hnext)
      rfl rfl rfl rfl rfl rfl (by simpa [earRaw] using hrawEq)
      (by rw [hroD]; exact hro)
      (.int IntTy.u32 0) false (by rw [hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89) (by simp [Memory.truthy])
  obtain ⟨sD', hDisc, h38D, hlocD', hmemD', hroD'⟩ :=
    ear_mem_decision_step_noclip sGeo raw wind eps blocked deg convex clip
      h65Geo
      (by rw [hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
      (by rw [hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simpa using h63new)
          (by rw [hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
          (by rw [hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h97G)
      (by rw [hlocGeo 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68)
      hblocked hdeg hconv hclipEq hclip0 (by rw [hroGeo, hroD]; exact hro)
  obtain ⟨sN, hBody, h21N, h15N, h20N, h22N, h62N, hmemN, hroN, hlocN⟩ :=
    ear_mem_no_clip_step sD' nb no pb po N P cur next d p_ g
      (by simpa [hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h2)
      (by rw [hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
      (by rw [hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
      (by rw [hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
      (by rw [hlocD' 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h62G)
      (by simpa [hmemD', hmemGeo, hmD] using hN)
      (by simpa [hmemD', hmemGeo, hmD] using hP)
      hcellNext hcellPrev hg32
  refine ⟨sD, sGeo, sD', sN, hG, hGeo, hDisc, hBody, h21N, h15N, h22N, h62N, ?_, h20N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlocN 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  · rw [hlocN 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h0
  · rw [hlocN 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h1
  · rw [hlocN 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h2
  · rw [hlocN 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h3
  · rw [hlocN 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h13
  · rw [hlocN 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h14
  · rw [hlocN 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h97G]
  · rw [hlocN 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h61
  · rw [hlocN 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa using h63new
  · rw [hlocN 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h66
  · rw [hlocN 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h67
  · rw [hlocN 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h68
  · rw [hlocN 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h81
  · rw [hmemN, hmemD', hmemGeo, hmD]
    exact hO
  · rw [hmemN, hmemD', hmemGeo, hmD]
    exact hK
  · rw [hmemN, hmemD', hmemGeo, hmD]
    exact hP
  · rw [hmemN, hmemD', hmemGeo, hmD]
    exact hload
  · simpa [hmemN, hmemD', hmemGeo, hmD] using hN
  · simpa [hmemN, hmemD', hmemGeo, hmD] using hP2
  · simpa [hroN, hroD', hroGeo, hroD] using hro
  · rw [hmemN, hmemD', hmemGeo, hmD]
  · rw [hlocN 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hlocD' 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hlocGeo 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hlocG 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]


/-- A no-clip iteration followed by the clip-only fold. -/
theorem ear_mem_loop_with_noclip
    (m n : Nat) (s : State) (ob oo kb ko nb no pb po p2b p2o : Nat)
    (O K N P P2 : Block) (k prev cur next d p_ cc rem : Nat)
    (g raw wind eps blocked deg convex clip rawC degC convexC clipC : Nat)
    (hkm : m + 3 = rem) (hmpos : 0 < m)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h15 : s.locals 15 = some (.int IntTy.u32 cur))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h60 : s.locals 60 = some (.int IntTy.u32 0))
    (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hcellB : Cell N (no + next * 4) 4 d)
    (hcellD : Cell N (no + d * 4) 4 cc)
    (hcellP : Cell P (po + next * 4) 4 p_)
    (hp_n : p_ < n)
    (hposBp : no + next * 4 + 4 ≤ no + p_ * 4 ∨ no + p_ * 4 + 4 ≤ no + next * 4)
    (hposCp : no + d * 4 + 4 ≤ no + p_ * 4 ∨ no + p_ * 4 + 4 ≤ no + d * 4)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk : k ≤ n)
    (hkIter : ∀ j ≤ n - 1, emitKN j < 2 ^ 32)
    (hkEqFn : ∀ j ≤ n - 1, emitKN j = j + 1) (hksum : k + rem = n)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hcur : cur < n) (hnext : next < n) (hprev : prev < n) (hdn : d < n)
    (hposB : no + next * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + next * 4)
    (hposC : no + d * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + d * 4)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n) (hg32 : g + 1 < 2 ^ 32)
    (hg32' : g + 2 < 2 ^ 32) (hgle : g + 1 ≤ rem)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclipEq : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip0 : clip = 0)
    (hrawEq : raw = earRaw P2 p2o prev cur next)
    (hdegC : degC = if fle (dabsM rawC) eps then 1 else 0)
    (hconvC : convexC = if fgt' (fmulBits wind rawC) eps then 1 else 0)
    (hclipEqC : clipC = Nat.lor degC (Nat.land convexC (1 - blocked)))
    (hclip1C : clipC = 1)
    (hrawEqC : rawC = earRaw P2 p2o p_ next d)
    (h89 : s.locals 89 = some (.int IntTy.u32 0))
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earMemLoopProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldFrom O oo k p_ next d m) oo (k + m) next d cc) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  obtain ⟨sD, sGeo, sD', sN, hG, hGeo, hDisc, hBody, h21N, h15N, h22N, h62N,
    h12N, h20N, h0N, h1N, h2N, h3N, h13N, h14N, h60N, h61N, h63N,
    h66N, h67N, h68N, h81N, hON, hKN, hPN, hloadN, hNN, hP2N, hroN, hmemAllN, h89N⟩ :=
    ear_mem_iter_noclip n s ob oo kb ko nb no pb po p2b p2o O K N P P2
      prev cur next d p_ rem g raw wind eps blocked deg convex clip
      h0 h1 h2 h3 h12 h13 h14 h20 h21 h22 h60 h61 h62 h63 h66 h67 h68 h81
      hO hK hN hP hP2 hload hcellB hcellP hp2idx hprev hcur hnext
      (by omega) hg32 (by omega) hblocked hdeg hconv hclipEq hclip0 hrawEq h89 hro
  obtain ⟨sF, hTail, hOf, hKf, h63f, h32f, h38f, NF, PF, hNF, hPF⟩ :=
    ear_mem_loop m n sN ob oo kb ko nb no pb po O K N P
      k p_ next d cc rem (g + 1) rawC wind eps blocked degC convexC clipC
      p2b p2o P2 hkm h0N h1N h2N h3N h12N h13N h14N h15N h20N h21N h22N
      h60N h61N h62N hg32 hgle h63N h81N hP2N hp2idx hneOP2 hneKP2 hneNP2 hnePP2
      hrawEqC h66N h67N h68N hblocked hdegC hconvC hclipEqC hclip1C
      hON hKN hNN hPN hloadN hcellB hcellD hb0 hb1 hb2 hbk hk hkIter hkEqFn hksum
      hnidx hpidx hnext hdn hp_n hposBp hposCp (by omega) (by omega)
      hneOK hneON hneOP hneKN hneKP hneNP (by rw [h89N]; exact h89) (by rw [hroN]; exact hro)
  exact ⟨sF, BlockRunsCall.jump hG (BlockRunsCall.jump hGeo
    (BlockRunsCall.jump hDisc (BlockRunsCall.jump hBody hTail))), hOf, hKf, NF, PF, hNF, hPF⟩

end Obj.C0
