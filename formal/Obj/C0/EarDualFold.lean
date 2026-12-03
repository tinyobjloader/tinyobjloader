import Obj.C0.EarNoClipFold

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! A dual-outcome fold: the decision bit may be clip (1) or no-clip (0).
The output spec is parameterised by the final `(cur, next, next2)` triple,
which the no-clip case advances. -/

theorem ear_mem_loop_dual
    (m n : Nat) (s : State) (ob oo kb ko nb no pb po p2b p2o : Nat)
    (O K N P P2 : Block) (k prev cur b c next2 next3 p_ rem : Nat)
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
    (h22 : s.locals 22 = some (.int IntTy.u32 b))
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
    (hcellA : Cell N (no + cur * 4) 4 b)
    (hcellB : Cell N (no + b * 4) 4 c)
    (hcellNext : Cell N (no + b * 4) 4 next2)
    (hcellD : Cell N (no + next2 * 4) 4 next3)
    (hcellP : Cell P (po + b * 4) 4 p_)
    (hp_n : p_ < n)
    (hposBp : no + b * 4 + 4 ≤ no + p_ * 4 ∨ no + p_ * 4 + 4 ≤ no + b * 4)
    (hposCp : no + next2 * 4 + 4 ≤ no + p_ * 4 ∨ no + p_ * 4 + 4 ≤ no + next2 * 4)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk : k ≤ n)
    (hkIter : ∀ j ≤ n - 1, emitKN j < 2 ^ 32)
    (hkEqFn : ∀ j ≤ n - 1, emitKN j = j + 1) (hksum : k + rem = n)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hcur : cur < n) (hbnd : b < n) (hprev : prev < n)
    (hn2 : next2 < n) (hn3 : next3 < n)
    (hposA : no + cur * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cur * 4)
    (hposB : no + b * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + b * 4)
    (hposC : no + next2 * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + next2 * 4)
    (hrem32 : rem < 2 ^ 32) (hremn : rem ≤ n) (hg32 : g + 1 < 2 ^ 32)
    (hg32' : g + 2 < 2 ^ 32) (hgle : g + 1 ≤ rem)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hneOP2 : ob ≠ p2b) (hneKP2 : kb ≠ p2b) (hneNP2 : nb ≠ p2b) (hnePP2 : pb ≠ p2b)
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclipEq : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip01 : clip = 0 ∨ clip = 1)
    (hrawEq : raw = earRaw P2 p2o prev cur b)
    (hdegC : degC = if fle (dabsM rawC) eps then 1 else 0)
    (hconvC : convexC = if fgt' (fmulBits wind rawC) eps then 1 else 0)
    (hclipEqC : clipC = Nat.lor degC (Nat.land convexC (1 - blocked)))
    (hclip1C : clipC = 1)
    (hrawEqC : rawC = earRaw P2 p2o p_ b next2)
    (h89 : s.locals 89 = some (.int IntTy.u32 0))
    (hro : s.ro = false) :
    ∃ sF prevF curF bF cF, BlockRunsCall earMemLoopProg s earMemLoopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFinal (earOFoldFrom O oo k prevF curF bF m) oo (k + m) curF bF cF) ∧
      sF.mem kb = some (earKSplice K ko k (m + 1)) ∧
      (clip = 1 → curF = cur ∧ bF = b ∧ cF = c) ∧
      ∃ NF PF, sF.mem nb = some NF ∧ sF.mem pb = some PF := by
  rcases hclip01 with hclip0 | hclip1
  · obtain ⟨sF, hRun, hOf, hKf, NF, PF, hNF, hPF⟩ :=
      ear_mem_loop_with_noclip m n s ob oo kb ko nb no pb po p2b p2o O K N P P2
        k prev cur b next2 p_ next3 rem g raw wind eps blocked deg convex clip rawC degC convexC clipC
        hkm hmpos h0 h1 h2 h3 h12 h13 h14 h15 h20 h21 h22 h60 h61 h62 h63 h66 h67 h68 h81
        hO hK hN hP hP2 hload hcellNext hcellD hcellP hp_n hposBp hposCp hb0 hb1 hb2 hbk hk hkIter hkEqFn hksum
        hnidx hpidx hp2idx hcur hbnd hprev hn2 hposB hposC hrem32 hremn hg32 hg32' hgle
        hneOK hneON hneOP hneKN hneKP hneNP hneOP2 hneKP2 hneNP2 hnePP2
        hblocked hdeg hconv hclipEq hclip0 hrawEq hdegC hconvC hclipEqC hclip1C hrawEqC h89 hro
    exact ⟨sF, p_, b, next2, next3, hRun, hOf, hKf, (fun h => by omega), NF, PF, hNF, hPF⟩
  · obtain ⟨sF, hRun, hOf, hKf, h63f, h32f, h38f, NF, PF, hNF, hPF⟩ :=
      ear_mem_loop m n s ob oo kb ko nb no pb po O K N P
        k prev cur b c rem g raw wind eps blocked deg convex clip
        p2b p2o P2 hkm h0 h1 h2 h3 h12 h13 h14 h15 h20 h21 h22 h60 h61 h62 (by omega) (by omega) h63
        h81 hP2 hp2idx hneOP2 hneKP2 hneNP2 hnePP2 hrawEq h66 h67 h68
        hblocked hdeg hconv hclipEq hclip1 hO hK hN hP hload hcellA hcellB
        hb0 hb1 hb2 hbk hk hkIter hkEqFn hksum hnidx hpidx hcur hbnd hprev
        hposA hposB (by omega) (by omega) hneOK hneON hneOP hneKN hneKP hneNP h89 hro
    exact ⟨sF, prev, cur, b, c, hRun, hOf, hKf, (fun _ => ⟨rfl, rfl, rfl⟩), NF, PF, hNF, hPF⟩

end Obj.C0
