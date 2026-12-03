import Obj.C0.Run2dRotNScan
import Obj.C0.Run2dWiredRot

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-- On the index ring (`nxt q = (q+1) % n`, `prv q = (q+n-1) % n`) the state after `r + 1`
rotations from vertex `c` is `(prev, cur) = ((c + r) % n, (c + r + 1) % n)`. -/
theorem rotEnd_index (n : Nat) (Nb Pb : Block) (no po : Nat) (hn : 0 < n)
    (hnxt : ∀ q, q < n → nxtCell Nb no q = (q + 1) % n)
    (hprv : ∀ q, q < n → nxtCell Pb po q = (q + n - 1) % n) :
    ∀ r prev c, c < n →
      rotEnd Nb Pb no po (r + 1) prev c = ((c + r) % n, (c + r + 1) % n) := by
  intro r
  induction r with
  | zero =>
      intro prev c hc
      have h1 := hnxt c hc
      have hlt : (c + 1) % n < n := Nat.mod_lt _ hn
      have h2 := hprv ((c + 1) % n) hlt
      have e : ((c + 1) % n + n - 1) % n = c := by
        have : (c + 1) % n + n - 1 = (c + 1) % n + (n - 1) := by omega
        rw [this, Nat.mod_add_mod]
        have : c + 1 + (n - 1) = c + n := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hc
      simp only [rotEnd, h1, h2, e, Nat.add_zero]
      rw [Nat.mod_eq_of_lt hc]
  | succ r ih =>
      intro prev c hc
      have h1 := hnxt c hc
      have hlt : (c + 1) % n < n := Nat.mod_lt _ hn
      have e0 : rotEnd Nb Pb no po (r + 1 + 1) prev c =
          rotEnd Nb Pb no po (r + 1) (nxtCell Pb po (nxtCell Nb no c)) (nxtCell Nb no c) := rfl
      rw [e0, h1, ih _ _ hlt]
      have e1 : ((c + 1) % n + r) % n = (c + (r + 1)) % n := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have e2 : ((c + 1) % n + r + 1) % n = (c + (r + 1) + 1) % n := by
        have : (c + 1) % n + r + 1 = (c + 1) % n + (r + 1) := by omega
        rw [this, Nat.mod_add_mod]; congr 1; omega
      rw [e1, e2]

/-- **Wired `run2d`, `r + 1` rotated ears then the clip fold.** As `run2d_wired_ear`, but the first
corner `(n-1, 0, 1)` is reflex/flat or blocked, so the ear at `cur = 0` is rotated past (not clipped),
then the ears of the fan from vertex `0` (`prev' = prv[1] = 0`) are clipped (`ClipCond`).

(original docstring: On the real index ring built by the C
initialisation (`nxt[i] = i+1 mod n`, `prv[i] = i-1 mod n`), when some vertex is reflex the entry does
*not* take the fan fast path: it enters the ear loop at `cur = 0`, `prev = n-1`, `next = 1`, and the
ear fold clips every ear along the fan from `n-1` (each ear degenerate, or convex with no vertex inside:
`ClipCond`).  The ear output is `earOutAdv` over the freshly built `nxt` block. -/
theorem run2d_wired_rotN (s : State) (n r : Nat)
    (ob oo kb ko nb no pb po p2b p2o rb ro flags mask : Nat) (O K N P P2 R : Block)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n)) (h3 : s.locals 3 = some (.int IntTy.u32 0))
    (h4 : s.locals 4 = some (.ptr nb no)) (h5 : s.locals 5 = some (.ptr pb po))
    (h6 : s.locals 6 = some (.ptr p2b p2o)) (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h13 : s.locals 13 = some (.int IntTy.u32 0)) (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h15 : s.locals 15 = some (.int IntTy.u32 0)) (h27 : s.locals 27 = some (.int IntTy.u32 0))
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (h60 : s.locals 60 = some (.int IntTy.u32 0)) (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 0)) (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h65 : s.locals 65 = some (.f64 0)) (h68 : s.locals 68 = some (.int IntTy.i32 0))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hN : s.mem nb = some N)
    (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2) (hR : s.mem rb = some R)
    (hflags : Nat.land flags mask = 0)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0) (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN j = j + 1)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hn5 : 5 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hreflex : ∃ i < n, fillBit P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) i = 1)
    (hrn : r + 1 < n)
    (hseq : RotSeq (ringFoldN N no n n) (ringFoldP P po n n)
      (fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n) P2 no po ro p2o n
      (run2dWind P2 p2o n) (run2dEps P2 p2o n) (n - 3) (r + 1) (n - 1) 0)
    (hclip : ∀ j < n - 3, ClipCond P2 p2o r ((r + 1 + j) % n) ((r + 1 + j + 1) % n) n
      (run2dWind P2 p2o n) (run2dEps P2 p2o n))
    (hd : ob ≠ kb ∧ nb ≠ pb ∧ ob ≠ nb ∧ ob ≠ pb ∧ kb ≠ nb ∧ kb ≠ pb ∧
      rb ≠ ob ∧ rb ≠ kb ∧ rb ≠ nb ∧ rb ≠ pb ∧ rb ≠ p2b ∧ nb ≠ p2b ∧ pb ≠ p2b ∧
      ob ≠ p2b ∧ kb ≠ p2b)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall run2dWiredProg s run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOutRN (nxtCell (ringFoldN N no n n) no) r (r + 1) O oo n) ∧
      sF.mem kb = some (kFold K ko (n - 2)) := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hd
  have hn32 : n < 2 ^ 32 := by
    have : (2 : Nat) ^ 31 < 2 ^ 32 := by decide
    omega
  have hnidx' : no + n * 4 ≤ N.length := by
    have := hnidx (n - 1) (by omega)
    have e : n * 4 = (n - 1) * 4 + 4 := by omega
    omega
  have hpidx' : po + n * 4 ≤ P.length := by
    have := hpidx (n - 1) (by omega)
    have e : n * 4 = (n - 1) * 4 + 4 := by omega
    omega
  have hcnt0 : fillCount P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n ≠ 0 := by
    obtain ⟨i, hi, hb⟩ := hreflex
    exact fillCount_pos_of_bit P2 p2o n _ _ n ⟨i, hi, hb⟩
  obtain ⟨t, hcont, htO, htK, htN, htP, htP2, htR, hlt, ht66, ht67, htro⟩ :=
    wired_prefix_ear s n ob oo kb ko nb no pb po p2b p2o rb ro flags mask O K N P P2 R
      h0 h1 h2 h4 h5 h6 h12 h31 h32 h89 hO hK hN hP hP2 hR hflags hcnt hbk hkn hb0 hb1 hb2
      hn5 hn31 hnidx' hpidx' (fun j hj => hp2 j (by omega)) (fun q hq => hRl q (by omega))
      hcnt0 ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13⟩ hro
  have hnpos : 0 < n := by omega
  have hltl : ∀ r, r ≠ 40 → r ≠ 33 → r ≠ 41 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 67 → r ≠ 73 →
      r ≠ 74 → r ≠ 75 → r ≠ 66 → r ≠ 109 → r ≠ 110 → r ≠ 111 → t.locals r = s.locals r := hlt
  -- ring facts on the fresh blocks
  have hcellN0 : Cell (ringFoldN N no n n) (no + 0 * 4) 4 1 := by
    have := ringFoldN_cell N no n hn32 hnpos n 0 hnpos hnidx'
    have e : (0 + 1) % n = 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rwa [e] at this
  have hcellN1 : Cell (ringFoldN N no n n) (no + 1 * 4) 4 2 := by
    have := ringFoldN_cell N no n hn32 hnpos n 1 (by omega) hnidx'
    have e : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
    rwa [e] at this
  have hcellP0 : Cell (ringFoldP P po n n) (po + 0 * 4) 4 (n - 1) := by
    have := ringFoldP_cell P po n hn32 hnpos n 0 hnpos hpidx'
    have e : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rwa [e] at this
  obtain ⟨hfp, hf0, hf1, hf2, hFirst, hwalk, hwalkN⟩ := ring_init_facts N P no po n hn5 hn32 hnidx' hpidx'
  -- block 7: load prev / next of cur = 0, reset 66/67, call the scan entry
  obtain ⟨tA, hrA, hA26, hAm, hAr, hAf⟩ :=
    idxLoad_u32_runs t 5 27 101 26 pb po 0 (n - 1) (ringFoldP P po n n)
      (by rw [hltl 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5)
      (by rw [hltl 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h27)
      htP hcellP0 (by decide)
  obtain ⟨tB, hrB, hB28, hBm, hBr, hBf⟩ :=
    idxLoad_u32_runs tA 4 27 102 28 nb no 0 1 (ringFoldN N no n n)
      (by rw [hAf 4 (by decide) (by decide), hltl 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4)
      (by rw [hAf 27 (by decide) (by decide), hltl 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h27)
      (by rw [hAm]; exact htN) hcellN0 (by decide)
  let tC : State := { tB with locals := tB.locals.upd 66 (.f64 0) }
  let tD : State := { tC with locals := tC.locals.upd 67 (.f64 0) }
  have hcC : StepCall run2dWiredProg tB (.const 66 (.f64 0)) .normal tC := StepCall.lift StepF.const
  have hcD : StepCall run2dWiredProg tC (.const 67 (.f64 0)) .normal tD := StepCall.lift StepF.const
  have hr : ∀ r, (r ≠ 26 ∧ r ≠ 28 ∧ r ≠ 66 ∧ r ≠ 67 ∧ r ≠ 101 ∧ r ≠ 102 ∧ r ≠ 40 ∧ r ≠ 33 ∧
      r ≠ 41 ∧ r ≠ 70 ∧ r ≠ 71 ∧ r ≠ 72 ∧ r ≠ 73 ∧ r ≠ 74 ∧ r ≠ 75 ∧ r ≠ 109 ∧ r ≠ 110 ∧
      r ≠ 111) → tD.locals r = s.locals r := by
    intro r ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩
    show tD.locals r = _
    simp only [tD, tC, Locals.upd, a3, a4, ite_false]
    rw [hBf r a6 a2, hAf r a5 a1]
    exact hltl r a7 a8 a9 a10 a11 a12 a4 a13 a14 a15 a3 a16 a17 a18
  have hD26 : tD.locals 26 = some (.int IntTy.u32 (n - 1)) := by
    show tC.locals.upd 67 (.f64 0) 26 = _
    simp [tC, Locals.upd]
    rw [hBf 26 (by decide) (by decide)]; exact hA26
  have hD28 : tD.locals 28 = some (.int IntTy.u32 1) := by
    simp [tD, tC, Locals.upd]; exact hB28
  have hD66 : tD.locals 66 = some (.f64 0) := by simp [tD, tC, Locals.upd]
  have hD67 : tD.locals 67 = some (.f64 0) := by simp [tD, Locals.upd]
  have hmemD : tD.mem = t.mem := by simp [tD, tC, hBm, hAm]
  have hroD : tD.ro = false := by simp [tD, tC, hBr, hAr, htro]
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n, .int IntTy.u32 0,
    .ptr nb no, .ptr pb po, .ptr p2b p2o, .int IntTy.u32 (n - 1), .int IntTy.u32 0,
    .int IntTy.u32 1, .int IntTy.u32 flags, .int IntTy.u32 mask, .int IntTy.u32 n,
    .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 0, .int IntTy.u32 0, .f64 0, .f64 0, .f64 0, .int IntTy.i32 0, .ptr rb ro]
  have hargs : readArgs tD.locals #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15,
      60, 61, 62, 63, 65, 66, 67, 68, 89] = some vs := by
    simp [readArgs, vs, hD26, hD28, hD66, hD67,
      hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), hr 4 (by decide),
      hr 5 (by decide), hr 6 (by decide), hr 27 (by decide), hr 31 (by decide), hr 32 (by decide),
      hr 12 (by decide), hr 13 (by decide), hr 14 (by decide), hr 15 (by decide),
      hr 60 (by decide), hr 61 (by decide), hr 62 (by decide), hr 63 (by decide),
      hr 65 (by decide), hr 68 (by decide), hr 89 (by decide),
      h0, h1, h2, h3, h4, h5, h6, h27, h31, h32, h12, h13, h14, h15, h60, h61, h62, h63, h65, h68, h89]
  let F : State := ⟨frameLocals run2dTopFuncScan.params vs, tD.mem, tD.ro⟩
  have hF : ∀ r, F.locals r = frameLocals run2dTopFuncScan.params vs r := fun r => rfl
  have f0 : F.locals 0 = some (.ptr ob oo) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f1 : F.locals 1 = some (.ptr kb ko) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f2 : F.locals 2 = some (.int IntTy.u32 n) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f3 : F.locals 3 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f4 : F.locals 4 = some (.ptr nb no) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f5 : F.locals 5 = some (.ptr pb po) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f6 : F.locals 6 = some (.ptr p2b p2o) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f26 : F.locals 26 = some (.int IntTy.u32 (n - 1)) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f27 : F.locals 27 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f28 : F.locals 28 = some (.int IntTy.u32 1) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f31 : F.locals 31 = some (.int IntTy.u32 flags) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f32 : F.locals 32 = some (.int IntTy.u32 mask) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f12 : F.locals 12 = some (.int IntTy.u32 n) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f13 : F.locals 13 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f14 : F.locals 14 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f15 : F.locals 15 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f60 : F.locals 60 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f61 : F.locals 61 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f62 : F.locals 62 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f63 : F.locals 63 = some (.int IntTy.u32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f65 : F.locals 65 = some (.f64 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f66 : F.locals 66 = some (.f64 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f67 : F.locals 67 = some (.f64 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f68 : F.locals 68 = some (.int IntTy.i32 0) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have f89 : F.locals 89 = some (.ptr rb ro) := by
    simp [F, vs, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have mO : F.mem ob = some O := by show tD.mem ob = _; rw [hmemD]; exact htO
  have mK : F.mem kb = some K := by show tD.mem kb = _; rw [hmemD]; exact htK
  have mN : F.mem nb = some (ringFoldN N no n n) := by show tD.mem nb = _; rw [hmemD]; exact htN
  have mP : F.mem pb = some (ringFoldP P po n n) := by show tD.mem pb = _; rw [hmemD]; exact htP
  have mP2 : F.mem p2b = some P2 := by show tD.mem p2b = _; rw [hmemD]; exact htP2
  have mR : F.mem rb = some (fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n) := by
    show tD.mem rb = _; rw [hmemD]; exact htR
  have hlenN : (ringFoldN N no n n).length = N.length := ringFoldN_length N no n n hnidx'
  have hlenP : (ringFoldP P po n n).length = P.length := ringFoldP_length P po n n hpidx'
  have hlenR : (fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n).length = R.length :=
    fillR_length R ro P2 p2o n _ _ (fun q hq => hRl q (by omega)) n (Nat.le_refl n)
  have hnxt : ∀ j, j < n → nxtCell (ringFoldN N no n n) no j = (j + 1) % n :=
    fun j hj => ringFold_nxtCell N no n hn32 hnpos hnidx' j hj
  have hit : ∀ j s0, s0 < n → iterN (nxtCell (ringFoldN N no n n) no) j s0 = (s0 + j) % n :=
    fun j s0 hs => ringFold_iterN N no n hn32 hnpos hnidx' j s0 hs
  have hlenN : (ringFoldN N no n n).length = N.length := ringFoldN_length N no n n hnidx'
  have hlenP : (ringFoldP P po n n).length = P.length := ringFoldP_length P po n n hpidx'
  have hlenR : (fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n).length = R.length :=
    fillR_length R ro P2 p2o n _ _ (fun q hq => hRl q (by omega)) n (Nat.le_refl n)
  have hprv : ∀ q, q < n → nxtCell (ringFoldP P po n n) po q = (q + n - 1) % n := by
    intro q hq
    exact nxtCell_eq_of_cell _ _ _ _ (ringFoldP_cell P po n hn32 hnpos n q hq hpidx')
  have hmod : ∀ x, x < 2 * n → (x < n ∧ x % n = x) ∨ (n ≤ x ∧ x % n = x - n) := by
    intro x hx
    by_cases h : x < n
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have : x % n = (x - n) % n := Nat.mod_eq_sub_mod (by omega)
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hend : rotEnd (ringFoldN N no n n) (ringFoldP P po n n) no po (r + 1) (n - 1) 0 = (r, r + 1) := by
    rw [rotEnd_index n _ _ no po hnpos hnxt hprv r (n - 1) 0 hnpos]
    simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega : r < n), Nat.mod_eq_of_lt (by omega : r + 1 < n)]
  have hN0 : nxtCell (ringFoldN N no n n) no 0 = 1 := hf0
  have hP2' : ∀ x, x < n → nxtCell (ringFoldN N no n n) no x < n := by
    intro x hx; rw [hnxt x hx]; exact Nat.mod_lt _ hnpos
  have hNN : nxtCell (ringFoldN N no n n) no (nxtCell (ringFoldN N no n n) no (r + 1)) = (r + 3) % n := by
    have e1 := hnxt (r + 1) hrn
    have e2 := hnxt ((r + 1 + 1) % n) (Nat.mod_lt _ hnpos)
    rw [e1, e2, Nat.mod_add_mod]
  let c : Run2dCtxRotN F n (r + 1) :=
    { ob := ob, oo := oo, kb := kb, ko := ko, O := O, K := K, flags := flags, mask := mask,
      h0 := f0, h1 := f1, h2 := f2, h12 := f12, h15 := f15, h31 := f31, h32 := f32,
      hO := mO, hK := mK, hcnt := hcnt, hbk := hbk, hkn := hkn, hb0 := hb0, hb1 := hb1, hb2 := hb2,
      hn3 := by omega, hn32 := hn32, hne := hd1, hro := hroD,
      nb := nb, no := no, pb := pb, po := po,
      N := ringFoldN N no n n, P := ringFoldP P po n n, prev := n - 1, d := 1,
      h3 := f3, h4 := f4, h5 := f5, h13 := f13, h14 := f14, h26 := f26, h27 := f27, h28 := f28,
      h60 := f60, h61 := f61, h62 := f62, h63 := f63, h65 := f65, h66 := f66, h67 := f67, h68 := f68,
      p2b := p2b, p2o := p2o, P2 := P2, h6 := f6, hP2 := mP2, hp2idx := hp2,
      hneOP2 := hd14, hneKP2 := hd15, hneNP2 := hd12, hnePP2 := hd13,
      hmpos := by omega, hN := mN, hP := mP,
      hnidx := fun j hj => by rw [hlenN]; exact hnidx j hj,
      hpidx := fun j hj => by rw [hlenP]; exact hpidx j hj,
      hprevn := by omega,
      hneON := hd3, hneOP := hd4, hneKN := hd5, hneKP := hd6, hneNP := hd2,
      rb := rb, ro := ro,
      R := fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n,
      h89 := f89, hR := mR,
      hneRO := hd7, hneRK := hd8, hneRN := hd9, hneRP := hd10, hneRP2 := hd11,
      ks := n - 3, ks2 := n - 3, pR := r, cR := r + 1,
      hbit01 := fun q => Nat.mod_two_eq_zero_or_one _,
      hRlen := fun q hq => by rw [hlenR]; exact hRl q hq,
      hseq := hseq, hend := hend, hdEq := hN0, hr32 := by omega, hrn := by omega,
      hcR := hrn, hbR := hP2' _ hrn, hpR := by omega,
      hdn2 := hP2' _ (hP2' _ hrn),
      hppn := by rw [hprv r (by omega)]; exact Nat.mod_lt _ hnpos,
      hwalkR := by
        intro j hj
        rw [hit j (r + 1) hrn]
        rcases hmod (r + 1 + j) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega,
      hwalkNR := by
        intro j hj
        rw [hit j (r + 1) hrn]
        exact Nat.mod_lt _ hnpos,
      hfirstR := by
        rw [hNN]
        have hs : (r + 3) % n < n := Nat.mod_lt _ hnpos
        refine ⟨?_, ?_, ?_⟩
        · rw [hit (n - 3) _ hs]
          rcases hmod (r + 3) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2]
            rcases hmod (r + 3 + (n - 3)) (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
          · rw [h2]
            rcases hmod (r + 3 - n + (n - 3)) (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
        · intro j hj
          rw [hit j _ hs]
          rcases hmod (r + 3) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2]
            rcases hmod (r + 3 + j) (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
          · rw [h2]
            rcases hmod (r + 3 - n + j) (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
        · intro j hj
          rw [hit j _ hs]
          exact Nat.mod_lt _ hnpos,
      hclipR := by
        intro j hj
        show ClipCond P2 p2o r (iterN (nxtCell (ringFoldN N no n n) no) j (r + 1))
          (nxtCell (ringFoldN N no n n) no (iterN (nxtCell (ringFoldN N no n n) no) j (r + 1))) n
          (run2dWind P2 p2o n) (run2dEps P2 p2o n)
        rw [hit j (r + 1) hrn, hnxt _ (Nat.mod_lt _ hnpos), Nat.mod_add_mod]
        exact hclip j hj }
  obtain ⟨sFc, b, hrun, _, _, hear, _, _, _, _, _, _, hflagb⟩ := run2d_refines_rotN_reach F n (r + 1) c
  have hb2 : b = 2 := hflagb hflags
  subst hb2
  have hcall : StepCall run2dWiredProg tD
      (.call none fid_run2dTopScan #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15,
        60, 61, 62, 63, 65, 66, 67, 68, 89]) .normal { tD with mem := sFc.mem } :=
    StepCall.callNone (p := run2dWiredProg) (f := fid_run2dTopScan)
      (args := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89])
      (vs := vs) (fn := run2dTopFuncScan) (v := none) (s' := sFc) hargs
      (getFunc_scan_wired fid_run2dTop_scan_correct) rfl (blockRunsCall_scan_to_wired hrun)
  have hret : StepCall run2dWiredProg { tD with mem := sFc.mem } (.ret none) (.ret none)
      { tD with mem := sFc.mem } := StepCall.lift StepF.retNone
  have hA4 : RunsCall run2dWiredProg t
      [Instr.index 101 5 27 4, Instr.load 26 (.int IntTy.u32) 101,
       Instr.index 102 4 27 4, Instr.load 28 (.int IntTy.u32) 102] .normal tB :=
    RunsCall.append_normal (runsCall_earMem_to_wired hrA) (runsCall_earMem_to_wired hrB)
  have hblk7 : RunsCall run2dWiredProg t (run2dWiredFunc.block 7) (.ret none) { tD with mem := sFc.mem } := by
    show RunsCall run2dWiredProg t wiredEarBlock _ _
    unfold wiredEarBlock
    exact RunsCall.append_normal hA4 (RunsCall.step hcC (RunsCall.step hcD
      (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp)))))
  have hh := hear rfl
  exact ⟨{ tD with mem := sFc.mem }, hcont _ _ (BlockRunsCall.ret hblk7), hh.1, hh.2⟩

end Obj.C0
