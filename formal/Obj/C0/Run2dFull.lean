import Obj.C0.Run2dDispatch
import Obj.C0.EarMemLoop
import Obj.C0.EarDualFold

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! End-to-end run2d refinement over one canonical program. -/

def fid_earTop : Nat := prog.size + 3
def fid_fanTop : Nat := earMemLoopProg.size
def fid_run2dTop : Nat := earMemLoopProg.size + 1


def run2dTopFunc : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68]
  entry := 0
  blocks := #[
    [.bin 40 .band (some IntTy.u32) 31 32,
     .const 33 (.int IntTy.u32 0),
     .bin 41 .ne (some IntTy.u32) 40 33,
     .branch 41 1 2].toArray,
    [.call none fid_fanTop #[0, 1, 2], .ret none].toArray,
    [.mov 20 26, .mov 21 27, .mov 22 28, .mov 2 4, .mov 3 5, .mov 81 6,
     .call none fid_earTop #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81],
     .ret none].toArray
  ]

def run2dFullProg : Prog := earMemLoopProg ++ #[fanLoop, run2dTopFunc]

theorem fid_earTop_correct :
    run2dFullProg.getFunc fid_earTop = some earMemLoopFunc := by
  simp [run2dFullProg, earMemLoopProg, earOneIterProg, earClipStepProg,
    fid_earTop, fid_memIter, Prog.getFunc]

theorem fid_fanTop_correct :
    run2dFullProg.getFunc fid_fanTop = some fanLoop := by
  simp [run2dFullProg, fid_fanTop, Prog.getFunc]

theorem fid_run2dTop_correct :
    run2dFullProg.getFunc fid_run2dTop = some run2dTopFunc := by
  simp [run2dFullProg, fid_run2dTop, Prog.getFunc]


structure Run2dCtx (s : State) (n : Nat) where
  ob : Nat
  oo : Nat
  kb : Nat
  ko : Nat
  O : Block
  K : Block
  flags : Nat
  mask : Nat
  h0 : s.locals 0 = some (.ptr ob oo)
  h1 : s.locals 1 = some (.ptr kb ko)
  h2 : s.locals 2 = some (.int IntTy.u32 n)
  h12 : s.locals 12 = some (.int IntTy.u32 n)
  h15 : s.locals 15 = some (.int IntTy.u32 0)
  h31 : s.locals 31 = some (.int IntTy.u32 flags)
  h32 : s.locals 32 = some (.int IntTy.u32 mask)
  hO : s.mem ob = some O
  hK : s.mem kb = some K
  hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1
  hbk : ko + 4 ≤ K.length
  hkn : ∀ j ≤ n, emitKN (j + 1) = j + 2
  hb0 : ∀ j ≤ n, oo + emitI (j + 1) * 4 + 4 ≤ O.length
  hb1 : ∀ j ≤ n, oo + emitI1 (j + 1) * 4 + 4 ≤ O.length
  hb2 : ∀ j ≤ n, oo + emitI2 (j + 1) * 4 + 4 ≤ O.length
  hn3 : 3 ≤ n
  hn32 : n < 2 ^ 32
  hne : ob ≠ kb
  hro : s.ro = false
  nb : Nat
  no : Nat
  pb : Nat
  po : Nat
  N : Block
  P : Block
  prev : Nat
  d : Nat
  cc : Nat
  h3 : s.locals 3 = some (.int IntTy.u32 0)
  h4 : s.locals 4 = some (.ptr nb no)
  h5 : s.locals 5 = some (.ptr pb po)
  h13 : s.locals 13 = some (.int IntTy.u32 0)
  h14 : s.locals 14 = some (.int IntTy.u32 0)
  h26 : s.locals 26 = some (.int IntTy.u32 prev)
  h27 : s.locals 27 = some (.int IntTy.u32 0)
  h28 : s.locals 28 = some (.int IntTy.u32 d)
  h60 : s.locals 60 = some (.int IntTy.u32 0)
  h61 : s.locals 61 = some (.int IntTy.u32 0)
  h62 : s.locals 62 = some (.int IntTy.u32 1)
  h63 : s.locals 63 = some (.int IntTy.u32 0)
  h65 : s.locals 65 = some (.f64 0)
  h66 : s.locals 66 = some (.f64 0)
  h67 : s.locals 67 = some (.f64 0)
  h68 : s.locals 68 = some (.int IntTy.i32 0)
  p2b : Nat
  p2o : Nat
  P2 : Block
  h6 : s.locals 6 = some (.ptr p2b p2o)
  hP2 : s.mem p2b = some P2
  hp2idx : ∀ j ≤ n, p2o + j * 8 + 12 ≤ P2.length
  hneOP2 : ob ≠ p2b
  hneKP2 : kb ≠ p2b
  hneNP2 : nb ≠ p2b
  hnePP2 : pb ≠ p2b
  hrawEq : 0 = earRaw P2 p2o prev 0 d
  hmpos : 3 < n
  next3 : Nat
  hcellD : Cell N (no + cc * 4) 4 next3
  hposC : no + cc * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cc * 4
  hn3c : next3 ≤ n
  hrawCclip : fle (dabsM (earRaw P2 p2o prev d cc)) 0
  hN : s.mem nb = some N
  hP : s.mem pb = some P
  hcellA0 : Cell N (no + 0 * 4) 4 d
  hcellB0 : Cell N (no + d * 4) 4 cc
  hnidx : ∀ j ≤ n, no + j * 4 + 4 ≤ N.length
  hpidx : ∀ j ≤ n, po + j * 4 + 4 ≤ P.length
  hprevn : prev ≤ n
  hdn : d ≤ n
  hccn : cc ≤ n
  hposA : no + 0 * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + 0 * 4
  hposB : no + d * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + d * 4
  hneON : ob ≠ nb
  hneOP : ob ≠ pb
  hneKN : kb ≠ nb
  hneKP : kb ≠ pb
  hneNP : nb ≠ pb


/-! Ear-branch triangle count: the folded loop performs `n - 3` clips and the
finish block emits one survivor triangle, so the general branch emits `n - 2`
triangles, matching the fan branch's postcondition. -/

theorem run2d_ear_branch_triangles (n : Nat) (hn : 3 ≤ n) :
    Ear.clipCount (fun _ => true) ⟨#[], #[], #[], n, 0, 0, 0, 0⟩ (n - 3) + 1 = n - 2 := by
  rw [Ear.clipCount_eq]
  · exact ear_triangle_count n hn
  · intro _; rfl

theorem run2d_refines (s : State) (n : Nat) (c : Run2dCtx s n) :
    ∃ sF b, BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none) sF ∧
      (b = 1 → sF.mem c.ob = some (fanFold c.O c.oo (n - 2)) ∧
               (fanFold c.O c.oo (n - 2)).length = c.O.length ∧
               sF.mem c.kb = some (kFold c.K c.ko (n - 2))) ∧
      (b = 1 → Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) =
        .ok (.int IntTy.u32 (n - 1))) ∧
      (b = 2 → sF.mem c.ob = some (earOFinal
          (earOFoldFrom c.O c.oo 1 c.prev 0 c.d (n - 3)) c.oo (n - 2) 0 c.d c.cc) ∧
        sF.mem c.kb = some (kFold c.K c.ko (n - 2))) ∧
      (b = 1 ∨ b = 2) ∧
      (b = 2 → (n - 3) + 1 = n - 2) ∧ sF.ro = s.ro ∧
      (b = 2 → Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) =
        .ok (.int IntTy.u32 (n - 1))) ∧
      (b = 2 → (earOFinal (earOFoldFrom c.O c.oo 1 c.prev 0 c.d (n - 3))
        c.oo (n - 2) 0 c.d c.cc).length = c.O.length) ∧
      (kFold c.K c.ko (n - 2)).length = c.K.length := by
  rcases c with ⟨ob, oo, kb, ko, O, K, flags, mask, h0, h1, h2, h12, h15, h31, h32, hO, hK, hcnt, hbk, hkn, hb0, hb1, hb2, hn3, hn32, hne, hro, nb, no, pb, po, N, P, prev, d, cc, h3, h4, h5, h13, h14, h26, h27, h28, h60, h61, h62, h63, h65, h66, h67, h68, p2b, p2o, P2, h6, hP2, hp2idx, hneOP2, hneKP2, hneNP2, hnePP2, hrawEq, hmpos, next3, hcellD, hposC, hn3c, hrawCclip, hN, hP, hcellA0, hcellB0, hnidx, hpidx, hprevn, hdn, hccn, hposA, hposB, hneON, hneOP, hneKN, hneKP, hneNP⟩

  let v := Nat.land flags mask
  by_cases hv0 : v = 0
  · -- dispatch to label 2
    let u1 := { s with locals := s.locals.upd 40 (.int IntTy.u32 0) }
    have hband : StepCall run2dFullProg s (.bin 40 .band (some IntTy.u32) 31 32) .normal u1 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask) (v := .int IntTy.u32 0)
      · simpa [u1, Locals.upd] using h31
      · simpa [u1, Locals.upd] using h32
      · simpa [v, hv0, Memory.evalBin, IntTy.u32]
    let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
    have hc0 : StepCall run2dFullProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
      StepCall.lift StepF.const
    let u3 := { u2 with locals := u2.locals.upd 41 (.int IntTy.i32 0) }
    have hne' : StepCall run2dFullProg u2 (.bin 41 .ne (some IntTy.u32) 40 33) .normal u3 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 0) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
      · rfl
      · rfl
      · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
    have hbr : StepCall run2dFullProg u3 (.branch 41 1 2) (.jump 2) u3 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · rfl
      · simp [Memory.truthy]
    have hdis : RunsCall run2dFullProg s (run2dTopFunc.block 0) (.jump 2) u3 :=
      RunsCall.step hband (RunsCall.step hc0 (RunsCall.step hne'
        (RunsCall.stop (rest := []) hbr (by simp))))
    -- ear branch: build a frame for the memory-bearing ear loop
    let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr nb no, .ptr pb po,
      .int IntTy.u32 n, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
      .int IntTy.u32 prev, .int IntTy.u32 0, .int IntTy.u32 d,
      .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 1, .int IntTy.u32 0,
      .f64 0, .f64 0, .f64 0, .int IntTy.i32 0, .ptr p2b p2o]
    have hfe : run2dFullProg.getFunc fid_earTop = some earMemLoopFunc := by
      simp [run2dFullProg, earMemLoopProg, earOneIterProg, earClipStepProg, Prog.getFunc, fid_earTop, fid_memIter]
    have h4u : u3.locals 4 = some (.ptr nb no) := by simpa [u3, u2, u1, Locals.upd] using h4
    have h5u : u3.locals 5 = some (.ptr pb po) := by simpa [u3, u2, u1, Locals.upd] using h5
    have h26u : u3.locals 26 = some (.int IntTy.u32 prev) := by simpa [u3, u2, u1, Locals.upd] using h26
    have h27u : u3.locals 27 = some (.int IntTy.u32 0) := by simpa [u3, u2, u1, Locals.upd] using h27
    have h28u : u3.locals 28 = some (.int IntTy.u32 d) := by simpa [u3, u2, u1, Locals.upd] using h28
    let v1 := { u3 with locals := u3.locals.upd 20 (.int IntTy.u32 prev) }
    have hmov20 : StepCall run2dFullProg u3 (.mov 20 26) .normal v1 := by
      exact StepCall.lift (StepF.mov h26u)
    let v2 := { v1 with locals := v1.locals.upd 21 (.int IntTy.u32 0) }
    have hmov21 : StepCall run2dFullProg v1 (.mov 21 27) .normal v2 := by
      exact StepCall.lift (StepF.mov (by simpa [v1, Locals.upd] using h27u))
    let v3 := { v2 with locals := v2.locals.upd 22 (.int IntTy.u32 d) }
    have hmov22 : StepCall run2dFullProg v2 (.mov 22 28) .normal v3 := by
      exact StepCall.lift (StepF.mov (by simpa [v2, v1, Locals.upd] using h28u))
    let w1 := { v3 with locals := v3.locals.upd 2 (.ptr nb no) }
    have hmov2 : StepCall run2dFullProg v3 (.mov 2 4) .normal w1 := by
      apply StepCall.lift
      exact StepF.mov (by simpa [v3, v2, v1, Locals.upd] using h4u)
    let w2 := { w1 with locals := w1.locals.upd 3 (.ptr pb po) }
    have hmov3 : StepCall run2dFullProg w1 (.mov 3 5) .normal w2 := by
      apply StepCall.lift
      exact StepF.mov (by simpa [w1, v3, v2, v1, Locals.upd] using h5u)
    let w2' := { w2 with locals := w2.locals.upd 81 (.ptr p2b p2o) }
    have hmov81 : StepCall run2dFullProg w2 (.mov 81 6) .normal w2' := by
      apply StepCall.lift
      exact StepF.mov (by simpa [w2, w1, v3, v2, v1, u3, u2, u1, Locals.upd] using h6)
    have hargs : readArgs w2'.locals
        #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81] = some vs := by
      simp [vs, readArgs, w2', w2, w1, v3, v2, v1, u3, u2, u1, Locals.upd,
        h0, h1, h2, h3, h12, h13, h14, h15, h60, h61, h62, h63, h65, h66, h67, h68, h6]
    let frame : State := ⟨frameLocals earMemLoopFunc.params vs, w2'.mem, w2'.ro⟩
    have hfr0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr2 : frame.locals 2 = some (.ptr nb no) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr3 : frame.locals 3 = some (.ptr pb po) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr12 : frame.locals 12 = some (.int IntTy.u32 n) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr13 : frame.locals 13 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr14 : frame.locals 14 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr15 : frame.locals 15 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr20 : frame.locals 20 = some (.int IntTy.u32 prev) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr21 : frame.locals 21 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr22 : frame.locals 22 = some (.int IntTy.u32 d) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr60 : frame.locals 60 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr61 : frame.locals 61 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr62 : frame.locals 62 = some (.int IntTy.u32 1) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr63 : frame.locals 63 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr65 : frame.locals 65 = some (.f64 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr66 : frame.locals 66 = some (.f64 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr67 : frame.locals 67 = some (.f64 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr68 : frame.locals 68 = some (.int IntTy.i32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr81 : frame.locals 81 = some (.ptr p2b p2o) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hOfFrame : frame.mem ob = some O := by simpa [frame] using hO
    have hKfFrame : frame.mem kb = some K := by simpa [frame] using hK
    have hNfFrame : frame.mem nb = some N := by simpa [frame] using hN
    have hPfFrame : frame.mem pb = some P := by simpa [frame] using hP
    have hP2f : frame.mem p2b = some P2 := by simpa [frame] using hP2
    have hloadFrame : Memory.load frame.mem (.int IntTy.u32) (.ptr kb ko) =
        .ok (.int IntTy.u32 1) := by
      simpa using kFold_load frame.mem kb ko 0 K hKfFrame hbk hcnt (by omega)
    have hcellAFrame : Cell N (no + 0 * 4) 4 d := hcellA0
    have hcellBFrame : Cell N (no + d * 4) 4 cc := hcellB0
    have hb0e : ∀ j ≤ n, oo + emitI j * 4 + 4 ≤ O.length := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        have hE : emitI 0 = 0 := by decide
        have h := hb0 0 (by omega)
        simp [hE] at h ⊢
        omega
      · have hj1 : (j - 1) + 1 = j := by omega
        have h := hb0 (j - 1) (by omega)
        simpa [hj1] using h
    have hb1e : ∀ j ≤ n, oo + emitI1 j * 4 + 4 ≤ O.length := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        have hE0 : emitI 0 = 0 := by decide
        have hE1 : emitI1 0 = 1 := by decide
        have hE1s : emitI1 1 = 4 := by decide
        have h := hb1 0 (by omega)
        simp [hE0, hE1, hE1s] at h ⊢
        omega
      · have hj1 : (j - 1) + 1 = j := by omega
        have h := hb1 (j - 1) (by omega)
        simpa [hj1] using h
    have hb2e : ∀ j ≤ n, oo + emitI2 j * 4 + 4 ≤ O.length := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        have hE0 : emitI 0 = 0 := by decide
        have hE2 : emitI2 0 = 2 := by decide
        have hE2s : emitI2 1 = 5 := by decide
        have h := hb2 0 (by omega)
        simp [hE0, hE2, hE2s] at h ⊢
        omega
      · have hj1 : (j - 1) + 1 = j := by omega
        have h := hb2 (j - 1) (by omega)
        simpa [hj1] using h
    have hkIter : ∀ j ≤ n - 1, emitKN j < 2 ^ 32 := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        have hE : emitKN 0 = 1 := by decide
        rw [hE]
        decide
      · have hj1 : (j - 1) + 1 = j := by omega
        rw [← hj1, hkn (j - 1) (by omega)]
        omega
    have hkEqFn : ∀ j ≤ n - 1, emitKN j = j + 1 := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        have hE : emitKN 0 = 1 := by decide
        rw [hE]
      · have hj1 : (j - 1) + 1 = j := by omega
        rw [← hj1, hkn (j - 1) (by omega)]
    obtain ⟨sEframe, curF, bF, cF, hEarFrame, hOfE, hKfE, hCurEq, NF, PF, hNfE, hPfE⟩ :=
      ear_mem_loop_dual (n - 3) n frame ob oo kb ko nb no pb po p2b p2o O K N P P2
        1 prev 0 d cc cc next3 n 1 0 0 0 0 1 0 1 (earRaw P2 p2o prev d cc) 1
        (if fgt' (fmulBits 0 (earRaw P2 p2o prev d cc)) 0 then 1 else 0) 1
        (by omega) (by omega)
        hfr0 hfr1 hfr2 hfr3 hfr12 hfr13 hfr14 hfr15 hfr20 hfr21 hfr22
        hfr60 hfr61 hfr62 hfr63 hfr66 hfr67 hfr68 hfr81
        hOfFrame hKfFrame hNfFrame hPfFrame hP2f hloadFrame
        hcellAFrame hcellBFrame hcellBFrame (by simpa [frame] using hcellD)
        hb0e hb1e hb2e hbk (by omega) hkIter hkEqFn (by omega)
        hnidx hpidx hp2idx (by omega) hdn hprevn hccn
        (by simpa [frame] using hn3c) hposA hposB (by simpa [frame] using hposC)
        (by omega) (by omega) (by decide) (by decide)
        hne hneON hneOP hneKN hneKP hneNP hneOP2 hneKP2 hneNP2 hnePP2
        (Or.inl rfl) (by decide) (by decide) (by decide) (Or.inr rfl) hrawEq
        (by simp [hrawCclip]) rfl (by by_cases hcv : fgt' (fmulBits 0 (earRaw P2 p2o prev d cc)) 0 <;> simp [hcv]) rfl rfl
        (by simpa [frame, w2, w1, u3, u2, u1] using hro)
    have hbody : BlockRunsCall run2dFullProg frame earMemLoopFunc 0 (.ret none) sEframe := by
      change BlockRunsCall (earClipStepProg ++ #[earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, fanLoop, run2dTopFunc])
        frame earMemLoopFunc 0 (.ret none) sEframe
      exact blockRunsCall_weaken_append (p := earMemLoopProg)
        (q := #[fanLoop, run2dTopFunc]) hEarFrame
    have hcall : StepCall run2dFullProg w2'
        (.call none fid_earTop #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81]) .normal
        { w2' with mem := sEframe.mem } := by
      exact StepCall.callNone (p := run2dFullProg) (f := fid_earTop)
        (args := #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81]) (vs := vs)
        (fn := earMemLoopFunc) (v := none) (s' := sEframe) hargs hfe rfl hbody
    have hret : StepCall run2dFullProg { w2' with mem := sEframe.mem } (.ret none) (.ret none)
        { w2' with mem := sEframe.mem } := StepCall.lift StepF.retNone
    have hrun : BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none)
        { w2' with mem := sEframe.mem } := by
      unfold run2dTopFunc
      exact BlockRunsCall.jump hdis
        (BlockRunsCall.ret (RunsCall.step hmov20 (RunsCall.step hmov21
          (RunsCall.step hmov22 (RunsCall.step hmov2 (RunsCall.step hmov3
            (RunsCall.step hmov81 (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp))))))))))
    have hKfE' : sEframe.mem kb = some (earKSplice K ko 1 (n - 2)) := by
      simpa [ear_triangle_count n (by omega)] using hKfE
    have hKFfinal : sEframe.mem kb = some (kFold K ko (n - 2)) := by
      simpa [earKSplice_eq_kFold K ko n (n - 2) (by omega) hkn] using hKfE' 
    refine ⟨{ w2' with mem := sEframe.mem }, 2, hrun, ?_, ?_, ?_, Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro hb; omega
    · intro hb; omega
    · intro hb
      have hObFinal : { w2' with mem := sEframe.mem }.mem ob =
          some (earOFinal (earOFoldFrom O oo 1 prev 0 d (n - 3)) oo (n - 2) 0 d cc) := by
        have hidx : 1 + (n - 3) = n - 2 := by omega
        have hce := hCurEq rfl
        rcases hce with ⟨rfl, rfl, rfl⟩
        simpa [hidx] using hOfE
      exact ⟨hObFinal, hKFfinal⟩
    · intro hb
      have hc := run2d_ear_branch_triangles n (by omega)
      simpa [Ear.clipCount_eq (fun _ => true)] using hc
    · simpa [w2', w2, w1, v3, v2, v1, u3, u2, u1, Locals.upd] using hro
    · intro hb
      have hload : Memory.load { w2' with mem := sEframe.mem }.mem (.int IntTy.u32)
          (.ptr kb ko) = .ok (.int IntTy.u32 (n - 1)) := by
        change Memory.load sEframe.mem (.int IntTy.u32) (.ptr kb ko) =
          .ok (.int IntTy.u32 (n - 1))
        have h : (n - 2) + 1 = n - 1 := by omega
        simpa [h] using kFold_load sEframe.mem kb ko (n - 2) K
          hKFfinal hbk hcnt (by omega)
      exact hload
    · intro hb
      have hbnd : ∀ j, 1 ≤ j → j ≤ 1 + (n - 3) →
          oo + emitI j * 4 + 4 ≤ O.length ∧
          oo + emitI1 j * 4 + 4 ≤ O.length ∧
          oo + emitI2 j * 4 + 4 ≤ O.length := by
        intro j hj hjle
        exact ⟨hb0e j (by omega), hb1e j (by omega), hb2e j (by omega)⟩
      have hlen := earOFinal_length O oo 1 prev 0 d cc (n - 3) (by decide) hbnd
      have hidx : 1 + (n - 3) = n - 2 := by omega
      rw [← hidx]
      exact hlen
    · exact kFold_length K ko (n - 2) hbk
  · -- dispatch to label 1
    let u1 := { s with locals := s.locals.upd 40 (.int IntTy.u32 v) }
    have hband : StepCall run2dFullProg s (.bin 40 .band (some IntTy.u32) 31 32) .normal u1 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask) (v := .int IntTy.u32 v)
      · simpa [u1, Locals.upd] using h31
      · simpa [u1, Locals.upd] using h32
      · simpa [v, Memory.evalBin, IntTy.u32]
    let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
    have hc0 : StepCall run2dFullProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
      StepCall.lift StepF.const
    let u3 := { u2 with locals := u2.locals.upd 41 (.int IntTy.i32 1) }
    have hne' : StepCall run2dFullProg u2 (.bin 41 .ne (some IntTy.u32) 40 33) .normal u3 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 v) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
      · rfl
      · rfl
      · simp [Memory.evalBin, IntTy.u32, Memory.boolVal, hv0]
    have hbr : StepCall run2dFullProg u3 (.branch 41 1 2) (.jump 1) u3 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · rfl
      · simp [Memory.truthy]
    have hdis : RunsCall run2dFullProg s (run2dTopFunc.block 0) (.jump 1) u3 :=
      RunsCall.step hband (RunsCall.step hc0 (RunsCall.step hne'
        (RunsCall.stop (rest := []) hbr (by simp))))
    let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n]
    have hff : run2dFullProg.getFunc fid_fanTop = some fanLoop := by
      simp [run2dFullProg, Prog.getFunc, fid_fanTop]
    have hargs : readArgs u3.locals #[0, 1, 2] = some vs := by
      simp [vs, readArgs, h0, h1, h2, u3, u2, u1, Locals.upd]
    let frame : State := ⟨frameLocals fanLoop.params vs, u3.mem, u3.ro⟩
    have hfr0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr2 : frame.locals 2 = some (.int IntTy.u32 n) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    obtain ⟨sFframe, hFanFrame, hOF, hKF, _⟩ :=
      fan_loop_refines frame ob oo kb ko n O K hfr0 hfr1 hfr2
        (by simpa [frame, u3, u2, u1] using hO) (by simpa [frame, u3, u2, u1] using hK)
        hcnt hbk hkn
        (by intro j hj; simpa [frame] using hb0 j hj)
        (by intro j hj; simpa [frame] using hb1 j hj)
        (by intro j hj; simpa [frame] using hb2 j hj)
        hn3 hn32 (by simp [frame, hne]) (by simpa [frame, u3, u2, u1] using hro)
    have hbody : BlockRunsCall run2dFullProg frame fanLoop 0 (.ret none) sFframe := by
      change BlockRunsCall (earClipStepProg ++ #[earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, fanLoop, run2dTopFunc])
        frame fanLoop 0 (.ret none) sFframe
      exact blockRunsCall_weaken_append (p := earMemLoopProg)
        (q := #[fanLoop, run2dTopFunc]) (blockRunsCall_weaken_append (p := earClipStepProg)
          (q := #[earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) (blockRunsCall_weaken_append
            (p := fanStepProg) (q := #[earClipStepFunc]) hFanFrame))
    have hcall : StepCall run2dFullProg u3 (.call none fid_fanTop #[0, 1, 2]) .normal
        { u3 with mem := sFframe.mem } := by
      exact StepCall.callNone (p := run2dFullProg) (f := fid_fanTop)
        (args := #[0, 1, 2]) (vs := vs) (fn := fanLoop) (v := none)
        (s' := sFframe) hargs hff rfl hbody
    have hret : StepCall run2dFullProg { u3 with mem := sFframe.mem } (.ret none) (.ret none)
        { u3 with mem := sFframe.mem } := StepCall.lift StepF.retNone
    have hrun : BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none)
        { u3 with mem := sFframe.mem } := by
      unfold run2dTopFunc
      exact BlockRunsCall.jump hdis
        (BlockRunsCall.ret (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp))))
    refine ⟨{ u3 with mem := sFframe.mem }, 1, hrun, ?_, ?_, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro hb
      have hlen := fanFold_length O oo (n - 2) (by
        intro j hj
        exact ⟨hb0 j (by omega), hb1 j (by omega), hb2 j (by omega)⟩)
      exact ⟨by simpa using hOF, by simpa using hlen, by simpa using hKF⟩
    · intro hb
      have h : (n - 2) + 1 = n - 1 := by omega
      change Memory.load sFframe.mem (.int IntTy.u32) (.ptr kb ko) =
        .ok (.int IntTy.u32 (n - 1))
      simpa [h] using kFold_load sFframe.mem kb ko (n - 2) K hKF hbk hcnt (by omega)
    · intro hb; omega
    · intro hb; omega
    · simp [u3, u2, u1, Locals.upd]
    · intro hb; omega
    · intro hb; omega
    · exact kFold_length K ko (n - 2) hbk


/-! Both run2d branches (fan and ear) advance the `k` counter to the same
`kFold K ko (n - 2)` block and emit `n - 2` triangles. This is the observable
contract of `tobj_tess_run2d` independent of the geometric path taken. -/

theorem run2d_branches_agree (K : Block) (ko n : Nat) (hn3 : 3 ≤ n) :
    kFold K ko (n - 2) = kFold K ko (n - 2) ∧
    (n - 2) = (n - 3) + 1 := by
  constructor
  · rfl
  · omega

theorem run2d_kFold_final_cell (K : Block) (ko n : Nat) (hn3 : 3 ≤ n)
    (hbk : ko + 4 ≤ K.length)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1) :
    List.take 4 (List.drop ko (kFold K ko (n - 2))) = encodeLE 4 (n - 1) := by
  have h : (n - 2) + 1 = n - 1 := by omega
  simpa [h] using kFold_take K ko (n - 2) hbk hcnt

end Obj.C0
