import Obj.C0.Run2dScanLayout
import Obj.C0.Run2dEpsWind

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-- Output block of the advancing ear loop: triangles `(prev, x_j, x_{j+1})` along the
`nxt` walk from vertex 0, then the final `(x_{n-3}, x_{n-2}, x_{n-1})`. -/
def earOutAdv (f : Nat → Nat) (O : Block) (oo prev n : Nat) : Block :=
  earOFinal (earOFoldAdv f oo prev (n - 3) 0 0 O) oo (n - 3)
    (iterN f (n - 3) 0) (f (iterN f (n - 3) 0)) (f (f (iterN f (n - 3) 0)))

theorem run2d_refines_reach (s : State) (n : Nat) (c : Run2dCtx s n) (sc : Run2dScanInv s n c) :
    ∃ sF b, BlockRunsCall run2dScanProg s run2dTopFuncScan 0 (.ret none) sF ∧
      (b = 1 → sF.mem c.ob = some (fanFold c.O c.oo (n - 2)) ∧
               (fanFold c.O c.oo (n - 2)).length = c.O.length ∧
               sF.mem c.kb = some (kFold c.K c.ko (n - 2))) ∧
      (b = 1 → Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) =
        .ok (.int IntTy.u32 (n - 2))) ∧
      (b = 2 → sF.mem c.ob = some (earOutAdv (nxtCell c.N c.no) c.O c.oo c.prev n) ∧
        sF.mem c.kb = some (kFold c.K c.ko (n - 2))) ∧
      (b = 1 ∨ b = 2) ∧
      (b = 2 → (n - 3) + 1 = n - 2) ∧ sF.ro = s.ro ∧
      (b = 2 → Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) =
        .ok (.int IntTy.u32 (n - 2))) ∧
      (b = 2 → (earOutAdv (nxtCell c.N c.no) c.O c.oo c.prev n).length = c.O.length) ∧
      (kFold c.K c.ko (n - 2)).length = c.K.length ∧
      (Nat.land c.flags c.mask = 0 → b = 2) := by
  rcases c with ⟨ob, oo, kb, ko, O, K, flags, mask, h0, h1, h2, h12, h15, h31, h32, hO, hK, hcnt, hbk, hkn, hb0, hb1, hb2, hn3, hn32, hne, hro, nb, no, pb, po, N, P, prev, d, cc, h3, h4, h5, h13, h14, h26, h27, h28, h60, h61, h62, h63, h65, h66, h67, h68, p2b, p2o, P2, h6, hP2, hp2idx, hneOP2, hneKP2, hneNP2, hnePP2, hN, hP, hcellA0, hcellB0, hnidx, hpidx, hprevn, hdn, hccn, hposA, hposB, hneON, hneOP, hneKN, hneKP, hneNP⟩

  let v := Nat.land flags mask
  by_cases hv0 : v = 0
  · -- dispatch to label 2
    let u1 := { s with locals := s.locals.upd 40 (.int IntTy.u32 0) }
    have hband : StepCall run2dScanProg s (.bin 40 .band (some IntTy.u32) 31 32) .normal u1 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask) (v := .int IntTy.u32 0)
      · simpa [u1, Locals.upd] using h31
      · simpa [u1, Locals.upd] using h32
      · simpa [v, hv0, Memory.evalBin, IntTy.u32]
    let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
    have hc0 : StepCall run2dScanProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
      StepCall.lift StepF.const
    let u3 := { u2 with locals := u2.locals.upd 41 (.int IntTy.i32 0) }
    have hne' : StepCall run2dScanProg u2 (.bin 41 .ne (some IntTy.u32) 40 33) .normal u3 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 0) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
      · rfl
      · rfl
      · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
    have hbr : StepCall run2dScanProg u3 (.branch 41 1 2) (.jump 2) u3 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · rfl
      · simp [Memory.truthy]
    have hdis : RunsCall run2dScanProg s (run2dTopFuncScan.block 0) (.jump 2) u3 :=
      RunsCall.step hband (RunsCall.step hc0 (RunsCall.step hne'
        (RunsCall.stop (rest := []) hbr (by simp))))
    -- ear branch: compute eps_a / wind (blocks 2-4), then build the ear-loop frame
    have hu3_6 : u3.locals 6 = some (.ptr p2b p2o) := by simpa [u3, u2, u1, Locals.upd] using h6
    have hu3_12 : u3.locals 12 = some (.int IntTy.u32 n) := by simpa [u3, u2, u1, Locals.upd] using h12
    have hu3_m : u3.mem p2b = some P2 := by simpa [u3, u2, u1] using hP2
    have hu3_ro : u3.ro = false := by simpa [u3, u2, u1] using hro
    obtain ⟨mM, midM, _, hmidA, hmidB⟩ := eps_wind_run u3 p2b p2o n P2 hu3_6 hu3_12 hu3_m hn32
      (by have := hp2idx (n - 1) (by omega); have h' : n * 16 = (n - 1) * 16 + 16 := (by omega); omega) hu3_ro
    let u4 := epsWindState u3 (scale2dSpec P2 p2o n) (area2dSpec P2 p2o n)
    let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr nb no, .ptr pb po,
      .int IntTy.u32 n, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
      .int IntTy.u32 prev, .int IntTy.u32 0, .int IntTy.u32 d,
      .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
      .f64 0, .f64 (run2dWind P2 p2o n), .f64 (run2dEps P2 p2o n), .int IntTy.i32 0, .ptr p2b p2o, .ptr sc.rb sc.ro]
    have hfe : run2dScanProg.getFunc fid_earTop = some earMemLoopFunc := by
      simp [run2dScanProg, blockedScanProg, pointInTriProg, earMemLoopProg, earOneIterProg, earClipStepProg, Prog.getFunc, fid_earTop, fid_memIter]
    have h4u : u4.locals 4 = some (.ptr nb no) := by simpa [u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd] using h4
    have h5u : u4.locals 5 = some (.ptr pb po) := by simpa [u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd] using h5
    have h26u : u4.locals 26 = some (.int IntTy.u32 prev) := by simpa [u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd] using h26
    have h27u : u4.locals 27 = some (.int IntTy.u32 0) := by simpa [u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd] using h27
    have h28u : u4.locals 28 = some (.int IntTy.u32 d) := by simpa [u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd] using h28
    let v1 := { u4 with locals := u4.locals.upd 20 (.int IntTy.u32 prev) }
    have hmov20 : StepCall run2dScanProg u4 (.mov 20 26) .normal v1 := by
      exact StepCall.lift (StepF.mov h26u)
    let v2 := { v1 with locals := v1.locals.upd 21 (.int IntTy.u32 0) }
    have hmov21 : StepCall run2dScanProg v1 (.mov 21 27) .normal v2 := by
      exact StepCall.lift (StepF.mov (by simpa [v1, Locals.upd] using h27u))
    let v3 := { v2 with locals := v2.locals.upd 22 (.int IntTy.u32 d) }
    have hmov22 : StepCall run2dScanProg v2 (.mov 22 28) .normal v3 := by
      exact StepCall.lift (StepF.mov (by simpa [v2, v1, Locals.upd] using h28u))
    let w1 := { v3 with locals := v3.locals.upd 2 (.ptr nb no) }
    have hmov2 : StepCall run2dScanProg v3 (.mov 2 4) .normal w1 := by
      apply StepCall.lift
      exact StepF.mov (by simpa [v3, v2, v1, Locals.upd] using h4u)
    let w2 := { w1 with locals := w1.locals.upd 3 (.ptr pb po) }
    have hmov3 : StepCall run2dScanProg w1 (.mov 3 5) .normal w2 := by
      apply StepCall.lift
      exact StepF.mov (by simpa [w1, v3, v2, v1, Locals.upd] using h5u)
    let w2' := { w2 with locals := w2.locals.upd 81 (.ptr p2b p2o) }
    have hmov81 : StepCall run2dScanProg w2 (.mov 81 6) .normal w2' := by
      apply StepCall.lift
      exact StepF.mov (by simpa [w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd] using h6)
    have h89w : w2'.locals 89 = s.locals 89 := by
      simp [w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd,
        show (89 : Nat) ≠ 0 by decide, show (89 : Nat) ≠ 1 by decide,
        show (89 : Nat) ≠ 2 by decide, show (89 : Nat) ≠ 3 by decide,
        show (89 : Nat) ≠ 20 by decide, show (89 : Nat) ≠ 21 by decide,
        show (89 : Nat) ≠ 22 by decide, show (89 : Nat) ≠ 81 by decide]
    have hargs : readArgs w2'.locals
        #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81, 89] = some vs := by
      simp [vs, readArgs, run2dWind, run2dEps, w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd,
        h0, h1, h2, h3, h12, h13, h14, h15, h60, h61, h62, h63, h65, h66, h67, h68, h6,
        h89w, sc.h89]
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
    have hfr62 : frame.locals 62 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr63 : frame.locals 63 = some (.int IntTy.u32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr65 : frame.locals 65 = some (.f64 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr66 : frame.locals 66 = some (.f64 (run2dWind P2 p2o n)) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr67 : frame.locals 67 = some (.f64 (run2dEps P2 p2o n)) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr68 : frame.locals 68 = some (.int IntTy.i32 0) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr81 : frame.locals 81 = some (.ptr p2b p2o) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr89 : frame.locals 89 = some (.ptr sc.rb sc.ro) := by simp [frame, vs, earMemLoopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hOfFrame : frame.mem ob = some O := by simpa [frame, w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1] using hO
    have hKfFrame : frame.mem kb = some K := by simpa [frame, w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1] using hK
    have hNfFrame : frame.mem nb = some N := by simpa [frame, w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1] using hN
    have hPfFrame : frame.mem pb = some P := by simpa [frame, w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1] using hP
    have hP2f : frame.mem p2b = some P2 := by simpa [frame, w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1] using hP2
    have hloadFrame : Memory.load frame.mem (.int IntTy.u32) (.ptr kb ko) =
        .ok (.int IntTy.u32 0) := by
      simpa using kFold_load frame.mem kb ko 0 K hKfFrame hbk hcnt (by omega)
    have hcellAFrame : Cell N (no + 0 * 4) 4 d := hcellA0
    have hcellBFrame : Cell N (no + d * 4) 4 cc := hcellB0
    have hb0e := hb0
    have hb1e := hb1
    have hb2e := hb2
    have hkIter : ∀ j ≤ n - 1, emitKN j < 2 ^ 32 := by
      intro j hj
      rw [hkn j (by omega)]
      omega
    have hkEqFn : ∀ j ≤ n - 1, emitKN j = j + 1 := fun j hj => hkn j (by omega)
    obtain ⟨sEframe, hEarFrame, hOfE, hKfE, _h63f, _h32f, _h38f, NF, PF, hNfE, hPfE⟩ :=
      ear_mem_loop_reach_clip (n - 3) n frame ob oo kb ko nb no pb po O K N P
        0 prev 0 d cc n 0 (run2dWind P2 p2o n) (run2dEps P2 p2o n) 0 p2b p2o P2
        (by omega)
        hfr0 hfr1 hfr2 hfr3 hfr12 hfr13 hfr14 hfr15 hfr20 hfr21 hfr22
        hfr60 hfr61 hfr62 (by omega) (by omega) hfr63 hfr81 hP2f hp2idx
        hneOP2 hneKP2 hneNP2 hnePP2 sc.hclipC hn32 hfr66 hfr67 hfr68
        hOfFrame hKfFrame hNfFrame hPfFrame hloadFrame hcellAFrame hcellBFrame
        hb0e hb1e hb2e hbk (by omega) hkIter hkEqFn (by omega)
        hnidx hpidx (by omega) hdn hprevn sc.hwalkC sc.hwalkNC (by omega) (by omega)
        hne hneON hneOP hneKN hneKP hneNP
        sc.rb sc.ro sc.R hfr89 sc.hR sc.hneRO sc.hneRK sc.hneRN sc.hneRP sc.hneRP2
        sc.ksC sc.hfirstC
        sc.hbit01 sc.hRlen sc.pp sc.hppn sc.hcellPp
        (by simpa [frame, w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1] using hro)
    have hbody : BlockRunsCall run2dScanProg frame earMemLoopFunc 0 (.ret none) sEframe := by
      exact blockRunsCall_weaken_append (p := blockedScanProg)
        (q := #[fanLoop, run2dTopFuncScan, flatFmaxFunc, scale2dFunc fid_fmaxScan, area2dFunc]) hEarFrame
    have hcall : StepCall run2dScanProg w2'
        (.call none fid_earTop #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81, 89]) .normal
        { w2' with mem := sEframe.mem } := by
      exact StepCall.callNone (p := run2dScanProg) (f := fid_earTop)
        (args := #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81, 89]) (vs := vs)
        (fn := earMemLoopFunc) (v := none) (s' := sEframe) hargs hfe rfl hbody
    have hret : StepCall run2dScanProg { w2' with mem := sEframe.mem } (.ret none) (.ret none)
        { w2' with mem := sEframe.mem } := StepCall.lift StepF.retNone
    have hrun : BlockRunsCall run2dScanProg s run2dTopFuncScan 0 (.ret none)
        { w2' with mem := sEframe.mem } := by
      unfold run2dTopFuncScan
      exact BlockRunsCall.jump hdis
        (BlockRunsCall.jump hmidA <| BlockRunsCall.jump hmidB <|
          BlockRunsCall.ret <| RunsCall.step hmov20 <| RunsCall.step hmov21 <|
          RunsCall.step hmov22 <| RunsCall.step hmov2 <| RunsCall.step hmov3 <|
          RunsCall.step hmov81  <| RunsCall.step hcall <|
          RunsCall.stop (rest := []) hret (by simp))
    have hKfE' : sEframe.mem kb = some (earKSplice K ko 0 (n - 2)) := by
      simpa [ear_triangle_count n (by omega)] using hKfE
    have hKFfinal : sEframe.mem kb = some (kFold K ko (n - 2)) := by
      simpa [earKSplice_eq_kFold K ko n (n - 2) (by omega) hkn] using hKfE' 
    refine ⟨{ w2' with mem := sEframe.mem }, 2, hrun, ?_, ?_, ?_, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hb; omega
    · intro hb; omega
    · intro hb
      have hObFinal : { w2' with mem := sEframe.mem }.mem ob =
          some (earOutAdv (nxtCell N no) O oo prev n) := by
        have hidx : 0 + (n - 3) = n - 3 := by omega
        simpa [earOutAdv, hidx] using hOfE
      exact ⟨hObFinal, hKFfinal⟩
    · intro hb
      have hc := run2d_ear_branch_triangles n (by omega)
      simpa [Ear.clipCount_eq (fun _ => true)] using hc
    · simpa [w2', w2', w2, w1, v3, v2, v1, u4, epsWindState, epsWindLocals, u3, u2, u1, Locals.upd] using hro
    · intro hb
      have hload : Memory.load { w2' with mem := sEframe.mem }.mem (.int IntTy.u32)
          (.ptr kb ko) = .ok (.int IntTy.u32 (n - 2)) := by
        change Memory.load sEframe.mem (.int IntTy.u32) (.ptr kb ko) =
          .ok (.int IntTy.u32 (n - 2))
        simpa using kFold_load sEframe.mem kb ko (n - 2) K
          hKFfinal hbk hcnt (by omega)
      exact hload
    · intro hb
      have hbnd : ∀ j, 0 ≤ j → j ≤ 0 + (n - 3) →
          oo + emitI j * 4 + 4 ≤ O.length ∧
          oo + emitI1 j * 4 + 4 ≤ O.length ∧
          oo + emitI2 j * 4 + 4 ≤ O.length := by
        intro j hj hjle
        exact ⟨hb0e j (by omega), hb1e j (by omega), hb2e j (by omega)⟩
      have hlen := earOFinalAdv_length (nxtCell N no) O oo prev 0 0 (n - 3) hbnd
        (iterN (nxtCell N no) (n - 3) 0) (nxtCell N no (iterN (nxtCell N no) (n - 3) 0))
        (nxtCell N no (nxtCell N no (iterN (nxtCell N no) (n - 3) 0)))
      have hidx : 0 + (n - 3) = n - 3 := by omega
      simp only [earOutAdv, hidx] at hlen ⊢
      exact hlen
    · exact kFold_length K ko (n - 2) hbk
    · intro _; rfl
  · -- dispatch to label 1
    let u1 := { s with locals := s.locals.upd 40 (.int IntTy.u32 v) }
    have hband : StepCall run2dScanProg s (.bin 40 .band (some IntTy.u32) 31 32) .normal u1 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask) (v := .int IntTy.u32 v)
      · simpa [u1, Locals.upd] using h31
      · simpa [u1, Locals.upd] using h32
      · simpa [v, Memory.evalBin, IntTy.u32]
    let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
    have hc0 : StepCall run2dScanProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
      StepCall.lift StepF.const
    let u3 := { u2 with locals := u2.locals.upd 41 (.int IntTy.i32 1) }
    have hne' : StepCall run2dScanProg u2 (.bin 41 .ne (some IntTy.u32) 40 33) .normal u3 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 v) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
      · rfl
      · rfl
      · simp [Memory.evalBin, IntTy.u32, Memory.boolVal, hv0]
    have hbr : StepCall run2dScanProg u3 (.branch 41 1 2) (.jump 1) u3 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · rfl
      · simp [Memory.truthy]
    have hdis : RunsCall run2dScanProg s (run2dTopFuncScan.block 0) (.jump 1) u3 :=
      RunsCall.step hband (RunsCall.step hc0 (RunsCall.step hne'
        (RunsCall.stop (rest := []) hbr (by simp))))
    let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n]
    have hff : run2dScanProg.getFunc fid_fanTopScan = some fanLoop := by
      simp [run2dScanProg, Prog.getFunc, fid_fanTopScan]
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
    have hbody : BlockRunsCall run2dScanProg frame fanLoop 0 (.ret none) sFframe := by
      exact blockRunsCall_weaken_append (p := earMemLoopProg)
        (q := #[pointInTriFunc, blockedScanFunc, fanLoop, run2dTopFuncScan, flatFmaxFunc, scale2dFunc fid_fmaxScan, area2dFunc]) (blockRunsCall_weaken_append (p := earClipStepProg)
          (q := #[earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) (blockRunsCall_weaken_append
            (p := fanStepProg) (q := #[earClipStepFunc]) hFanFrame))
    have hcall : StepCall run2dScanProg u3 (.call none fid_fanTopScan #[0, 1, 2]) .normal
        { u3 with mem := sFframe.mem } := by
      exact StepCall.callNone (p := run2dScanProg) (f := fid_fanTopScan)
        (args := #[0, 1, 2]) (vs := vs) (fn := fanLoop) (v := none)
        (s' := sFframe) hargs hff rfl hbody
    have hret : StepCall run2dScanProg { u3 with mem := sFframe.mem } (.ret none) (.ret none)
        { u3 with mem := sFframe.mem } := StepCall.lift StepF.retNone
    have hrun : BlockRunsCall run2dScanProg s run2dTopFuncScan 0 (.ret none)
        { u3 with mem := sFframe.mem } := by
      unfold run2dTopFuncScan
      exact BlockRunsCall.jump hdis
        (BlockRunsCall.ret (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp))))
    refine ⟨{ u3 with mem := sFframe.mem }, 1, hrun, ?_, ?_, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hb
      have hlen := fanFold_length O oo (n - 2) (by
        intro j hj
        exact ⟨hb0 j (by omega), hb1 j (by omega), hb2 j (by omega)⟩)
      exact ⟨by simpa using hOF, by simpa using hlen, by simpa using hKF⟩
    · intro hb
      change Memory.load sFframe.mem (.int IntTy.u32) (.ptr kb ko) =
        .ok (.int IntTy.u32 (n - 2))
      simpa using kFold_load sFframe.mem kb ko (n - 2) K hKF hbk hcnt (by omega)
    · intro hb; omega
    · intro hb; omega
    · simp [u3, u2, u1, Locals.upd]
    · intro hb; omega
    · intro hb; omega
    · exact kFold_length K ko (n - 2) hbk
    · intro h; exact absurd h hv0


/-! Both run2d branches (fan and ear) advance the `k` counter to the same
`kFold K ko (n - 2)` block and emit `n - 2` triangles. This is the observable
contract of `tobj_tess_run2d` independent of the geometric path taken. -/


end Obj.C0
