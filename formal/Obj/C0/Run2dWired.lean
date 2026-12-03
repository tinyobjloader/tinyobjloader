import Obj.C0.ReflexFillLoop
import Obj.C0.Run2dScanFull
import Obj.C0.PolyUnified

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # Wired run2d entry

`run2dWiredFunc` follows `tobj_tess_run2d` more closely than `run2dTopFuncScan`: after the
flags dispatch and the `eps_a`/`wind` computation it builds the ring (`ringInitLoop`),
fills the reflex bits and counts them (`reflexFill`), and takes the fan fast path when no
vertex is reflex; otherwise it enters the ear loop. -/

def fid_reflexFillW : Nat := run2dScanProg.size
def fid_ringStepW : Nat := run2dScanProg.size + 1
def fid_ringLoopW : Nat := run2dScanProg.size + 2
def fid_wired : Nat := run2dScanProg.size + 3

def wiredEarBlock : List Instr :=
  [.index 101 5 27 4, .load 26 (.int IntTy.u32) 101,
   .index 102 4 27 4, .load 28 (.int IntTy.u32) 102,
   .const 66 (.f64 0), .const 67 (.f64 0),
   .call none fid_run2dTopScan #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15,
     60, 61, 62, 63, 65, 66, 67, 68, 89],
   .ret none]

def run2dWiredFunc : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89]
  entry := 0
  blocks := #[
    [.bin 40 .band (some IntTy.u32) 31 32,
     .const 33 (.int IntTy.u32 0),
     .bin 41 .ne (some IntTy.u32) 40 33,
     .branch 41 1 2].toArray,
    [.call none fid_fanTopScan #[0, 1, 2], .ret none].toArray,
    [.call (some 70) fid_scale2dScan #[6, 12],
     .fbin 71 .mul .f64 70 70, .const 72 (.f64 relBits), .fbin 67 .mul .f64 71 72,
     .call (some 73) fid_area2dScan #[6, 12],
     .const 74 (.f64 0), .fbin 75 .lt .f64 73 74, .branch 75 3 4].toArray,
    [.const 66 (.f64 negOneBits), .jump 5].toArray,
    [.const 66 (.f64 oneBits), .jump 5].toArray,
    [.call none fid_ringLoopW #[4, 5, 12],
     .call (some 109) fid_reflexFillW #[4, 5, 12, 6, 89, 66, 67],
     .const 110 (.int IntTy.u32 0),
     .bin 111 .eq (some IntTy.u32) 109 110,
     .branch 111 6 7].toArray,
    [.call none fid_fanTopScan #[0, 1, 2], .ret none].toArray,
    wiredEarBlock.toArray
  ]

def run2dWiredProg : Prog :=
  reflexFillProg ++ #[ringInitStepFunc, ringInitLoopFuncAt fid_ringStepW, run2dWiredFunc]

theorem wired_blocks_0_4 :
    run2dWiredFunc.block 0 = run2dTopFuncScan.block 0 ∧
    run2dWiredFunc.block 1 = run2dTopFuncScan.block 1 ∧
    run2dWiredFunc.block 2 = run2dTopFuncScan.block 2 ∧
    run2dWiredFunc.block 3 = run2dTopFuncScan.block 3 ∧
    run2dWiredFunc.block 4 = run2dTopFuncScan.block 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wiredTail_get (k : Nat) (x : Func) (hk : (#[ringInitStepFunc, ringInitLoopFuncAt fid_ringStepW,
      run2dWiredFunc] : Array Func)[k]? = some x) :
    run2dWiredProg.getFunc (run2dScanProg.size + 1 + k) = some x := by
  unfold run2dWiredProg reflexFillProg Prog.getFunc
  rw [Array.getElem?_append_right (by simp)]
  have : run2dScanProg.size + 1 + k - (run2dScanProg ++ #[reflexFillFunc]).size = k := by
    simp
  rw [this]; exact hk

theorem reflexFill_in_wired : run2dWiredProg.getFunc fid_reflexFillW = some reflexFillFunc := by
  simp [run2dWiredProg, reflexFillProg, run2dScanProg, fid_reflexFillW, Prog.getFunc]
theorem ringStep_in_wired : run2dWiredProg.getFunc fid_ringStepW = some ringInitStepFunc :=
  wiredTail_get 0 _ rfl
theorem ringLoop_in_wired :
    run2dWiredProg.getFunc fid_ringLoopW = some (ringInitLoopFuncAt fid_ringStepW) :=
  wiredTail_get 1 _ rfl
theorem wired_in_wired : run2dWiredProg.getFunc fid_wired = some run2dWiredFunc :=
  wiredTail_get 2 _ rfl

/-! ### Transport from the scan/fill programs -/

theorem runsCall_scan_to_wired {s xs o s'} (h : RunsCall run2dScanProg s xs o s') :
    RunsCall run2dWiredProg s xs o s' :=
  runsCall_weaken_append (q := #[ringInitStepFunc, ringInitLoopFuncAt fid_ringStepW, run2dWiredFunc])
    (runsCall_weaken_append (q := #[reflexFillFunc]) h)

theorem stepCall_scan_to_wired {s ins o s'} (h : StepCall run2dScanProg s ins o s') :
    StepCall run2dWiredProg s ins o s' :=
  stepCall_weaken_append (q := #[ringInitStepFunc, ringInitLoopFuncAt fid_ringStepW, run2dWiredFunc])
    (stepCall_weaken_append (q := #[reflexFillFunc]) h)

theorem blockRunsCall_fill_to_wired {s fn l o s'}
    (h : BlockRunsCall reflexFillProg s fn l o s') :
    BlockRunsCall run2dWiredProg s fn l o s' :=
  blockRunsCall_weaken_append (q := #[ringInitStepFunc, ringInitLoopFuncAt fid_ringStepW, run2dWiredFunc]) h

theorem blockRunsCall_scan_to_wired {s fn l o s'}
    (h : BlockRunsCall run2dScanProg s fn l o s') :
    BlockRunsCall run2dWiredProg s fn l o s' :=
  blockRunsCall_fill_to_wired (blockRunsCall_weaken_append (q := #[reflexFillFunc]) h)

theorem getFunc_scan_wired {f : Nat} {fn : Func} (h : run2dScanProg.getFunc f = some fn) :
    run2dWiredProg.getFunc f = some fn := by
  have hl : f < run2dScanProg.size := by
    cases Nat.lt_or_ge f run2dScanProg.size with
    | inl hlt => exact hlt
    | inr hge =>
        have h0 : run2dScanProg[f]? = none := Array.getElem?_eq_none hge
        simp only [Prog.getFunc] at h
        rw [h0] at h
        cases h
  unfold run2dWiredProg reflexFillProg
  exact getFunc_append_left (by simp; omega) (getFunc_append_left hl h)

/-! ### Call summaries inside the wired program -/

theorem ring_call_wired (s : State) (nb no pb po n : Nat) (N P : Block)
    (h4 : s.locals 4 = some (.ptr nb no)) (h5 : s.locals 5 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hn2 : 2 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : no + n * 4 ≤ N.length) (hpidx : po + n * 4 ≤ P.length)
    (hne : nb ≠ pb) (hro : s.ro = false) :
    ∃ mF, StepCall run2dWiredProg s (.call none fid_ringLoopW #[4, 5, 12]) .normal
        { s with mem := mF } ∧
      mF nb = some (ringFoldN N no n n) ∧ mF pb = some (ringFoldP P po n n) ∧
      (∀ x, x ≠ nb → x ≠ pb → mF x = s.mem x) := by
  let vs : Array Val := #[.ptr nb no, .ptr pb po, .int IntTy.u32 n]
  let frame : State := ⟨frameLocals (ringInitLoopFuncAt fid_ringStepW).params vs, s.mem, s.ro⟩
  have hf2 : frame.locals 2 = some (.ptr nb no) := by
    simp [frame, vs, ringInitLoopFuncAt, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.ptr pb po) := by
    simp [frame, vs, ringInitLoopFuncAt, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf13 : frame.locals 13 = some (.int IntTy.u32 n) := by
    simp [frame, vs, ringInitLoopFuncAt, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- block 0: i := 0
  let f1 : State := { frame with locals := frame.locals.upd 12 (.int IntTy.u32 0) }
  have hc12 : StepCall run2dWiredProg frame (.const 12 (.int IntTy.u32 0)) .normal f1 :=
    StepCall.lift StepF.const
  have hj : StepCall run2dWiredProg f1 (.jump 1) (.jump 1) f1 := StepCall.lift StepF.jump
  have hinit : RunsCall run2dWiredProg frame ((ringInitLoopFuncAt fid_ringStepW).block 0) (.jump 1) f1 := by
    rw [ringLoop_eq0]
    exact RunsCall.step hc12 (RunsCall.stop hj (by simp))
  obtain ⟨sF, hloop, hNF, hPF, hothF⟩ :=
    ring_loop_build run2dWiredProg fid_ringStepW ringStep_in_wired (n - 0) n 0 f1 nb no pb po N P
      (by omega) hn2 hn31 hnidx hpidx
      (by simp [f1, Locals.upd, hf2]) (by simp [f1, Locals.upd, hf3]) (by simp [f1, Locals.upd])
      (by simp [f1, Locals.upd, hf13])
      (by simpa [f1, frame, ringFoldN] using hN) (by simpa [f1, frame, ringFoldP] using hP)
      hne (by simpa [f1, frame] using hro)
  have hargs : readArgs s.locals #[4, 5, 12] = some vs := by
    simp [vs, readArgs, h4, h5, h12]
  have hstep := StepCall.callNone (p := run2dWiredProg) (f := fid_ringLoopW)
    (args := #[4, 5, 12]) (vs := vs) (fn := ringInitLoopFuncAt fid_ringStepW) (v := none)
    (s' := sF) hargs ringLoop_in_wired rfl
    (BlockRunsCall.jump hinit hloop)
  refine ⟨sF.mem, hstep, ?_, ?_, ?_⟩
  · exact hNF
  · exact hPF
  · intro x hxn hxp
    rw [hothF x hxn hxp]

theorem fill_call_wired (s : State) (nb no pb po p2b p2o rb ro n wind eps : Nat)
    (N P P2 R : Block)
    (h4 : s.locals 4 = some (.ptr nb no)) (h5 : s.locals 5 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 n)) (h6 : s.locals 6 = some (.ptr p2b p2o))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2)
    (hR : s.mem rb = some R) (hn32 : n < 2 ^ 32)
    (hcN : ∀ q < n, Cell N (no + q * 4) 4 (fillNext n q))
    (hcP : ∀ q < n, Cell P (po + q * 4) 4 (fillPrev n q))
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hne : rb ≠ nb ∧ rb ≠ pb ∧ rb ≠ p2b) (hro : s.ro = false) :
    ∃ mF, StepCall run2dWiredProg s
        (.call (some 109) fid_reflexFillW #[4, 5, 12, 6, 89, 66, 67]) .normal
        { s with locals := s.locals.upd 109 (.int IntTy.u32 (fillCount P2 p2o n wind eps n)), mem := mF } ∧
      mF rb = some (fillR R ro P2 p2o n wind eps n) ∧
      (∀ x, x ≠ rb → mF x = s.mem x) := by
  let vs : Array Val := #[.ptr nb no, .ptr pb po, .int IntTy.u32 n, .ptr p2b p2o,
    .ptr rb ro, .f64 wind, .f64 eps]
  let frame : State := ⟨frameLocals reflexFillFunc.params vs, s.mem, s.ro⟩
  have hf40 : frame.locals 40 = some (.ptr nb no) := by
    simp [frame, vs, reflexFillFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf41 : frame.locals 41 = some (.ptr pb po) := by
    simp [frame, vs, reflexFillFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf13 : frame.locals 13 = some (.int IntTy.u32 n) := by
    simp [frame, vs, reflexFillFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf81 : frame.locals 81 = some (.ptr p2b p2o) := by
    simp [frame, vs, reflexFillFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf89 : frame.locals 89 = some (.ptr rb ro) := by
    simp [frame, vs, reflexFillFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf66 : frame.locals 66 = some (.f64 wind) := by
    simp [frame, vs, reflexFillFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf67 : frame.locals 67 = some (.f64 eps) := by
    simp [frame, vs, reflexFillFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  let f1 : State := { frame with locals := frame.locals.upd 12 (.int IntTy.u32 0) }
  let f2 : State := { f1 with locals := f1.locals.upd 14 (.int IntTy.u32 0) }
  have hc12 : StepCall reflexFillProg frame (.const 12 (.int IntTy.u32 0)) .normal f1 :=
    StepCall.lift StepF.const
  have hc14 : StepCall reflexFillProg f1 (.const 14 (.int IntTy.u32 0)) .normal f2 :=
    StepCall.lift StepF.const
  have hj : StepCall reflexFillProg f2 (.jump 1) (.jump 1) f2 := StepCall.lift StepF.jump
  have hinit : RunsCall reflexFillProg frame (reflexFillFunc.block 0) (.jump 1) f2 := by
    show RunsCall reflexFillProg frame [.const 12 (.int IntTy.u32 0), .const 14 (.int IntTy.u32 0), .jump 1] _ _
    exact RunsCall.step hc12 (RunsCall.step hc14 (RunsCall.stop hj (by simp)))
  obtain ⟨sF, hloop, hRF, hothF⟩ :=
    fill_loop_build (n - 0) n 0 0 f2 nb no pb po p2b p2o rb ro wind eps N P P2 R
      (by omega) hn32
      (by simp [f2, f1, Locals.upd, hf40]) (by simp [f2, f1, Locals.upd, hf41])
      (by simp [f2, f1, Locals.upd]) (by simp [f2, f1, Locals.upd, hf13])
      (by simp [f2, Locals.upd, fillCount])
      (by simp [f2, f1, Locals.upd, hf81]) (by simp [f2, f1, Locals.upd, hf89])
      (by simp [f2, f1, Locals.upd, hf66]) (by simp [f2, f1, Locals.upd, hf67])
      (by simpa [f2, f1, frame] using hN) (by simpa [f2, f1, frame] using hP)
      (by simpa [f2, f1, frame] using hP2) (by simpa [f2, f1, frame, fillR] using hR)
      hcN hcP hp2 hRl hne (by simpa [f2, f1, frame] using hro)
  have hargs : readArgs s.locals #[4, 5, 12, 6, 89, 66, 67] = some vs := by
    simp [vs, readArgs, h4, h5, h12, h6, h89, h66, h67]
  have hstep := StepCall.callSome (p := run2dWiredProg) (dst := 109) (f := fid_reflexFillW)
    (args := #[4, 5, 12, 6, 89, 66, 67]) (vs := vs) (fn := reflexFillFunc)
    (v := .int IntTy.u32 (fillCount P2 p2o n wind eps n)) (s' := sF)
    hargs reflexFill_in_wired rfl
    (blockRunsCall_fill_to_wired (BlockRunsCall.jump hinit hloop))
  refine ⟨sF.mem, hstep, hRF, ?_⟩
  intro x hx
  rw [hothF x hx]

theorem fan_call_wired (s : State) (ob oo kb ko n : Nat) (O K : Block)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0) (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN j = j + 1)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hn3 : 3 ≤ n) (hn32 : n < 2 ^ 32) (hne : ob ≠ kb) (hro : s.ro = false) :
    ∃ mF, StepCall run2dWiredProg s (.call none fid_fanTopScan #[0, 1, 2]) .normal
        { s with mem := mF } ∧
      mF ob = some (fanFold O oo (n - 2)) ∧ mF kb = some (kFold K ko (n - 2)) ∧
      (∀ x, x ≠ ob → x ≠ kb → mF x = s.mem x) := by
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n]
  have hargs : readArgs s.locals #[0, 1, 2] = some vs := by
    simp [vs, readArgs, h0, h1, h2]
  let frame : State := ⟨frameLocals fanLoop.params vs, s.mem, s.ro⟩
  have hfr0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfr1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfr2 : frame.locals 2 = some (.int IntTy.u32 n) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hFan, hOF, hKF, hothF⟩ :=
    fan_loop_refines frame ob oo kb ko n O K hfr0 hfr1 hfr2
      (by simpa [frame] using hO) (by simpa [frame] using hK)
      hcnt hbk hkn
      (by intro j hj; simpa [frame] using hb0 j hj)
      (by intro j hj; simpa [frame] using hb1 j hj)
      (by intro j hj; simpa [frame] using hb2 j hj)
      hn3 hn32 (by simp [frame, hne]) (by simpa [frame] using hro)
  have hbody : BlockRunsCall run2dScanProg frame fanLoop 0 (.ret none) sF :=
    blockRunsCall_weaken_append (p := earMemLoopProg)
      (q := #[pointInTriFunc, blockedScanFunc, fanLoop, run2dTopFuncScan, flatFmaxFunc, scale2dFunc fid_fmaxScan, area2dFunc]) (blockRunsCall_weaken_append (p := earClipStepProg)
        (q := #[earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) (blockRunsCall_weaken_append
          (p := fanStepProg) (q := #[earClipStepFunc]) hFan))
  have hstep := StepCall.callNone (p := run2dWiredProg) (f := fid_fanTopScan)
    (args := #[0, 1, 2]) (vs := vs) (fn := fanLoop) (v := none) (s' := sF) hargs
    (getFunc_scan_wired fid_fanTop_scan_correct) rfl (blockRunsCall_scan_to_wired hbody)
  exact ⟨sF.mem, hstep, hOF, hKF, fun x hx1 hx2 => by simpa [frame] using hothF x hx1 hx2⟩

/-- Fan fast path of the wired `run2d`: with no flags set and no reflex vertex
(`fillBit = 0` for every vertex of the freshly built ring), the entry runs the ring
initialisation, the reflex fill, finds `reflex_count = 0` and fans. -/
theorem run2d_wired_fast (s : State) (n : Nat)
    (ob oo kb ko nb no pb po p2b p2o rb ro flags mask : Nat) (O K N P P2 R : Block)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n))
    (h4 : s.locals 4 = some (.ptr nb no)) (h5 : s.locals 5 = some (.ptr pb po))
    (h6 : s.locals 6 = some (.ptr p2b p2o)) (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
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
    (hnidx : no + n * 4 ≤ N.length) (hpidx : po + n * 4 ≤ P.length)
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hnoRefl : ∀ i < n, fillBit P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) i = 0)
    (hd : ob ≠ kb ∧ nb ≠ pb ∧ ob ≠ nb ∧ ob ≠ pb ∧ kb ≠ nb ∧ kb ≠ pb ∧
      rb ≠ ob ∧ rb ≠ kb ∧ rb ≠ nb ∧ rb ≠ pb ∧ rb ≠ p2b ∧ nb ≠ p2b ∧ pb ≠ p2b)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall run2dWiredProg s run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem ob = some (fanFold O oo (n - 2)) ∧ sF.mem kb = some (kFold K ko (n - 2)) := by
  obtain ⟨hobkb, hnbpb, hobnb, hobpb, hkbnb, hkbpb, hrbob, hrbkb, hrbnb, hrbpb, hrbp2, hnbp2, hpbp2⟩ := hd
  have hn32 : n < 2 ^ 32 := by
    have : (2 : Nat) ^ 31 < 2 ^ 32 := by decide
    omega
  -- block 0
  let u1 : State := { s with locals := s.locals.upd 40 (.int IntTy.u32 0) }
  have hband : StepCall run2dWiredProg s (.bin 40 .band (some IntTy.u32) 31 32) .normal u1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask) (v := .int IntTy.u32 0)
    · exact h31
    · exact h32
    · simpa [hflags, Memory.evalBin, IntTy.u32]
  let u2 : State := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
  have hc0 : StepCall run2dWiredProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
    StepCall.lift StepF.const
  let u3 : State := { u2 with locals := u2.locals.upd 41 (.int IntTy.i32 0) }
  have hne' : StepCall run2dWiredProg u2 (.bin 41 .ne (some IntTy.u32) 40 33) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 0) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
    · rfl
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall run2dWiredProg u3 (.branch 41 1 2) (.jump 2) u3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  have hdis : RunsCall run2dWiredProg s (run2dWiredFunc.block 0) (.jump 2) u3 := by
    show RunsCall run2dWiredProg s [.bin 40 .band (some IntTy.u32) 31 32, .const 33 (.int IntTy.u32 0),
      .bin 41 .ne (some IntTy.u32) 40 33, .branch 41 1 2] _ _
    exact RunsCall.step hband (RunsCall.step hc0 (RunsCall.step hne'
      (RunsCall.stop (rest := []) hbr (by simp))))
  have hl3 : ∀ r, r ≠ 40 → r ≠ 33 → r ≠ 41 → u3.locals r = s.locals r := by
    intro r a b c; simp [u3, u2, u1, Locals.upd, a, b, c]
  -- eps / wind
  have hlen2 : p2o + n * 16 ≤ P2.length := by
    have := hp2 (n - 1) (by omega)
    have h' : n * 16 = (n - 1) * 16 + 16 := by omega
    omega
  obtain ⟨mM, midM, hm34, hmidA, hmidB⟩ :=
    eps_wind_run u3 p2b p2o n P2 (by rw [hl3 6 (by decide) (by decide) (by decide)]; exact h6)
      (by rw [hl3 12 (by decide) (by decide) (by decide)]; exact h12)
      (by simpa [u3, u2, u1] using hP2) hn32 hlen2 (by simpa [u3, u2, u1] using hro)
  let u4 := epsWindState u3 (scale2dSpec P2 p2o n) (area2dSpec P2 p2o n)
  have hl4 : ∀ r, r ≠ 40 → r ≠ 33 → r ≠ 41 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 67 → r ≠ 73 →
      r ≠ 74 → r ≠ 75 → r ≠ 66 → u4.locals r = s.locals r := by
    intro r a b c d e f g h i j k
    simp [u4, epsWindState, epsWindLocals, Locals.upd, d, e, f, g, h, i, j, k]
    exact hl3 r a b c
  have hm4 : u4.mem = s.mem := by simp [u4, epsWindState, u3, u2, u1]
  have hr4 : u4.ro = false := by simpa [u4, epsWindState, u3, u2, u1] using hro
  have h66 : u4.locals 66 = some (.f64 (run2dWind P2 p2o n)) := by
    simp [u4, epsWindState, epsWindLocals, Locals.upd, run2dWind]
  have h67 : u4.locals 67 = some (.f64 (run2dEps P2 p2o n)) := by
    simp [u4, epsWindState, epsWindLocals, Locals.upd, run2dEps]
  have hbm : run2dWiredFunc.block mM = run2dTopFuncScan.block mM := by
    rcases hm34 with rfl | rfl <;> rfl
  have hA : RunsCall run2dWiredProg u3 (run2dWiredFunc.block 2) (.jump mM) midM :=
    runsCall_scan_to_wired hmidA
  have hB : RunsCall run2dWiredProg midM (run2dWiredFunc.block mM) (.jump 5) u4 := by
    rw [hbm]; exact runsCall_scan_to_wired hmidB
  -- block 5: ring init
  obtain ⟨mF1, hringC, hN1, hP1, hoth1⟩ :=
    ring_call_wired u4 nb no pb po n N P
      (by rw [hl4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4)
      (by rw [hl4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5)
      (by rw [hl4 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
      (by rw [hm4]; exact hN) (by rw [hm4]; exact hP) (by omega) hn31 hnidx hpidx hnbpb hr4
  let s5 : State := { u4 with mem := mF1 }
  have hl5 : ∀ r, r ≠ 40 → r ≠ 33 → r ≠ 41 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 67 → r ≠ 73 →
      r ≠ 74 → r ≠ 75 → r ≠ 66 → s5.locals r = s.locals r := hl4
  -- block 5: reflex fill
  have hcN : ∀ q < n, Cell (ringFoldN N no n n) (no + q * 4) 4 (fillNext n q) :=
    fun q hq => ringFoldN_cell N no n hn32 (by omega) n q hq hnidx
  have hcP : ∀ q < n, Cell (ringFoldP P po n n) (po + q * 4) 4 (fillPrev n q) :=
    fun q hq => ringFoldP_cell P po n hn32 (by omega) n q hq hpidx
  obtain ⟨mF2, hfillC, hR2, hoth2⟩ :=
    fill_call_wired s5 nb no pb po p2b p2o rb ro n (run2dWind P2 p2o n) (run2dEps P2 p2o n)
      (ringFoldN N no n n) (ringFoldP P po n n) P2 R
      (by simp [s5]; rw [hl4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4)
      (by simp [s5]; rw [hl4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5)
      (by simp [s5]; rw [hl4 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
      (by simp [s5]; rw [hl4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6)
      (by simp [s5]; rw [hl4 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89)
      (by simpa [s5] using h66) (by simpa [s5] using h67)
      (by simp [s5]; exact hN1) (by simp [s5]; exact hP1)
      (by simp [s5]; rw [hoth1 p2b (Ne.symm hnbp2) (Ne.symm hpbp2), hm4]; exact hP2)
      (by simp [s5]; rw [hoth1 rb hrbnb hrbpb, hm4]; exact hR)
      hn32 hcN hcP hp2 hRl ⟨hrbnb, hrbpb, hrbp2⟩ (by simpa [s5] using hr4)
  have hcount : fillCount P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n = 0 :=
    fillCount_eq_zero P2 p2o n _ _ n (fun i hi => hnoRefl i (by omega))
  rw [hcount] at hfillC
  let s6 : State := { s5 with locals := s5.locals.upd 109 (.int IntTy.u32 0), mem := mF2 }
  let s7 : State := { s6 with locals := s6.locals.upd 110 (.int IntTy.u32 0) }
  let s8 : State := { s7 with locals := s7.locals.upd 111 (.int IntTy.i32 1) }
  have hc110 : StepCall run2dWiredProg s6 (.const 110 (.int IntTy.u32 0)) .normal s7 :=
    StepCall.lift StepF.const
  have heq : StepCall run2dWiredProg s7 (.bin 111 .eq (some IntTy.u32) 109 110) .normal s8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 0) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
    · simp [s7, s6, Locals.upd]
    · simp [s7, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr2 : StepCall run2dWiredProg s8 (.branch 111 6 7) (.jump 6) s8 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [s8, Locals.upd]
    · simp [Memory.truthy]
  have hblk5 : RunsCall run2dWiredProg u4 (run2dWiredFunc.block 5) (.jump 6) s8 := by
    show RunsCall run2dWiredProg u4
      [.call none fid_ringLoopW #[4, 5, 12],
       .call (some 109) fid_reflexFillW #[4, 5, 12, 6, 89, 66, 67],
       .const 110 (.int IntTy.u32 0), .bin 111 .eq (some IntTy.u32) 109 110, .branch 111 6 7] _ _
    exact RunsCall.step hringC (RunsCall.step hfillC (RunsCall.step hc110 (RunsCall.step heq
      (RunsCall.stop (rest := []) hbr2 (by simp)))))
  -- block 6: fan
  have hl8 : ∀ r, r ≠ 40 → r ≠ 33 → r ≠ 41 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 67 → r ≠ 73 →
      r ≠ 74 → r ≠ 75 → r ≠ 66 → r ≠ 109 → r ≠ 110 → r ≠ 111 → s8.locals r = s.locals r := by
    intro r a b c d e f g h i j k l m n'
    simp [s8, s7, s6, s5, Locals.upd, k, l, m, n']
    exact hl4 r a b c d e f g h i j k
  have hmO : s8.mem ob = some O := by
    show mF2 ob = _
    rw [hoth2 ob (Ne.symm hrbob)]
    show mF1 ob = _
    rw [hoth1 ob hobnb hobpb, hm4]; exact hO
  have hmK : s8.mem kb = some K := by
    show mF2 kb = _
    rw [hoth2 kb (Ne.symm hrbkb)]
    show mF1 kb = _
    rw [hoth1 kb hkbnb hkbpb, hm4]; exact hK
  obtain ⟨mF3, hfanC, hOF, hKF, _⟩ :=
    fan_call_wired s8 ob oo kb ko n O K
      (by rw [hl8 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
      (by rw [hl8 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
      (by rw [hl8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
      hmO hmK hcnt hbk hkn hb0 hb1 hb2 (by omega) hn32 hobkb (by simpa [s8, s7, s6, s5] using hr4)
  have hret : StepCall run2dWiredProg { s8 with mem := mF3 } (.ret none) (.ret none)
      { s8 with mem := mF3 } := StepCall.lift StepF.retNone
  have hblk6 : RunsCall run2dWiredProg s8 (run2dWiredFunc.block 6) (.ret none) { s8 with mem := mF3 } := by
    show RunsCall run2dWiredProg s8 [.call none fid_fanTopScan #[0, 1, 2], .ret none] _ _
    exact RunsCall.step hfanC (RunsCall.stop (rest := []) hret (by simp))
  exact ⟨{ s8 with mem := mF3 },
    BlockRunsCall.jump hdis (BlockRunsCall.jump hA (BlockRunsCall.jump hB
      (BlockRunsCall.jump hblk5 (BlockRunsCall.ret hblk6)))), hOF, hKF⟩

end Obj.C0
