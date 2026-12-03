import Obj.C0.PolyTop
import Obj.C0.PolyN3Wire
import Obj.C0.PolyN4Wire
import Obj.C0.N3Compose

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! **Not the canonical top level.**  `unifiedProg` / `polyTopUFunc` is a second,
renumbered-fid layout kept as an independent cross-check (it proves the exact
n = 3 output, `poly_top_3U`) and as the home of the shared helpers
`getFunc_append_shift` / `getFunc_append_left`.  It has no n >= 5 branch.  The
canonical single-entry top level is `poly_top_refines_single` over
`polyTopProgAll` / `polyTopFuncAll` (`PolyTopAll.lean`). -/

theorem getFunc_append_shift {p q : Prog} {f : Nat} {fn : Func}
    (hf : q.getFunc f = some fn) : (p ++ q).getFunc (p.size + f) = some fn := by
  rw [Prog.getFunc] at hf ⊢
  rw [Array.getElem?_append_right (by omega)]
  simpa using hf

theorem getFunc_append_left {p q : Prog} {f : Nat} {fn : Func}
    (hl : f < p.size) (hf : p.getFunc f = some fn) : (p ++ q).getFunc f = some fn := by
  rw [Prog.getFunc] at hf ⊢
  rw [Array.getElem?_append_left hl]
  exact hf

def fid_n3CallableU : Nat := n4CallableProg.size + fid_n3Callable

def n3ComputeNoRetU : List Instr :=
  loadP2d6 ++
  [.call (some 16) (n4CallableProg.size + fid_orient2d_full) #[10, 11, 12, 13, 14, 15],
   .call (some 17) 9 #[16],
   .call (some 18) (n4CallableProg.size + fid_scale6_full) #[10, 11, 12, 13, 14, 15],
   .fbin 19 .mul .f64 18 18,
   .const 20 (.f64 relBits),
   .fbin 21 .mul .f64 19 20]

def n3FullFuncU : Func where
  params := #[0, 1, 2, 30]
  entry := 0
  blocks := #[
    ((n3ComputeNoRetU ++
      [.mov 6 17, .mov 7 21,
       .const 2 (.int IntTy.u32 0), .const 3 (.int IntTy.u32 1),
       .const 4 (.int IntTy.u32 2), .mov 5 30, .jump 1]) : List Instr).toArray,
    ([.call none 8 #[0, 1, 2, 3, 4], .jump 2] : List Instr).toArray,
    ([.fbin 31 .lt .f64 7 6, .branch 31 3 4] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusOK), .jump 5] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusDeg), .jump 5] : List Instr).toArray,
    ([.field 33 5 12, .store (.int IntTy.i32) 33 32, .ret none] : List Instr).toArray
  ]

def scale6FuncU : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.call (some 6) 9 #[0], .call (some 7) 9 #[1], .call (some 8) 9 #[2],
     .call (some 9) 9 #[3], .call (some 10) 9 #[4], .call (some 11) 9 #[5],
     .call (some 12) (n4CallableProg.size + fid_flatFmax) #[6, 7],
     .call (some 13) (n4CallableProg.size + fid_flatFmax) #[12, 8],
     .call (some 14) (n4CallableProg.size + fid_flatFmax) #[13, 9],
     .call (some 15) (n4CallableProg.size + fid_flatFmax) #[14, 10],
     .call (some 16) (n4CallableProg.size + fid_flatFmax) #[15, 11],
     .ret (some 16)].toArray]

def flatScaleProg2U : Prog := flatScaleProg1 ++ #[scale6FuncU]
def n3FullProgU : Prog := flatScaleProg2U ++ #[orient2dFunc, n3Func]
def n3CallableProgU : Prog := n3FullProgU ++ #[n3FullFuncU]

theorem flatScaleProg2U_size : flatScaleProg2U.size = flatScaleProg2.size := rfl
theorem n3FullProgU_size : n3FullProgU.size = n3FullProg.size := rfl

def fid_run2dTopU : Nat := n4CallableProg.size + n3CallableProgU.size + fid_run2dTop

def polyTopUFunc : Func where
  params := polyTopFunc.params ++ #[7]
  entry := 0
  blocks := ((polyTopFunc.blocks.set 5
    ([.mov 30 6, .call none fid_n3CallableU #[0, 1, 2, 30], .ret none].toArray)).set 3
    ([.mov 30 6, .mov 2 7, .call none fid_n4Callable n4TopFunc.params, .ret none].toArray)).set 6
    ([.call none fid_run2dTopU
      #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68],
      .ret none].toArray)

theorem polyTopUFunc_block5 : polyTopUFunc.block 5 =
    [Instr.mov 30 6, .call none fid_n3CallableU #[0, 1, 2, 30], .ret none] := rfl

def unifiedTail : Prog := run2dFullProg ++ #[polyDispatchFunc, polyTopUFunc]
def unifiedProg : Prog := n4CallableProg ++ (n3CallableProgU ++ unifiedTail)
def fid_polyTopU : Nat := n4CallableProg.size + (n3CallableProgU.size + (run2dFullProg.size + 1))

theorem n3FullFuncU_eq0 : n3FullFuncU.block 0 =
  (n3ComputeNoRetU ++ [.mov 6 17, .mov 7 21,
   .const 2 (.int IntTy.u32 0), .const 3 (.int IntTy.u32 1),
   .const 4 (.int IntTy.u32 2), .mov 5 30, .jump 1]) := rfl
theorem n3FullFuncU_eq1 : n3FullFuncU.block 1 = [.call none 8 #[0, 1, 2, 3, 4], .jump 2] := rfl
theorem n3FullFuncU_eq2 : n3FullFuncU.block 2 = [.fbin 31 .lt .f64 7 6, .branch 31 3 4] := rfl
theorem n3FullFuncU_eq3 : n3FullFuncU.block 3 = [.const 32 (.int IntTy.i32 polyStatusOK), .jump 5] := rfl
theorem n3FullFuncU_eq4 : n3FullFuncU.block 4 = [.const 32 (.int IntTy.i32 polyStatusDeg), .jump 5] := rfl
theorem n3FullFuncU_eq5 : n3FullFuncU.block 5 = [.field 33 5 12, .store (.int IntTy.i32) 33 32, .ret none] := rfl

theorem n3CallableU_getFunc :
    n3CallableProgU.getFunc fid_n3Callable = some n3FullFuncU := by
  unfold fid_n3Callable
  rw [← n3FullProgU_size]
  simp [n3CallableProgU, Prog.getFunc]

theorem tail_run2d_getFunc : unifiedTail.getFunc fid_run2dTop = some run2dTopFunc := by
  apply getFunc_append_left
  · simp [fid_run2dTop, run2dFullProg, run2dScanProg, fid_run2dTopScan, fid_fanTopScan, blockedScanProg, pointInTriProg, earMemLoopProg, earOneIterProg, earClipStepProg]
  · exact fid_run2dTop_scan_correct

theorem tail_polyTop_getFunc :
    unifiedTail.getFunc (run2dFullProg.size + 1) = some polyTopUFunc := by
  simp [unifiedTail, Prog.getFunc, Array.getElem?_append_right]

theorem fid_n4CallableU_correct :
    unifiedProg.getFunc fid_n4Callable = some n4TopFunc := by
  apply getFunc_append_left
  · simp [fid_n4Callable, unifiedProg, n4CallableProg]
  · simp [unifiedProg, n4CallableProg, fid_n4Callable, Prog.getFunc]

theorem fid_n3CallableU_correct :
    unifiedProg.getFunc fid_n3CallableU = some n3FullFuncU := by
  have h : (n3CallableProgU ++ unifiedTail).getFunc fid_n3Callable = some n3FullFuncU :=
    getFunc_append_left (by unfold fid_n3Callable; rw [← n3FullProgU_size]; simp [n3CallableProgU]) n3CallableU_getFunc
  simpa [unifiedProg, fid_n3CallableU, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h)

theorem fid_run2dTopU_correct :
    unifiedProg.getFunc fid_run2dTopU = some run2dTopFunc := by
  have h1 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + fid_run2dTop) = some run2dTopFunc :=
    getFunc_append_shift tail_run2d_getFunc
  simpa [unifiedProg, fid_run2dTopU, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h1)

theorem fid_orient2dU_correct :
    unifiedProg.getFunc (n4CallableProg.size + fid_orient2d_full) = some orient2dFunc := by
  have h0 : n3FullProgU.getFunc fid_orient2d_full = some orient2dFunc := by
    unfold fid_orient2d_full
    rw [← flatScaleProg2U_size]
    simp [n3FullProgU, Prog.getFunc, Array.getElem?_append_right]
  have hl0 : fid_orient2d_full < n3FullProgU.size := by
    simp [fid_orient2d_full, flatScaleProg2, flatScaleProg1, n3CallableProgU, n3FullProgU, flatScaleProg2U] <;> omega
  have h1 : n3CallableProgU.getFunc fid_orient2d_full = some orient2dFunc :=
    getFunc_append_left hl0 h0
  have hl1 : fid_orient2d_full < n3CallableProgU.size := by
    simp [fid_orient2d_full, flatScaleProg2, flatScaleProg1, n3CallableProgU, n3FullProgU, flatScaleProg2U] <;> omega
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc fid_orient2d_full = some orient2dFunc :=
    getFunc_append_left hl1 h1
  simpa [unifiedProg] using (getFunc_append_shift (p := n4CallableProg) h2)

theorem fid_scale6U_correct :
    unifiedProg.getFunc (n4CallableProg.size + fid_scale6_full) = some scale6FuncU := by
  have h0 : n3FullProgU.getFunc fid_scale6_full = some scale6FuncU := by
    simp [n3FullProgU, flatScaleProg2U, flatScaleProg1, fid_scale6_full, fid_scale6, Prog.getFunc, Array.getElem?_append_right]
  have hl0 : fid_scale6_full < n3FullProgU.size := by
    simp [fid_scale6_full, n3CallableProgU, n3FullProgU, flatScaleProg2U, flatScaleProg1] <;> omega
  have h1 : n3CallableProgU.getFunc fid_scale6_full = some scale6FuncU :=
    getFunc_append_left hl0 h0
  have hl1 : fid_scale6_full < n3CallableProgU.size := by
    simp [fid_scale6_full, n3CallableProgU, n3FullProgU, flatScaleProg2U, flatScaleProg1] <;> omega
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc fid_scale6_full = some scale6FuncU :=
    getFunc_append_left hl1 h1
  simpa [unifiedProg] using (getFunc_append_shift (p := n4CallableProg) h2)

theorem blockRunsCall_prog_to_unified {s fn l o s'}
    (h : BlockRunsCall prog s fn l o s') : BlockRunsCall unifiedProg s fn l o s' := by
  have h1 : BlockRunsCall gtProg s fn l o s' :=
    blockRunsCall_weaken_append (p := prog) (q := #[gtFunc]) h
  have h2 : BlockRunsCall n4DecisionProg s fn l o s' :=
    blockRunsCall_weaken_append (p := gtProg) (q := #[combineFunc]) h1
  have h3 : BlockRunsCall d02Prog s fn l o s' :=
    blockRunsCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) h2
  have h4 : BlockRunsCall n4SplitProg s fn l o s' :=
    blockRunsCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc]) h3
  have h5 : BlockRunsCall n4BridgeProg s fn l o s' :=
    blockRunsCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc]) h4
  have h6 : BlockRunsCall n4TopProg s fn l o s' :=
    blockRunsCall_weaken_append (p := n4BridgeProg)
      (q := #[orient2dFunc, n4BridgeFunc, diagTieFunc]) h5
  have h7 : BlockRunsCall n4CallableProg s fn l o s' :=
    blockRunsCall_weaken_append (p := n4TopProg) (q := #[n4TopFunc]) h6
  exact blockRunsCall_weaken_append (p := n4CallableProg)
    (q := n3CallableProgU ++ unifiedTail) h7

theorem stepCall_weaken_prog_to_unified {s ins o s'} (h : StepCall prog s ins o s') :
    StepCall unifiedProg s ins o s' := by
  have h1 := stepCall_weaken_append (p := prog) (q := #[gtFunc]) h
  have h2 := stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) h1
  have h3 := stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) h2
  have h4 := stepCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc]) h3
  have h5 := stepCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc]) h4
  have h6 := stepCall_weaken_append (p := n4BridgeProg)
    (q := #[orient2dFunc, n4BridgeFunc, diagTieFunc]) h5
  have h7 := stepCall_weaken_append (p := n4TopProg) (q := #[n4TopFunc]) h6
  exact stepCall_weaken_append (p := n4CallableProg)
    (q := n3CallableProgU ++ unifiedTail) h7

theorem runsCall_weaken_prog_to_unified {s xs o s'} (h : RunsCall prog s xs o s') :
    RunsCall unifiedProg s xs o s' := by
  have h1 := runsCall_weaken_append (p := prog) (q := #[gtFunc]) h
  have h2 := runsCall_weaken_append (p := gtProg) (q := #[combineFunc]) h1
  have h3 := runsCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) h2
  have h4 := runsCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc]) h3
  have h5 := runsCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc]) h4
  have h6 := runsCall_weaken_append (p := n4BridgeProg)
    (q := #[orient2dFunc, n4BridgeFunc, diagTieFunc]) h5
  have h7 := runsCall_weaken_append (p := n4TopProg) (q := #[n4TopFunc]) h6
  exact runsCall_weaken_append (p := n4CallableProg)
    (q := n3CallableProgU ++ unifiedTail) h7

theorem orient2d_full_call_summaryU (s : State) (dst r0 r1 r2 r3 r4 r5 : Reg)
    (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals r0 = some (.f64 a0))
    (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0))
    (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0))
    (h5 : s.locals r5 = some (.f64 c1)) :
    StepCall unifiedProg s
      (.call (some dst) (n4CallableProg.size + fid_orient2d_full) #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)) } := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hrun2 : BlockRunsCall unifiedProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF :=
    blockRunsCall_prog_to_unified hrun
  have hstep := StepCall.callSome (p := unifiedProg) (dst := dst)
    (f := n4CallableProg.size + fid_orient2d_full)
    (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := orient2dFunc)
    (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) fid_orient2dU_correct rfl hrun2
  simpa [frame, hmem] using hstep

theorem fid_flatFmaxU_correct :
    unifiedProg.getFunc (n4CallableProg.size + fid_flatFmax) = some flatFmaxFunc := by
  have h0 : flatScaleProg1.getFunc fid_flatFmax = some flatFmaxFunc := by
    simp [flatScaleProg1, fid_flatFmax, Prog.getFunc]
  have h1 : flatScaleProg2U.getFunc fid_flatFmax = some flatFmaxFunc :=
    getFunc_append_left (by simp [fid_flatFmax, flatScaleProg1]) h0
  have h2 : n3FullProgU.getFunc fid_flatFmax = some flatFmaxFunc :=
    getFunc_append_left (by simp [fid_flatFmax, flatScaleProg2U, flatScaleProg1]; omega) h1
  have h3 : n3CallableProgU.getFunc fid_flatFmax = some flatFmaxFunc :=
    getFunc_append_left (by simp [fid_flatFmax, n3FullProgU, flatScaleProg2U, flatScaleProg1]) h2
  have h4 : (n3CallableProgU ++ unifiedTail).getFunc fid_flatFmax = some flatFmaxFunc :=
    getFunc_append_left (by simp [fid_flatFmax, n3CallableProgU, n3FullProgU, flatScaleProg2U, flatScaleProg1]) h3
  simpa [unifiedProg] using (getFunc_append_shift (p := n4CallableProg) h4)

theorem flatFmax_call_summaryU (s : State) (dst r1 r2 : Reg) (x y : Nat)
    (h1 : s.locals r1 = some (.f64 x))
    (h2 : s.locals r2 = some (.f64 y)) :
    StepCall unifiedProg s (.call (some dst) (n4CallableProg.size + fid_flatFmax) #[r1, r2]) .normal
      { s with locals := s.locals.upd dst (.f64 (flatFmax x y)) } := by
  let vs : Array Val := #[.f64 x, .f64 y]
  let frame : State := ⟨frameLocals flatFmaxFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 x) := by
    simp [frame, vs, flatFmaxFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 y) := by
    simp [frame, vs, flatFmaxFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases hlt : Float.lt (Memory.f64Of y) (Memory.f64Of x) = true
  · -- x >= y, return x (reg 0)
    let c1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
    have hbin : StepF unifiedProg frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 1)
      · exact hf0
      · exact hf1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF unifiedProg c1 (.branch 2 1 2) (.jump 1) c1 := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF unifiedProg c1 (.ret (some 0)) (.ret (some (.f64 x))) c1 := by
      apply StepF.retSome
      simp [c1, Locals.upd, hf0]
    have hrun : BlockRunsCall unifiedProg frame flatFmaxFunc 0
        (.ret (some (.f64 x))) c1 := by
      unfold flatFmaxFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.stop (StepCall.lift hret) (by simp)))
    have hf : unifiedProg.getFunc (n4CallableProg.size + fid_flatFmax) = some flatFmaxFunc := by
      change (prog ++ #[flatFmaxFunc])[prog.size]? = some flatFmaxFunc
      simp
    have hstep := StepCall.callSome (p := unifiedProg) (dst := dst) (f := (n4CallableProg.size + fid_flatFmax))
      (args := #[r1, r2]) (vs := vs) (fn := flatFmaxFunc) (v := .f64 x) (s' := c1)
      (by simp [readArgs, vs, h1, h2]) hf rfl hrun
    simpa [frame, flatFmax, hlt] using hstep
  · -- y > x, return y (reg 1)
    let c1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
    have hbin : StepF unifiedProg frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 0)
      · exact hf0
      · exact hf1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF unifiedProg c1 (.branch 2 1 2) (.jump 2) c1 := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF unifiedProg c1 (.ret (some 1)) (.ret (some (.f64 y))) c1 := by
      apply StepF.retSome
      simp [c1, Locals.upd, hf1]
    have hrun : BlockRunsCall unifiedProg frame flatFmaxFunc 0
        (.ret (some (.f64 y))) c1 := by
      unfold flatFmaxFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.stop (StepCall.lift hret) (by simp)))
    have hf : unifiedProg.getFunc (n4CallableProg.size + fid_flatFmax) = some flatFmaxFunc := by
      change (prog ++ #[flatFmaxFunc])[prog.size]? = some flatFmaxFunc
      simp
    have hstep := StepCall.callSome (p := unifiedProg) (dst := dst) (f := (n4CallableProg.size + fid_flatFmax))
      (args := #[r1, r2]) (vs := vs) (fn := flatFmaxFunc) (v := .f64 y) (s' := c1)
      (by simp [readArgs, vs, h1, h2]) hf rfl hrun
    simpa [frame, flatFmax, hlt] using hstep

theorem fid_polyTopU_correct :
    unifiedProg.getFunc fid_polyTopU = some polyTopUFunc := by
  have h1 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + run2dFullProg.size + 1) = some polyTopUFunc :=
    getFunc_append_shift tail_polyTop_getFunc
  simpa [unifiedProg, fid_polyTopU, unifiedTail, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h1)

theorem scale6_call_summaryU (s : State) (dst r0 r1 r2 r3 r4 r5 : Reg)
    (a b c d e f : Nat)
    (h0 : s.locals r0 = some (.f64 a))
    (h1 : s.locals r1 = some (.f64 b))
    (h2 : s.locals r2 = some (.f64 c))
    (h3 : s.locals r3 = some (.f64 d))
    (h4 : s.locals r4 = some (.f64 e))
    (h5 : s.locals r5 = some (.f64 f))
    (hro : s.ro = false) :
    StepCall unifiedProg s (.call (some dst) (n4CallableProg.size + fid_scale6_full) #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (scale6 a b c d e f)) } := by
  dsimp [scale6]
  let vs : Array Val := #[.f64 a, .f64 b, .f64 c, .f64 d, .f64 e, .f64 f]
  let frame : State := ⟨frameLocals scale6FuncU.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a) := by
    simp [frame, vs, scale6FuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 b) := by
    simp [frame, vs, scale6FuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 c) := by
    simp [frame, vs, scale6FuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 d) := by
    simp [frame, vs, scale6FuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 e) := by
    simp [frame, vs, scale6FuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 f) := by
    simp [frame, vs, scale6FuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfro : frame.ro = false := by simp [frame, hro]
  -- six dabs calls
  have hD2 (sS : State) (r : Reg) (v : Nat)
      (hv : sS.locals r = some (.f64 v)) (hroS : sS.ro = false) :
      StepCall unifiedProg sS (.call (some (r + 6)) 9 #[r]) .normal
        { sS with locals := sS.locals.upd (r + 6) (.f64 (dabsM v)) } := by
    have hbase := tobj_dabs_call_summary sS (r + 6) r v hv hroS
    exact stepCall_weaken_prog_to_unified hbase
  let s6 := { frame with locals := frame.locals.upd 6 (.f64 (dabsM a)) }
  let s7 := { s6 with locals := s6.locals.upd 7 (.f64 (dabsM b)) }
  let s8 := { s7 with locals := s7.locals.upd 8 (.f64 (dabsM c)) }
  let s9 := { s8 with locals := s8.locals.upd 9 (.f64 (dabsM d)) }
  let s10 := { s9 with locals := s9.locals.upd 10 (.f64 (dabsM e)) }
  let s11 := { s10 with locals := s10.locals.upd 11 (.f64 (dabsM f)) }
  have hDa : StepCall unifiedProg frame (.call (some 6) 9 #[0]) .normal s6 := by
    simpa [s6] using hD2 frame 0 a hf0 hfro
  have hDb : StepCall unifiedProg s6 (.call (some 7) 9 #[1]) .normal s7 := by
    have h1s : s6.locals 1 = some (.f64 b) := by simp [s6, Locals.upd, hf1]
    have hroS : s6.ro = false := by simp [s6, hfro]
    simpa [s7] using hD2 s6 1 b h1s hroS
  have hDc : StepCall unifiedProg s7 (.call (some 8) 9 #[2]) .normal s8 := by
    have h2s : s7.locals 2 = some (.f64 c) := by simp [s7, s6, Locals.upd, hf2]
    have hroS : s7.ro = false := by simp [s7, s6, hfro]
    simpa [s8] using hD2 s7 2 c h2s hroS
  have hDd : StepCall unifiedProg s8 (.call (some 9) 9 #[3]) .normal s9 := by
    have h3s : s8.locals 3 = some (.f64 d) := by simp [s8, s7, s6, Locals.upd, hf3]
    have hroS : s8.ro = false := by simp [s8, s7, s6, hfro]
    simpa [s9] using hD2 s8 3 d h3s hroS
  have hDe : StepCall unifiedProg s9 (.call (some 10) 9 #[4]) .normal s10 := by
    have h4s : s9.locals 4 = some (.f64 e) := by simp [s9, s8, s7, s6, Locals.upd, hf4]
    have hroS : s9.ro = false := by simp [s9, s8, s7, s6, hfro]
    simpa [s10] using hD2 s9 4 e h4s hroS
  have hDf : StepCall unifiedProg s10 (.call (some 11) 9 #[5]) .normal s11 := by
    have h5s : s10.locals 5 = some (.f64 f) := by simp [s10, s9, s8, s7, s6, Locals.upd, hf5]
    have hroS : s10.ro = false := by simp [s10, s9, s8, s7, s6, hfro]
    simpa [s11] using hD2 s10 5 f h5s hroS
  -- five flatFmax calls
  have hM (sS : State) (dst ra rb : Reg) (x y : Nat)
      (ha : sS.locals ra = some (.f64 x)) (hb : sS.locals rb = some (.f64 y)) :
      StepCall unifiedProg sS (.call (some dst) (n4CallableProg.size + fid_flatFmax) #[ra, rb]) .normal
        { sS with locals := sS.locals.upd dst (.f64 (flatFmax x y)) } := by
    have hbase := flatFmax_call_summaryU sS dst ra rb x y ha hb
    exact hbase
  have hM1 := hM s11 12 6 7 (dabsM a) (dabsM b) (by simp [s11, s10, s9, s8, s7, s6, Locals.upd]) (by simp [s11, s10, s9, s8, s7, Locals.upd])
  let s12 := { s11 with locals := s11.locals.upd 12 (.f64 (flatFmax (dabsM a) (dabsM b))) }
  have hM2 := hM s12 13 12 8 (flatFmax (dabsM a) (dabsM b)) (dabsM c) (by simp [s12, Locals.upd]) (by simp [s12, s11, s10, s9, s8, Locals.upd])
  let s13 := { s12 with locals := s12.locals.upd 13 (.f64 (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c))) }
  have hM3 := hM s13 14 13 9 (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c)) (dabsM d) (by simp [s13, Locals.upd]) (by simp [s13, s12, s11, s10, s9, Locals.upd])
  let s14 := { s13 with locals := s13.locals.upd 14 (.f64 (flatFmax (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c)) (dabsM d))) }
  have hM4 := hM s14 15 14 10 (flatFmax (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c)) (dabsM d)) (dabsM e) (by simp [s14, Locals.upd]) (by simp [s14, s13, s12, s11, s10, Locals.upd])
  let s15 := { s14 with locals := s14.locals.upd 15 (.f64 (flatFmax (flatFmax (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c)) (dabsM d)) (dabsM e))) }
  have hM5 := hM s15 16 15 11 (flatFmax (flatFmax (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c)) (dabsM d)) (dabsM e)) (dabsM f) (by simp [s15, Locals.upd]) (by simp [s15, s14, s13, s12, s11, Locals.upd])
  let s16 := { s15 with locals := s15.locals.upd 16 (.f64 (flatFmax (flatFmax (flatFmax (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c)) (dabsM d)) (dabsM e)) (dabsM f))) }
  have hret : StepCall unifiedProg s16 (.ret (some 16))
      (.ret (some (.f64 (scale6 a b c d e f)))) s16 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, scale6, Locals.upd]
  have hrun : BlockRunsCall unifiedProg frame scale6FuncU 0
      (.ret (some (.f64 (scale6 a b c d e f)))) s16 := by
    unfold scale6FuncU
    exact BlockRunsCall.ret (RunsCall.step hDa (RunsCall.step hDb (RunsCall.step hDc
      (RunsCall.step hDd (RunsCall.step hDe (RunsCall.step hDf
      (RunsCall.step hM1 (RunsCall.step hM2 (RunsCall.step hM3
      (RunsCall.step hM4 (RunsCall.step hM5 (RunsCall.stop hret (by simp)))))))))))))
  have hf : unifiedProg.getFunc (n4CallableProg.size + fid_scale6_full) = some scale6FuncU :=
    fid_scale6U_correct
  have hstep := StepCall.callSome (p := unifiedProg) (dst := dst) (f := (n4CallableProg.size + fid_scale6_full))
    (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := scale6FuncU)
    (v := .f64 (scale6 a b c d e f)) (s' := s16)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) hf rfl hrun
  simpa [scale6, frame, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, Locals.upd] using hstep


theorem n3_compute_prefix_refinesU (s : State) (wb wo : Nat) (W : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (hW : s.mem wb = some W)
    (hlen : wo + 48 ≤ W.length)
    (hro : s.ro = false) :
    ∃ sF, RunsCall unifiedProg s n3ComputeNoRetU .normal sF ∧
      sF.locals 17 = some (.f64
        (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))) ∧
      sF.locals 21 = some (.f64
        (nwMul (nwMul (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
          (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) relBits)) ∧
      (∀ r, r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
        r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 →
        sF.locals r = s.locals r) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro := by
  obtain ⟨u1, hload, hl10, hl11, hl12, hl13, hl14, hl15, huW, huro, hlother, hmemLoad, hroLoad⟩ :=
    load_p2d6_refines s wb wo W h2 hW hlen hro
  have hload2 : RunsCall unifiedProg s loadP2d6 .normal u1 :=
    runsCall_weaken_prog_to_unified hload
  -- orient2d
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc2 := nwMul sc sc
  let th := nwMul sc2 relBits
  let u2 := { u1 with locals := u1.locals.upd 16 (.f64
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) }
  have hcallO := orient2d_full_call_summaryU u1 16 10 11 12 13 14 15
      (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
      hl10 hl11 hl12 hl13 hl14 hl15
  have hlocO : u2.locals 16 = some (.f64
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) := by simp [u2, Locals.upd]
  -- dabs
  have hcallD : StepCall unifiedProg u2 (.call (some 17) 9 #[16]) .normal
      { u2 with locals := u2.locals.upd 17 (.f64
          (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
            (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))) } := by
    have hbase := tobj_dabs_call_summary u2 17 16
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
      (by rw [hlocO]) (by rw [huro]; exact hro)
    exact stepCall_weaken_prog_to_unified hbase
  let u3 := { u2 with locals := u2.locals.upd 17 (.f64 ar) }
  -- scale6
  have hcallS : StepCall unifiedProg u3 (.call (some 18) (n4CallableProg.size + fid_scale6_full) #[10,11,12,13,14,15])
      .normal { u3 with locals := u3.locals.upd 18 (.f64
        (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) } := by
    have hbase := scale6_call_summaryU u3 18 10 11 12 13 14 15
      (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
      (by
        change u1.locals 10 = some (.f64 (pf64d W wo 0))
        exact hl10)
      (by
        change u1.locals 11 = some (.f64 (pf64d W wo 8))
        exact hl11)
      (by
        change u1.locals 12 = some (.f64 (pf64d W wo 16))
        exact hl12)
      (by
        change u1.locals 13 = some (.f64 (pf64d W wo 24))
        exact hl13)
      (by
        change u1.locals 14 = some (.f64 (pf64d W wo 32))
        exact hl14)
      (by
        change u1.locals 15 = some (.f64 (pf64d W wo 40))
        exact hl15)
      (by rw [huro, hro])
    exact hbase
  let u4 := { u3 with locals := u3.locals.upd 18 (.f64 sc) }
  let u5 := { u4 with locals := u4.locals.upd 19 (.f64 sc2) }
  have hmul1 : StepCall unifiedProg u4 (.fbin 19 .mul .f64 18 18) .normal u5 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 sc) (vb := .f64 sc) (v := .f64 sc2)
    · simp [u5, u4, Locals.upd]
    · simp [u5, u4, Locals.upd]
    · simp [sc2, nwMul, Memory.evalFBin]
  let u6 := { u5 with locals := u5.locals.upd 20 (.f64 relBits) }
  have hc20 : StepCall unifiedProg u5 (.const 20 (.f64 relBits)) .normal u6 :=
    StepCall.lift StepF.const
  let u7 := { u6 with locals := u6.locals.upd 21 (.f64 th) }
  have hmul2 : StepCall unifiedProg u6 (.fbin 21 .mul .f64 19 20) .normal u7 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 sc2) (vb := .f64 relBits) (v := .f64 th)
    · simp [u7, u6, u5, Locals.upd]
    · simp [u7, u6, Locals.upd]
    · simp [th, nwMul, Memory.evalFBin]
  have hret : StepCall unifiedProg u7 (.ret none) (.ret none) u7 := StepCall.lift StepF.retNone
  have hrun : RunsCall unifiedProg s n3ComputeNoRetU .normal u7 := by
    unfold n3ComputeNoRetU
    exact RunsCall.append_normal hload2
      (RunsCall.step hcallO (RunsCall.step hcallD (RunsCall.step hcallS
      (RunsCall.step hmul1 (RunsCall.step hc20 (RunsCall.step hmul2 RunsCall.nil))))))
  refine ⟨u7, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · change u7.locals 17 = some (.f64 ar)
    simp [u7, u6, u5, u4, u3, Locals.upd]
  · change u7.locals 21 = some (.f64 th)
    simp [u7, u6, Locals.upd]
  · intro r hr8 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21
    simp [u7, u6, u5, u4, u3, u2, Locals.upd, hr16, hr17, hr18, hr19, hr20, hr21]
    exact hlother r hr8 hr10 hr11 hr12 hr13 hr14 hr15
  · rw [show u7.mem = u1.mem by simp [u7, u6, u5, u4, u3, u2]]
    exact hmemLoad
  · rw [show u7.ro = u1.ro by simp [u7, u6, u5, u4, u3, u2]]
    exact hroLoad



theorem n3_setup_refinesU (s : State) (wb wo rb rof : Nat) (W R : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
    (hW : s.mem wb = some W)
    (hR : s.mem rb = some R)
    (hWlen : wo + 48 ≤ W.length)
    (hro : s.ro = false) :
    let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
    let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
    let th := nwMul (nwMul sc sc) relBits
    ∃ sF, RunsCall unifiedProg s (n3FullFuncU.block 0) (.jump 1) sF ∧
      sF.locals 0 = s.locals 0 ∧
      sF.locals 1 = s.locals 1 ∧
      sF.locals 2 = some (.int IntTy.u32 0) ∧
      sF.locals 3 = some (.int IntTy.u32 1) ∧
      sF.locals 4 = some (.int IntTy.u32 2) ∧
      sF.locals 5 = some (.ptr rb rof) ∧
      sF.locals 6 = some (.f64 ar) ∧
      sF.locals 7 = some (.f64 th) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro := by
  dsimp only
  obtain ⟨u1, hrunC, h17, h21, hlother, hmemC, hroC⟩ :=
    n3_compute_prefix_refinesU s wb wo W h2 hW hWlen hro
  have hlreg (r : Nat) (hr8 : r ≠ 8) (hr10 : r ≠ 10) (hr11 : r ≠ 11)
      (hr12 : r ≠ 12) (hr13 : r ≠ 13) (hr14 : r ≠ 14) (hr15 : r ≠ 15)
      (hr16 : r ≠ 16) (hr17 : r ≠ 17) (hr18 : r ≠ 18) (hr19 : r ≠ 19)
      (hr20 : r ≠ 20) (hr21 : r ≠ 21) : u1.locals r = s.locals r :=
    hlother r hr8 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21
  have hl0 : u1.locals 0 = s.locals 0 := by apply hlreg <;> decide
  have hl1 : u1.locals 1 = s.locals 1 := by apply hlreg <;> decide
  have hl30 : u1.locals 30 = s.locals 30 := by apply hlreg <;> decide
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let th := nwMul (nwMul sc sc) relBits
  let u2 := { u1 with locals := (u1.locals.upd 6 (.f64 ar)).upd 7 (.f64 th) }
  have hmov6 : StepCall unifiedProg u1 (.mov 6 17) .normal
      { u1 with locals := u1.locals.upd 6 (.f64 ar) } := by
    apply StepCall.lift
    apply StepF.mov
    rw [h17]
  have hmov7 : StepCall unifiedProg { u1 with locals := u1.locals.upd 6 (.f64 ar) }
      (.mov 7 21) .normal u2 := by
    apply StepCall.lift
    apply StepF.mov
    simp [u2, Locals.upd]
    exact h21
  let u3 := { u2 with locals := (u2.locals.upd 2 (.int IntTy.u32 0)).upd 3 (.int IntTy.u32 1) }
  let u4 := { u3 with locals := u3.locals.upd 4 (.int IntTy.u32 2) }
  let u5 := { u4 with locals := u4.locals.upd 5 (.ptr rb rof) }
  have hc2 : StepCall unifiedProg u2 (.const 2 (.int IntTy.u32 0)) .normal
      { u2 with locals := u2.locals.upd 2 (.int IntTy.u32 0) } := StepCall.lift StepF.const
  have hc3 : StepCall unifiedProg { u2 with locals := u2.locals.upd 2 (.int IntTy.u32 0) }
      (.const 3 (.int IntTy.u32 1)) .normal u3 := StepCall.lift StepF.const
  have hc4 : StepCall unifiedProg u3 (.const 4 (.int IntTy.u32 2)) .normal u4 :=
    StepCall.lift StepF.const
  have hmov5 : StepCall unifiedProg u4 (.mov 5 30) .normal u5 := by
    apply StepCall.lift
    apply StepF.mov
    rw [show u4.locals 30 = u1.locals 30 by simp [u4, u3, u2, Locals.upd], hl30]
    exact h30
  have hj1 : StepCall unifiedProg u5 (.jump 1) (.jump 1) u5 :=
    StepCall.lift (StepF.jump (target := 1))
  have hrun : RunsCall unifiedProg s (n3FullFuncU.block 0) (.jump 1) u5 := by
    rw [n3FullFuncU_eq0]
    exact RunsCall.append_normal hrunC (RunsCall.step hmov6 (RunsCall.step hmov7
      (RunsCall.step hc2 (RunsCall.step hc3 (RunsCall.step hc4
      (RunsCall.step hmov5 (RunsCall.stop hj1 (by simp))))))))
  refine ⟨u5, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show u5.locals 0 = u1.locals 0 by simp [u5, u4, u3, u2, Locals.upd]]
    exact hl0
  · rw [show u5.locals 1 = u1.locals 1 by simp [u5, u4, u3, u2, Locals.upd]]
    exact hl1
  · simp [u5, u4, u3, Locals.upd]
  · rfl
  · rfl
  · simp [u5, Locals.upd, h30]
  · rfl
  · rfl
  · rw [show u5.mem = u1.mem by simp [u5, u4, u3, u2]]
    exact hmemC
  · rw [show u5.ro = u1.ro by simp [u5, u4, u3, u2]]
    exact hroC



theorem n3_full_refinesU
    (s : State) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block)
    (k : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
    let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
    let th := nwMul (nwMul sc sc) relBits
    ∃ sF, BlockRunsCall unifiedProg s n3FullFuncU 0 (.ret none) sF ∧
      sF.mem ob = some (let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
        let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
        splice O2 (oo + emitI2 k * 4) (encodeLE 4 2)) ∧
      sF.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
      sF.mem rb = some (splice R (rof + 12) (encodeLE 4 (n3Status ar th))) := by
  dsimp only
  obtain ⟨u, hrunSetup, hloc0, hloc1, hloc2, hloc3, hloc4, hloc5, hloc6, hloc7, hmemU, hroU⟩ :=
    n3_setup_refinesU s wb wo rb rof W R h2 h30 hW hR hWlen hro
  have hOu : u.mem ob = some O := by rw [hmemU]; exact hO
  have hKu : u.mem kb = some K := by rw [hmemU]; exact hK
  have hloadU : Memory.load u.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k) := by rw [hmemU]; exact hload
  have h0u : u.locals 0 = some (.ptr ob oo) := by rw [hloc0]; exact h0
  have h1u : u.locals 1 = some (.ptr kb ko) := by rw [hloc1]; exact h1
  obtain ⟨e1, hemit, hO3, hK1, hlocE, hroE, hmemE⟩ :=
    emit_call_summary u ob oo kb ko 0 1 2 k O K
      h0u h1u hloc2 hloc3 hloc4 hOu hKu hloadU
      hb0 hb1 hb2 hbk hneOK (by rw [hroU]; exact hro)
  have hemit2 : StepCall unifiedProg u (.call none 8 #[0, 1, 2, 3, 4]) .normal e1 := by
    exact stepCall_weaken_prog_to_unified hemit
  have hj2 : StepCall unifiedProg e1 (.jump 2) (.jump 2) e1 :=
    StepCall.lift (StepF.jump (target := 2))
  have hb1run : RunsCall unifiedProg u (n3FullFuncU.block 1) (.jump 2) e1 := by
    rw [n3FullFuncU_eq1]
    exact RunsCall.step hemit2 (RunsCall.stop hj2 (by simp))
  -- test
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let th := nwMul (nwMul sc sc) relBits
  by_cases hlt : Float.lt (Memory.f64Of th) (Memory.f64Of ar) = true
  · let e2 := { e1 with locals := e1.locals.upd 31 (.int IntTy.i32 1) }
    have hbin : StepCall unifiedProg e1 (.fbin 31 .lt .f64 7 6) .normal e2 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 th) (vb := .f64 ar) (v := .int IntTy.i32 1)
      · rw [hlocE]; exact hloc7
      · rw [hlocE]; exact hloc6
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepCall unifiedProg e2 (.branch 31 3 4) (.jump 3) e2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [e2, Locals.upd]
      · simp [Memory.truthy]
    have hb2run : RunsCall unifiedProg e1 (n3FullFuncU.block 2) (.jump 3) e2 := by
      rw [n3FullFuncU_eq2]
      exact RunsCall.step hbin (RunsCall.stop hbr (by simp))
    let e3 := { e2 with locals := e2.locals.upd 32 (.int IntTy.i32 polyStatusOK) }
    have hc32 : StepCall unifiedProg e2 (.const 32 (.int IntTy.i32 polyStatusOK)) .normal e3 :=
      StepCall.lift StepF.const
    have hj5 : StepCall unifiedProg e3 (.jump 5) (.jump 5) e3 :=
      StepCall.lift (StepF.jump (target := 5))
    have hb3run : RunsCall unifiedProg e2 (n3FullFuncU.block 3) (.jump 5) e3 := by
      rw [n3FullFuncU_eq3]
      exact RunsCall.step hc32 (RunsCall.stop hj5 (by simp))
    have hRe : e3.mem rb = some R := by
      have hE1R : e1.mem rb = u.mem rb := hmemE rb (Ne.symm hneOR) (Ne.symm hneKR)
      rw [show e3.mem rb = e1.mem rb by simp [e3, e2], hE1R, hmemU]
      exact hR
    have hroE' : e3.ro = false := by
      rw [show e3.ro = e1.ro by rfl, hroE, hroU]
      exact hro
    obtain ⟨w, hwrite0, hRf, hmemW⟩ :=
      write_status32_refines e3 rb rof polyStatusOK R
        (by
          rw [show e3.locals 5 = e1.locals 5 by simp [e3, e2, Locals.upd]]
          rw [hlocE]
          exact hloc5)
        (by simp [e3, Locals.upd]) hRe hRoff hroE'
    have hwrite : RunsCall unifiedProg e3
        [.field 33 5 12, .store (.int IntTy.i32) 33 32] .normal w :=
      runsCall_weaken_prog_to_unified hwrite0
    have hret0 : StepCall prog w (.ret none) (.ret none) w := StepCall.lift StepF.retNone
    have hret : StepCall unifiedProg w (.ret none) (.ret none) w :=
      stepCall_weaken_prog_to_unified hret0
    have hb5run : RunsCall unifiedProg e3 (n3FullFuncU.block 5) (.ret none) w := by
      rw [n3FullFuncU_eq5]
      exact RunsCall.append_normal hwrite (RunsCall.stop hret (by simp))
    refine ⟨w, BlockRunsCall.jump hrunSetup (BlockRunsCall.jump hb1run
      (BlockRunsCall.jump hb2run (BlockRunsCall.jump hb3run
      (BlockRunsCall.ret hb5run)))), ?_, ?_, ?_⟩
    · have hw : w.mem ob = e3.mem ob := hmemW ob hneOR
      rw [hw]
      rw [show e3.mem ob = e1.mem ob by simp [e3, e2]]
      exact hO3
    · have hw : w.mem kb = e3.mem kb := hmemW kb hneKR
      rw [hw]
      rw [show e3.mem kb = e1.mem kb by simp [e3, e2]]
      exact hK1
    · have hs : n3Status ar th = polyStatusOK := by simp [n3Status, hlt]
      rw [hs]
      exact hRf
  · let e2 := { e1 with locals := e1.locals.upd 31 (.int IntTy.i32 0) }
    have hbin : StepCall unifiedProg e1 (.fbin 31 .lt .f64 7 6) .normal e2 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 th) (vb := .f64 ar) (v := .int IntTy.i32 0)
      · rw [hlocE]; exact hloc7
      · rw [hlocE]; exact hloc6
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepCall unifiedProg e2 (.branch 31 3 4) (.jump 4) e2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [e2, Locals.upd]
      · simp [Memory.truthy]
    have hb2run : RunsCall unifiedProg e1 (n3FullFuncU.block 2) (.jump 4) e2 := by
      rw [n3FullFuncU_eq2]
      exact RunsCall.step hbin (RunsCall.stop hbr (by simp))
    let e3 := { e2 with locals := e2.locals.upd 32 (.int IntTy.i32 polyStatusDeg) }
    have hc32 : StepCall unifiedProg e2 (.const 32 (.int IntTy.i32 polyStatusDeg)) .normal e3 :=
      StepCall.lift StepF.const
    have hj5 : StepCall unifiedProg e3 (.jump 5) (.jump 5) e3 :=
      StepCall.lift (StepF.jump (target := 5))
    have hb4run : RunsCall unifiedProg e2 (n3FullFuncU.block 4) (.jump 5) e3 := by
      rw [n3FullFuncU_eq4]
      exact RunsCall.step hc32 (RunsCall.stop hj5 (by simp))
    have hRe : e3.mem rb = some R := by
      have hE1R : e1.mem rb = u.mem rb := hmemE rb (Ne.symm hneOR) (Ne.symm hneKR)
      rw [show e3.mem rb = e1.mem rb by simp [e3, e2], hE1R, hmemU]
      exact hR
    have hroE' : e3.ro = false := by
      rw [show e3.ro = e1.ro by rfl, hroE, hroU]
      exact hro
    obtain ⟨w, hwrite0, hRf, hmemW⟩ :=
      write_status32_refines e3 rb rof polyStatusDeg R
        (by
          rw [show e3.locals 5 = e1.locals 5 by simp [e3, e2, Locals.upd]]
          rw [hlocE]
          exact hloc5)
        (by rfl) hRe hRoff hroE'
    have hwrite : RunsCall unifiedProg e3
        [.field 33 5 12, .store (.int IntTy.i32) 33 32] .normal w :=
      runsCall_weaken_prog_to_unified hwrite0
    have hret0 : StepCall prog w (.ret none) (.ret none) w := StepCall.lift StepF.retNone
    have hret : StepCall unifiedProg w (.ret none) (.ret none) w :=
      stepCall_weaken_prog_to_unified hret0
    have hb5run : RunsCall unifiedProg e3 (n3FullFuncU.block 5) (.ret none) w := by
      rw [n3FullFuncU_eq5]
      exact RunsCall.append_normal hwrite (RunsCall.stop hret (by simp))
    refine ⟨w, BlockRunsCall.jump hrunSetup (BlockRunsCall.jump hb1run
      (BlockRunsCall.jump hb2run (BlockRunsCall.jump hb4run
      (BlockRunsCall.ret hb5run)))), ?_, ?_, ?_⟩
    · have hw : w.mem ob = e3.mem ob := hmemW ob hneOR
      rw [hw]
      rw [show e3.mem ob = e1.mem ob by simp [e3, e2]]
      exact hO3
    · have hw : w.mem kb = e3.mem kb := hmemW kb hneKR
      rw [hw]
      rw [show e3.mem kb = e1.mem kb by simp [e3, e2]]
      exact hK1
    · have hs : n3Status ar th = polyStatusDeg := by simp [n3Status, hlt]
      rw [hs]
      exact hRf

theorem n3_full_callU
    (s : State) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    ∃ sF, StepCall unifiedProg s (.call none fid_n3CallableU #[0, 1, 2, 30]) .normal sF ∧
      sF.mem ob = some (earOFoldStep O oo k 0 1 2) ∧
      sF.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
      sF.mem rb = some (splice R (rof + 12) (encodeLE 4 (n3Status
        (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))
        (nwMul (nwMul (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
          (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) relBits)))) ∧
      sF.ro = s.ro := by
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr wb wo, .ptr rb rof]
  have hf : unifiedProg.getFunc fid_n3CallableU = some n3FullFuncU := fid_n3CallableU_correct
  have hargs : readArgs s.locals #[0, 1, 2, 30] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h30]
  let frame : State := ⟨frameLocals n3FullFuncU.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by
    simp [frame, vs, n3FullFuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by
    simp [frame, vs, n3FullFuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr wb wo) := by
    simp [frame, vs, n3FullFuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf30 : frame.locals 30 = some (.ptr rb rof) := by
    simp [frame, vs, n3FullFuncU, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hOf, hKf, hRf⟩ :=
    n3_full_refinesU frame ob oo kb ko wb wo rb rof O K R W k
      hf0 hf1 hf2 hf30
      (by simp [frame, hO]) (by simp [frame, hK])
      (by simp [frame, hR]) (by simp [frame, hW])
      (by simpa [frame] using hload) hWlen hb0 hb1 hb2 hbk hRoff
      hneOK hneOR hneKR (by simp [frame, hro])
  have hBody' : BlockRunsCall unifiedProg frame n3FullFuncU 0 (.ret none) sB := hBody
  have hstep : StepCall unifiedProg s (.call none fid_n3CallableU #[0, 1, 2, 30]) .normal
      { s with mem := sB.mem } := by
    exact StepCall.callNone (p := unifiedProg) (f := fid_n3CallableU)
      (args := #[0, 1, 2, 30]) (vs := vs) (fn := n3FullFuncU) (v := none)
      (s' := sB) hargs hf rfl hBody'
  let OB : Block := (sB.mem ob).getD []
  let KB : Block := (sB.mem kb).getD []
  let RB : Block := (sB.mem rb).getD []
  refine ⟨{ s with mem := sB.mem }, hstep, ?_, ?_, ?_, rfl⟩
  · simpa [earOFoldStep] using hOf
  · simpa using hKf
  · simpa using hRf


theorem n4_full_callU
    (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (k eps : Nat)
    (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr rb rof))
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7))
    (h40 : s.locals 40 = some (.f64 p0)) (h41 : s.locals 41 = some (.f64 p1))
    (h42 : s.locals 42 = some (.f64 p2)) (h43 : s.locals 43 = some (.f64 p3))
    (h44 : s.locals 44 = some (.f64 p4)) (h45 : s.locals 45 = some (.f64 p5))
    (h46 : s.locals 46 = some (.f64 p6)) (h47 : s.locals 47 = some (.f64 p7))
    (h48 : s.locals 48 = some (.f64 p8)) (h49 : s.locals 49 = some (.f64 p9))
    (h50 : s.locals 50 = some (.f64 p10)) (h51 : s.locals 51 = some (.f64 p11))
    (h30 : s.locals 30 = some (.f64 eps))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hd0 : convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 0 ∨
           convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 1)
    (hd1 : convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 0 ∨
           convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 1)
    (ht : diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 0 ∨
          diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 1)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb) (hro : s.ro = false) :
    ∃ sF, StepCall unifiedProg s (.call none fid_n4Callable n4TopFunc.params) .normal sF ∧
      ∃ OB KB RB, sF.mem ob = some OB ∧ sF.mem kb = some KB ∧ sF.mem rb = some RB ∧ sF.ro = s.ro := by
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr rb rof,
    .f64 q0, .f64 q1, .f64 q2, .f64 q3, .f64 q4, .f64 q5, .f64 q6, .f64 q7,
    .f64 eps,
    .f64 p0, .f64 p1, .f64 p2, .f64 p3, .f64 p4, .f64 p5,
    .f64 p6, .f64 p7, .f64 p8, .f64 p9, .f64 p10, .f64 p11]
  have hf : unifiedProg.getFunc fid_n4Callable = some n4TopFunc := fid_n4CallableU_correct
  have hargs : readArgs s.locals n4TopFunc.params = some vs := by
    simp [n4TopFunc, vs, readArgs, h0, h1, h2, h30, h10, h11, h12, h13,
      h14, h15, h16, h17, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51]
  let frame : State := ⟨frameLocals n4TopFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr rb rof) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf30 : frame.locals 30 = some (.f64 eps) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hOf, hKf, hRf⟩ :=
    n4_full_refines frame ob oo kb ko rb rof O K R k eps
      q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      hf0 hf1 hf2
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h10)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h11)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h12)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h13)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h14)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h15)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h16)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h17)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h40)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h41)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h42)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h43)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h44)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h45)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h46)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h47)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h48)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h49)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h50)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h51)
      (by simpa [frame] using hf30)
      (by simpa [frame] using hO) (by simpa [frame] using hK) (by simpa [frame] using hR)
      (by simpa [frame] using hload) hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff hd0 hd1 ht
      hneOK hneOR hneKR (by simpa [frame] using hro)
  have hBody' : BlockRunsCall unifiedProg frame n4TopFunc 0 (.ret none) sB := by
    exact blockRunsCall_weaken_append (p := n4CallableProg)
      (q := n3CallableProgU ++ unifiedTail)
      (blockRunsCall_weaken_append (p := n4TopProg) (q := #[n4TopFunc]) hBody)
  have hstep : StepCall unifiedProg s (.call none fid_n4Callable n4TopFunc.params) .normal
      { s with mem := sB.mem } := by
    exact StepCall.callNone (p := unifiedProg) (f := fid_n4Callable)
      (args := n4TopFunc.params) (vs := vs) (fn := n4TopFunc) (v := none)
      (s' := sB) hargs hf rfl hBody'
  let OB : Block := (sB.mem ob).getD []
  let KB : Block := (sB.mem kb).getD []
  let RB : Block := (sB.mem rb).getD []
  refine ⟨{ s with mem := sB.mem }, hstep, OB, KB, RB, ?_, ?_, ?_, rfl⟩
  · simpa [OB, hOf]
  · simpa [KB, hKf]
  · simpa [RB, hRf]



theorem unified_dispatch_ge3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : 3 ≤ n) :
    ∃ sD, RunsCall unifiedProg s (polyTopUFunc.block 0) (.jump 2) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc : StepCall unifiedProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 0) }
  have hlt : StepCall unifiedProg u1 (.bin 21 .lt (some IntTy.u32) 30 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega <;> omega
  have hbr : StepCall unifiedProg u2 (.branch 21 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hlt
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

theorem unified_dispatch_4 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 4) :
    ∃ sD, RunsCall unifiedProg s (polyTopUFunc.block 2) (.jump 3) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 22 (.int IntTy.u32 4) }
  have hc : StepCall unifiedProg s (.const 22 (.int IntTy.u32 4)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 23 (.int IntTy.i32 1) }
  have heq : StepCall unifiedProg u1 (.bin 23 .eq (some IntTy.u32) 30 22) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · subst n
      simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall unifiedProg u2 (.branch 23 3 4) (.jump 3) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step heq
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

theorem unified_dispatch_ne4 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n ≠ 4) :
    ∃ sD, RunsCall unifiedProg s (polyTopUFunc.block 2) (.jump 4) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 22 (.int IntTy.u32 4) }
  have hc : StepCall unifiedProg s (.const 22 (.int IntTy.u32 4)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 23 (.int IntTy.i32 0) }
  have heq : StepCall unifiedProg u1 (.bin 23 .eq (some IntTy.u32) 30 22) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall unifiedProg u2 (.branch 23 3 4) (.jump 4) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step heq
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩




theorem poly_top_3U (s : State) (n : Nat)
    (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n))
    (h6 : s.locals 6 = some (.ptr rb rof))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hn : n = 3) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall unifiedProg s polyTopUFunc 0 (.ret none) sF ∧
      sF.mem ob = some (earOFoldStep O oo k 0 1 2) ∧
      sF.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
      sF.mem rb = some (splice R (rof + 12) (encodeLE 4 (n3Status
        (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))
        (nwMul (nwMul (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
          (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) relBits)))) ∧
      sF.ro = s.ro := by
  obtain ⟨sD1, hD1, hmem1, hro1, h30_1, hpres1⟩ := unified_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmem2, hro2, h30_2, hpres2⟩ := unified_dispatch_ne4 sD1 n (by rw [h30_1]; exact h30) (by omega)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc : StepCall unifiedProg sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 1) }
  have heq : StepCall unifiedProg u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using (by rw [h30_2, h30_1]; exact h30)
    · rfl
    · subst n
      simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall unifiedProg u2 (.branch 25 5 6) (.jump 5) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall unifiedProg sD2 (polyTopUFunc.block 4) (.jump 5) u2 :=
    RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have h6u : u2.locals 6 = some (.ptr rb rof) := by
    simp [u2, u1, Locals.upd]
    rw [hpres2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h6
  have h0u : u2.locals 0 = some (.ptr ob oo) := by
    simp [u2, u1, Locals.upd]
    rw [hpres2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h0
  have h1u : u2.locals 1 = some (.ptr kb ko) := by
    simp [u2, u1, Locals.upd]
    rw [hpres2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h1
  have h2u : u2.locals 2 = some (.ptr wb wo) := by
    simp [u2, u1, Locals.upd]
    rw [hpres2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h2
  have hOu : u2.mem ob = some O := by rw [hmem2, hmem1]; exact hO
  have hKu : u2.mem kb = some K := by rw [hmem2, hmem1]; exact hK
  have hRu : u2.mem rb = some R := by rw [hmem2, hmem1]; exact hR
  have hWu : u2.mem wb = some W := by rw [hmem2, hmem1]; exact hW
  have hloadU : Memory.load u2.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k) := by
    rw [hmem2, hmem1]; exact hload
  let u3 := { u2 with locals := u2.locals.upd 30 (.ptr rb rof) }
  have hmov : StepCall unifiedProg u2 (.mov 30 6) .normal u3 := by
    exact StepCall.lift (StepF.mov h6u)
  obtain ⟨sF, hCall, hOf, hKf, hRf, hRoCall⟩ :=
    n3_full_callU u3 ob oo kb ko wb wo rb rof O K R W k
      h0u h1u h2u rfl hOu hKu hRu hWu hloadU hWlen hb0 hb1 hb2 hbk hRoff
      hneOK hneOR hneKR (by simp [u3, u2, u1, hro2, hro1]; exact hro)
  have hbody : BlockRunsCall unifiedProg u2 polyTopUFunc 5 (.ret none) sF := by
    exact BlockRunsCall.ret (RunsCall.step hmov
      (RunsCall.step hCall (RunsCall.stop (rest := []) (StepCall.lift StepF.retNone) (by simp))))
  have hrun : BlockRunsCall unifiedProg s polyTopUFunc 0 (.ret none) sF := by
    exact BlockRunsCall.jump hD1 (BlockRunsCall.jump hD2 (BlockRunsCall.jump hD3 hbody))
  exact ⟨sF, hrun, hOf, hKf, hRf, by rw [hRoCall]; simpa [u3, u2, u1, hro2, hro1] using hro⟩


theorem poly_top_4U (s : State) (n : Nat)
    (ob oo kb ko rb rof : Nat) (O K R : Block)
    (k eps : Nat)
    (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n))
    (h6 : s.locals 6 = some (.f64 eps))
    (h7 : s.locals 7 = some (.ptr rb rof))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7))
    (h40 : s.locals 40 = some (.f64 p0)) (h41 : s.locals 41 = some (.f64 p1))
    (h42 : s.locals 42 = some (.f64 p2)) (h43 : s.locals 43 = some (.f64 p3))
    (h44 : s.locals 44 = some (.f64 p4)) (h45 : s.locals 45 = some (.f64 p5))
    (h46 : s.locals 46 = some (.f64 p6)) (h47 : s.locals 47 = some (.f64 p7))
    (h48 : s.locals 48 = some (.f64 p8)) (h49 : s.locals 49 = some (.f64 p9))
    (h50 : s.locals 50 = some (.f64 p10)) (h51 : s.locals 51 = some (.f64 p11))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hd0 : convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 0 ∨
           convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 1)
    (hd1 : convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 0 ∨
           convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 1)
    (ht : diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 0 ∨
          diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 1)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hn : n = 4) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall unifiedProg s polyTopUFunc 0 (.ret none) sF ∧
      ∃ OB KB RB, sF.mem ob = some OB ∧ sF.mem kb = some KB ∧ sF.mem rb = some RB ∧ sF.ro = s.ro := by
  obtain ⟨sD1, hD1, hmem1, hro1, h30_1, hpres1⟩ := unified_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD, hD2, hmem, hroD, h30D, hpres2⟩ := unified_dispatch_4 sD1 n (by rw [h30_1]; exact h30) hn
  have h6D : sD.locals 6 = some (.f64 eps) := by rw [hpres2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6
  have h7D : sD.locals 7 = some (.ptr rb rof) := by rw [hpres2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
  have h0D : sD.locals 0 = some (.ptr ob oo) := by rw [hpres2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0
  have h1D : sD.locals 1 = some (.ptr kb ko) := by rw [hpres2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
  have h10D : sD.locals 10 = some (.f64 q0) := by rw [hpres2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10
  have h11D : sD.locals 11 = some (.f64 q1) := by rw [hpres2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h11
  have h12D : sD.locals 12 = some (.f64 q2) := by rw [hpres2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12
  have h13D : sD.locals 13 = some (.f64 q3) := by rw [hpres2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13
  have h14D : sD.locals 14 = some (.f64 q4) := by rw [hpres2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
  have h15D : sD.locals 15 = some (.f64 q5) := by rw [hpres2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15
  have h16D : sD.locals 16 = some (.f64 q6) := by rw [hpres2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16
  have h17D : sD.locals 17 = some (.f64 q7) := by rw [hpres2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h17
  have h40D : sD.locals 40 = some (.f64 p0) := by rw [hpres2 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h40
  have h41D : sD.locals 41 = some (.f64 p1) := by rw [hpres2 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h41
  have h42D : sD.locals 42 = some (.f64 p2) := by rw [hpres2 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h42
  have h43D : sD.locals 43 = some (.f64 p3) := by rw [hpres2 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h43
  have h44D : sD.locals 44 = some (.f64 p4) := by rw [hpres2 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h44
  have h45D : sD.locals 45 = some (.f64 p5) := by rw [hpres2 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h45
  have h46D : sD.locals 46 = some (.f64 p6) := by rw [hpres2 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h46
  have h47D : sD.locals 47 = some (.f64 p7) := by rw [hpres2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h47
  have h48D : sD.locals 48 = some (.f64 p8) := by rw [hpres2 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h48
  have h49D : sD.locals 49 = some (.f64 p9) := by rw [hpres2 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h49
  have h50D : sD.locals 50 = some (.f64 p10) := by rw [hpres2 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h50
  have h51D : sD.locals 51 = some (.f64 p11) := by rw [hpres2 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpres1 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h51
  let u1 := { sD with locals := sD.locals.upd 30 (.f64 eps) }
  have hmov30 : StepCall unifiedProg sD (.mov 30 6) .normal u1 := by
    exact StepCall.lift (StepF.mov h6D)
  let u2 := { u1 with locals := u1.locals.upd 2 (.ptr rb rof) }
  have hmov2 : StepCall unifiedProg u1 (.mov 2 7) .normal u2 := by
    exact StepCall.lift (StepF.mov (by simpa [u2, u1, Locals.upd] using h7D))
  obtain ⟨sF, hCall, OB, KB, RB, hOf, hKf, hRf, hRoCall⟩ :=
    n4_full_callU u2 ob oo kb ko rb rof O K R k eps
      q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      (by simpa [u2, u1, Locals.upd] using h0D) (by simpa [u2, u1, Locals.upd] using h1D)
      (by simpa [u2, u1, Locals.upd] using h7D)
      (by simpa [u2, u1, Locals.upd] using h10D)
      (by simpa [u2, u1, Locals.upd] using h11D)
      (by simpa [u2, u1, Locals.upd] using h12D)
      (by simpa [u2, u1, Locals.upd] using h13D)
      (by simpa [u2, u1, Locals.upd] using h14D)
      (by simpa [u2, u1, Locals.upd] using h15D)
      (by simpa [u2, u1, Locals.upd] using h16D)
      (by simpa [u2, u1, Locals.upd] using h17D)
      (by simpa [u2, u1, Locals.upd] using h40D)
      (by simpa [u2, u1, Locals.upd] using h41D)
      (by simpa [u2, u1, Locals.upd] using h42D)
      (by simpa [u2, u1, Locals.upd] using h43D)
      (by simpa [u2, u1, Locals.upd] using h44D)
      (by simpa [u2, u1, Locals.upd] using h45D)
      (by simpa [u2, u1, Locals.upd] using h46D)
      (by simpa [u2, u1, Locals.upd] using h47D)
      (by simpa [u2, u1, Locals.upd] using h48D)
      (by simpa [u2, u1, Locals.upd] using h49D)
      (by simpa [u2, u1, Locals.upd] using h50D)
      (by simpa [u2, u1, Locals.upd] using h51D)
      rfl
      (by rw [hmem, hmem1]; exact hO) (by rw [hmem, hmem1]; exact hK)
      (by rw [hmem, hmem1]; exact hR)
      (by rw [hmem, hmem1]; exact hload)
      hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff hd0 hd1 ht
      hneOK hneOR hneKR (by simpa [u2, u1, hroD, hro1] using hro)
  have hbody : BlockRunsCall unifiedProg sD polyTopUFunc 3 (.ret none) sF := by
    exact BlockRunsCall.ret (RunsCall.step hmov30 (RunsCall.step hmov2
      (RunsCall.step hCall (RunsCall.stop (rest := []) (StepCall.lift StepF.retNone) (by simp)))))
  have hrun : BlockRunsCall unifiedProg s polyTopUFunc 0 (.ret none) sF := by
    exact BlockRunsCall.jump hD1 (BlockRunsCall.jump hD2 hbody)
  exact ⟨sF, hrun, OB, KB, RB, hOf, hKf, hRf, by rw [hRoCall]; simpa [u2, u1, hroD, hro1] using hro⟩

/-- Top-level dispatch for the small-polygon branches of the unified program. -/
theorem poly_top_unified_small (s : State) (n : Nat)
    (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k eps : Nat)
    (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n))
    (h6 : s.locals 6 = some (.ptr rb rof))
    (h7 : s.locals 7 = some (.ptr rb rof))
    (heps6 : s.locals 6 = some (.f64 eps))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7))
    (h40 : s.locals 40 = some (.f64 p0)) (h41 : s.locals 41 = some (.f64 p1))
    (h42 : s.locals 42 = some (.f64 p2)) (h43 : s.locals 43 = some (.f64 p3))
    (h44 : s.locals 44 = some (.f64 p4)) (h45 : s.locals 45 = some (.f64 p5))
    (h46 : s.locals 46 = some (.f64 p6)) (h47 : s.locals 47 = some (.f64 p7))
    (h48 : s.locals 48 = some (.f64 p8)) (h49 : s.locals 49 = some (.f64 p9))
    (h50 : s.locals 50 = some (.f64 p10)) (h51 : s.locals 51 = some (.f64 p11))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hd0 : convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 0 ∨
           convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 1)
    (hd1 : convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 0 ∨
           convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 1)
    (ht : diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 0 ∨
          diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 1)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hn : n = 3 ∨ n = 4) (hro : s.ro = false) :
    ∃ b sF, BlockRunsCall unifiedProg s polyTopUFunc 0 (.ret none) sF ∧
      ((n = 3 → b = 3) ∧ (n = 4 → b = 4)) ∧
      (∃ OB KB RB, sF.mem ob = some OB ∧ sF.mem kb = some KB ∧ sF.mem rb = some RB) ∧
      sF.ro = s.ro := by
  rcases hn with hn3 | hn4
  · obtain ⟨sF, hrun, hOf, hKf, hRf, hroF⟩ :=
      poly_top_3U s n ob oo kb ko wb wo rb rof O K R W k h30 h6 h0 h1 h2
        hO hK hR hW hload hWlen hb0 hb1 hb2 hbk hRoff hneOK hneOR hneKR hn3 hro
    exact ⟨3, sF, hrun, ⟨fun _ => rfl, fun h => by omega⟩, ⟨_, _, _, hOf, hKf, hRf⟩, hroF⟩
  · obtain ⟨sF, hrun, OB, KB, RB, hOf, hKf, hRf, hroF⟩ :=
      poly_top_4U s n ob oo kb ko rb rof O K R k eps
        q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
        h30 heps6 h7 h0 h1 h10 h11 h12 h13 h14 h15 h16 h17
        h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51
        hO hK hR hload hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff
        hd0 hd1 ht hneOK hneOR hneKR hn4 hro
    exact ⟨4, sF, hrun, ⟨fun h => by omega, fun _ => rfl⟩, ⟨OB, KB, RB, hOf, hKf, hRf⟩, hroF⟩

theorem unified_dispatch_lt3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n < 3) :
    ∃ sD, RunsCall unifiedProg s (polyTopUFunc.block 0) (.jump 1) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc : StepCall unifiedProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 1) }
  have hlt : StepCall unifiedProg u1 (.bin 21 .lt (some IntTy.u32) 30 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega
  have hbr : StepCall unifiedProg u2 (.branch 21 1 2) (.jump 1) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hlt
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩



/-! `run2dTopFunc`'s internal calls to `fid_fanTop`/`fid_earTop` misroute in
`unifiedProg`; shifted targets resolve to the appended copies. No renumbering
of `fanLoop`/`earMemLoopFunc` is needed because `run2dFullProg` sits at
`projOffset`. -/

def projOffset : Nat := n4CallableProg.size + n3CallableProgU.size
def fid_fanTopU : Nat := projOffset + fid_fanTop
def fid_earTopU : Nat := projOffset + fid_earTop

theorem fid_fanTopU_correct : unifiedProg.getFunc fid_fanTopU = some fanLoop := by
  have h0 : run2dFullProg.getFunc fid_fanTop = some fanLoop := by
    simp [run2dFullProg, fid_fanTop, Prog.getFunc, run2dScanProg, fid_run2dTopScan, fid_fanTopScan, blockedScanProg, pointInTriProg, earMemLoopProg, earOneIterProg, earClipStepProg]
  have h1 : unifiedTail.getFunc fid_fanTop = some fanLoop :=
    getFunc_append_left (by simp [fid_fanTop, run2dFullProg, run2dScanProg, fid_run2dTopScan, fid_fanTopScan, blockedScanProg, pointInTriProg, earMemLoopProg, earOneIterProg, earClipStepProg]) h0
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + fid_fanTop) = some fanLoop := getFunc_append_shift h1
  have h3 := getFunc_append_shift (p := n4CallableProg) h2
  simpa [unifiedProg, fid_fanTopU, projOffset, Nat.add_assoc] using h3

theorem fid_earTopU_correct : unifiedProg.getFunc fid_earTopU = some earMemLoopFunc := by
  have h0 : run2dFullProg.getFunc fid_earTop = some earMemLoopFunc := by
    simp [run2dFullProg, fid_earTop, Prog.getFunc, run2dScanProg, fid_run2dTopScan, fid_fanTopScan, blockedScanProg, pointInTriProg, earMemLoopProg, earOneIterProg, earClipStepProg]
  have h1 : unifiedTail.getFunc fid_earTop = some earMemLoopFunc :=
    getFunc_append_left (by simp [fid_earTop, run2dFullProg, run2dScanProg, fid_run2dTopScan, fid_fanTopScan, blockedScanProg, pointInTriProg, earMemLoopProg, earOneIterProg, earClipStepProg]) h0
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + fid_earTop) = some earMemLoopFunc := getFunc_append_shift h1
  have h3 := getFunc_append_shift (p := n4CallableProg) h2
  simpa [unifiedProg, fid_earTopU, projOffset, Nat.add_assoc] using h3

end Obj.C0