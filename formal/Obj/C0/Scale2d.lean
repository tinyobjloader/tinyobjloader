import Obj.C0.Run2dLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# FlatC `tobj_tess_scale2d` computation

`scale2d(p2d, n) = max over i of |p2d[2i]|, |p2d[2i+1]|`.
Built from an `flatFmax` helper composed with `tobj_dabs` calls.
-/

def flatFmax (x y : Nat) : Nat :=
  if Float.lt (Memory.f64Of y) (Memory.f64Of x) = true then x else y

def flatFmaxFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .gt .f64 0 1, .branch 2 1 2].toArray,
    [.ret (some 0)].toArray,
    [.ret (some 1)].toArray
  ]

def flatScaleProg1 : Prog := prog ++ #[flatFmaxFunc]
def fid_flatFmax : Nat := prog.size

theorem flatFmax_call_summary (s : State) (dst r1 r2 : Reg) (x y : Nat)
    (h1 : s.locals r1 = some (.f64 x))
    (h2 : s.locals r2 = some (.f64 y)) :
    StepCall flatScaleProg1 s (.call (some dst) fid_flatFmax #[r1, r2]) .normal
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
    have hbin : StepF flatScaleProg1 frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 1)
      · exact hf0
      · exact hf1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF flatScaleProg1 c1 (.branch 2 1 2) (.jump 1) c1 := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF flatScaleProg1 c1 (.ret (some 0)) (.ret (some (.f64 x))) c1 := by
      apply StepF.retSome
      simp [c1, Locals.upd, hf0]
    have hrun : BlockRunsCall flatScaleProg1 frame flatFmaxFunc 0
        (.ret (some (.f64 x))) c1 := by
      unfold flatFmaxFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.stop (StepCall.lift hret) (by simp)))
    have hf : flatScaleProg1.getFunc fid_flatFmax = some flatFmaxFunc := by
      change (prog ++ #[flatFmaxFunc])[prog.size]? = some flatFmaxFunc
      simp
    have hstep := StepCall.callSome (p := flatScaleProg1) (dst := dst) (f := fid_flatFmax)
      (args := #[r1, r2]) (vs := vs) (fn := flatFmaxFunc) (v := .f64 x) (s' := c1)
      (by simp [readArgs, vs, h1, h2]) hf rfl hrun
    simpa [frame, flatFmax, hlt] using hstep
  · -- y > x, return y (reg 1)
    let c1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
    have hbin : StepF flatScaleProg1 frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 0)
      · exact hf0
      · exact hf1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF flatScaleProg1 c1 (.branch 2 1 2) (.jump 2) c1 := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF flatScaleProg1 c1 (.ret (some 1)) (.ret (some (.f64 y))) c1 := by
      apply StepF.retSome
      simp [c1, Locals.upd, hf1]
    have hrun : BlockRunsCall flatScaleProg1 frame flatFmaxFunc 0
        (.ret (some (.f64 y))) c1 := by
      unfold flatFmaxFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.stop (StepCall.lift hret) (by simp)))
    have hf : flatScaleProg1.getFunc fid_flatFmax = some flatFmaxFunc := by
      change (prog ++ #[flatFmaxFunc])[prog.size]? = some flatFmaxFunc
      simp
    have hstep := StepCall.callSome (p := flatScaleProg1) (dst := dst) (f := fid_flatFmax)
      (args := #[r1, r2]) (vs := vs) (fn := flatFmaxFunc) (v := .f64 y) (s' := c1)
      (by simp [readArgs, vs, h1, h2]) hf rfl hrun
    simpa [frame, flatFmax, hlt] using hstep

/-- Max of six absolute f64 values (for n = 3). -/
def scale6 (a b c d e f : Nat) : Nat :=
  flatFmax (flatFmax (flatFmax (flatFmax (flatFmax (dabsM a) (dabsM b)) (dabsM c)) (dabsM d)) (dabsM e)) (dabsM f)

def scale6Func : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.call (some 6) 9 #[0],
     .call (some 7) 9 #[1],
     .call (some 8) 9 #[2],
     .call (some 9) 9 #[3],
     .call (some 10) 9 #[4],
     .call (some 11) 9 #[5],
     .call (some 12) fid_flatFmax #[6, 7],
     .call (some 13) fid_flatFmax #[12, 8],
     .call (some 14) fid_flatFmax #[13, 9],
     .call (some 15) fid_flatFmax #[14, 10],
     .call (some 16) fid_flatFmax #[15, 11],
     .ret (some 16)].toArray
  ]

def flatScaleProg2 : Prog := flatScaleProg1 ++ #[scale6Func]
def fid_scale6 : Nat := flatScaleProg1.size

theorem scale6_call_summary (s : State) (dst r0 r1 r2 r3 r4 r5 : Reg)
    (a b c d e f : Nat)
    (h0 : s.locals r0 = some (.f64 a))
    (h1 : s.locals r1 = some (.f64 b))
    (h2 : s.locals r2 = some (.f64 c))
    (h3 : s.locals r3 = some (.f64 d))
    (h4 : s.locals r4 = some (.f64 e))
    (h5 : s.locals r5 = some (.f64 f))
    (hro : s.ro = false) :
    StepCall flatScaleProg2 s (.call (some dst) fid_scale6 #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (scale6 a b c d e f)) } := by
  dsimp [scale6]
  let vs : Array Val := #[.f64 a, .f64 b, .f64 c, .f64 d, .f64 e, .f64 f]
  let frame : State := ⟨frameLocals scale6Func.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a) := by
    simp [frame, vs, scale6Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 b) := by
    simp [frame, vs, scale6Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 c) := by
    simp [frame, vs, scale6Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 d) := by
    simp [frame, vs, scale6Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 e) := by
    simp [frame, vs, scale6Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 f) := by
    simp [frame, vs, scale6Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfro : frame.ro = false := by simp [frame, hro]
  -- six dabs calls
  have hD2 (sS : State) (r : Reg) (v : Nat)
      (hv : sS.locals r = some (.f64 v)) (hroS : sS.ro = false) :
      StepCall flatScaleProg2 sS (.call (some (r + 6)) 9 #[r]) .normal
        { sS with locals := sS.locals.upd (r + 6) (.f64 (dabsM v)) } := by
    have hbase := tobj_dabs_call_summary sS (r + 6) r v hv hroS
    have hbase1 : StepCall flatScaleProg1 sS (.call (some (r + 6)) 9 #[r]) .normal
        { sS with locals := sS.locals.upd (r + 6) (.f64 (dabsM v)) } :=
      stepCall_weaken_append (p := prog) (q := #[flatFmaxFunc]) hbase
    exact stepCall_weaken_append (p := flatScaleProg1) (q := #[scale6Func]) hbase1
  let s6 := { frame with locals := frame.locals.upd 6 (.f64 (dabsM a)) }
  let s7 := { s6 with locals := s6.locals.upd 7 (.f64 (dabsM b)) }
  let s8 := { s7 with locals := s7.locals.upd 8 (.f64 (dabsM c)) }
  let s9 := { s8 with locals := s8.locals.upd 9 (.f64 (dabsM d)) }
  let s10 := { s9 with locals := s9.locals.upd 10 (.f64 (dabsM e)) }
  let s11 := { s10 with locals := s10.locals.upd 11 (.f64 (dabsM f)) }
  have hDa : StepCall flatScaleProg2 frame (.call (some 6) 9 #[0]) .normal s6 := by
    simpa [s6] using hD2 frame 0 a hf0 hfro
  have hDb : StepCall flatScaleProg2 s6 (.call (some 7) 9 #[1]) .normal s7 := by
    have h1s : s6.locals 1 = some (.f64 b) := by simp [s6, Locals.upd, hf1]
    have hroS : s6.ro = false := by simp [s6, hfro]
    simpa [s7] using hD2 s6 1 b h1s hroS
  have hDc : StepCall flatScaleProg2 s7 (.call (some 8) 9 #[2]) .normal s8 := by
    have h2s : s7.locals 2 = some (.f64 c) := by simp [s7, s6, Locals.upd, hf2]
    have hroS : s7.ro = false := by simp [s7, s6, hfro]
    simpa [s8] using hD2 s7 2 c h2s hroS
  have hDd : StepCall flatScaleProg2 s8 (.call (some 9) 9 #[3]) .normal s9 := by
    have h3s : s8.locals 3 = some (.f64 d) := by simp [s8, s7, s6, Locals.upd, hf3]
    have hroS : s8.ro = false := by simp [s8, s7, s6, hfro]
    simpa [s9] using hD2 s8 3 d h3s hroS
  have hDe : StepCall flatScaleProg2 s9 (.call (some 10) 9 #[4]) .normal s10 := by
    have h4s : s9.locals 4 = some (.f64 e) := by simp [s9, s8, s7, s6, Locals.upd, hf4]
    have hroS : s9.ro = false := by simp [s9, s8, s7, s6, hfro]
    simpa [s10] using hD2 s9 4 e h4s hroS
  have hDf : StepCall flatScaleProg2 s10 (.call (some 11) 9 #[5]) .normal s11 := by
    have h5s : s10.locals 5 = some (.f64 f) := by simp [s10, s9, s8, s7, s6, Locals.upd, hf5]
    have hroS : s10.ro = false := by simp [s10, s9, s8, s7, s6, hfro]
    simpa [s11] using hD2 s10 5 f h5s hroS
  -- five flatFmax calls
  have hM (sS : State) (dst ra rb : Reg) (x y : Nat)
      (ha : sS.locals ra = some (.f64 x)) (hb : sS.locals rb = some (.f64 y)) :
      StepCall flatScaleProg2 sS (.call (some dst) fid_flatFmax #[ra, rb]) .normal
        { sS with locals := sS.locals.upd dst (.f64 (flatFmax x y)) } := by
    have hbase := flatFmax_call_summary sS dst ra rb x y ha hb
    have hbase2 : StepCall flatScaleProg1 sS (.call (some dst) fid_flatFmax #[ra, rb]) .normal
        { sS with locals := sS.locals.upd dst (.f64 (flatFmax x y)) } := by
      simpa [fid_flatFmax] using hbase
    exact stepCall_weaken_append (p := flatScaleProg1) (q := #[scale6Func]) hbase2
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
  have hret : StepCall flatScaleProg2 s16 (.ret (some 16))
      (.ret (some (.f64 (scale6 a b c d e f)))) s16 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, scale6, Locals.upd]
  have hrun : BlockRunsCall flatScaleProg2 frame scale6Func 0
      (.ret (some (.f64 (scale6 a b c d e f)))) s16 := by
    unfold scale6Func
    exact BlockRunsCall.ret (RunsCall.step hDa (RunsCall.step hDb (RunsCall.step hDc
      (RunsCall.step hDd (RunsCall.step hDe (RunsCall.step hDf
      (RunsCall.step hM1 (RunsCall.step hM2 (RunsCall.step hM3
      (RunsCall.step hM4 (RunsCall.step hM5 (RunsCall.stop hret (by simp)))))))))))))
  have hf : flatScaleProg2.getFunc fid_scale6 = some scale6Func := by
    change (flatScaleProg1 ++ #[scale6Func])[flatScaleProg1.size]? = some scale6Func
    simp
  have hstep := StepCall.callSome (p := flatScaleProg2) (dst := dst) (f := fid_scale6)
    (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := scale6Func)
    (v := .f64 (scale6 a b c d e f)) (s' := s16)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) hf rfl hrun
  simpa [scale6, frame, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, Locals.upd] using hstep

end Obj.C0
