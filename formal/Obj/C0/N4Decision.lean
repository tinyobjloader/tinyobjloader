import Obj.C0.N3Compose

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Polygon core n==4: convexity decisions

`gtFunc` is a two-branch `x > y` comparison returning an i32 bit.
`combineFunc` is branch-free boolean arithmetic combining the four bits into
`d02 = |o012|>eps && |o023|>eps && sign(o012)==sign(o023)`.
-/

def fgt (x y : Nat) : Bool := Float.lt (Memory.f64Of y) (Memory.f64Of x)

def gtFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .gt .f64 0 1, .branch 2 1 2].toArray,
    [.const 3 (.int IntTy.i32 1), .ret (some 3)].toArray,
    [.const 3 (.int IntTy.i32 0), .ret (some 3)].toArray
  ]

def gtProg : Prog := prog ++ #[gtFunc]
def fid_gt : Nat := prog.size

theorem gt_call_summary (s : State) (dst r1 r2 : Reg) (x y : Nat)
    (h1 : s.locals r1 = some (.f64 x))
    (h2 : s.locals r2 = some (.f64 y)) :
    StepCall gtProg s (.call (some dst) fid_gt #[r1, r2]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (if fgt x y = true then 1 else 0)) } := by
  let vs : Array Val := #[.f64 x, .f64 y]
  let frame : State := ⟨frameLocals gtFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 x) := by
    simp [frame, vs, gtFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 y) := by
    simp [frame, vs, gtFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases h : fgt x y = true
  · let c1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
    have hbin : StepF gtProg frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 1)
      · exact hf0
      · exact hf1
      · simpa [fgt, Memory.evalFBin, Memory.fcmp, Memory.boolVal] using h
    have hbr : StepF gtProg c1 (.branch 2 1 2) (.jump 1) c1 := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    let c2 := { c1 with locals := c1.locals.upd 3 (.int IntTy.i32 1) }
    have hc3 : StepF gtProg c1 (.const 3 (.int IntTy.i32 1)) .normal c2 := StepF.const
    have hret : StepF gtProg c2 (.ret (some 3)) (.ret (some (.int IntTy.i32 1))) c2 := by
      apply StepF.retSome
      simp [c2, Locals.upd]
    have hrun : BlockRunsCall gtProg frame gtFunc 0 (.ret (some (.int IntTy.i32 1))) c2 := by
      unfold gtFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.step (StepCall.lift hc3)
          (RunsCall.stop (StepCall.lift hret) (by simp))))
    have hf : gtProg.getFunc fid_gt = some gtFunc := by
      change (prog ++ #[gtFunc])[prog.size]? = some gtFunc
      simp
    have hstep := StepCall.callSome (p := gtProg) (dst := dst) (f := fid_gt)
      (args := #[r1, r2]) (vs := vs) (fn := gtFunc) (v := .int IntTy.i32 1)
      (s' := c2) (by simp [readArgs, vs, h1, h2]) hf rfl
      hrun
    simpa [frame, h, c2] using hstep
  · let c1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
    have hbin : StepF gtProg frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 0)
      · exact hf0
      · exact hf1
      · simpa [fgt, Memory.evalFBin, Memory.fcmp, Memory.boolVal] using h
    have hbr : StepF gtProg c1 (.branch 2 1 2) (.jump 2) c1 := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    let c2 := { c1 with locals := c1.locals.upd 3 (.int IntTy.i32 0) }
    have hc3 : StepF gtProg c1 (.const 3 (.int IntTy.i32 0)) .normal c2 := StepF.const
    have hret : StepF gtProg c2 (.ret (some 3)) (.ret (some (.int IntTy.i32 0))) c2 := by
      apply StepF.retSome
      simp [c2, Locals.upd]
    have hrun : BlockRunsCall gtProg frame gtFunc 0 (.ret (some (.int IntTy.i32 0))) c2 := by
      unfold gtFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.step (StepCall.lift hc3)
          (RunsCall.stop (StepCall.lift hret) (by simp))))
    have hf : gtProg.getFunc fid_gt = some gtFunc := by
      change (prog ++ #[gtFunc])[prog.size]? = some gtFunc
      simp
    have hstep := StepCall.callSome (p := gtProg) (dst := dst) (f := fid_gt)
      (args := #[r1, r2]) (vs := vs) (fn := gtFunc) (v := .int IntTy.i32 0)
      (s' := c2) (by simp [readArgs, vs, h1, h2]) hf rfl
      hrun
    simpa [frame, h, c2] using hstep

def combineFunc : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    [.bin 4 .band (some IntTy.i32) 0 1,
     .bin 5 .eq (some IntTy.i32) 2 3,
     .bin 6 .band (some IntTy.i32) 4 5,
     .ret (some 6)].toArray
  ]

def n4DecisionProg : Prog := gtProg ++ #[combineFunc]
def fid_combine : Nat := gtProg.size

def convexDecision (o1 o2 eps : Nat) : Nat :=
  if fgt (dabsM o1) eps ∧ fgt (dabsM o2) eps ∧
     (fgt o1 0 = fgt o2 0) then 1 else 0

theorem combine_call_summary (s : State) (dst : Reg) (a b c d : Nat)
    (ha : s.locals 0 = some (.int IntTy.i32 a))
    (hb : s.locals 1 = some (.int IntTy.i32 b))
    (hc : s.locals 2 = some (.int IntTy.i32 c))
    (hd : s.locals 3 = some (.int IntTy.i32 d)) :
    StepCall n4DecisionProg s (.call (some dst) fid_combine #[0, 1, 2, 3]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)) } := by
  let vs : Array Val := #[.int IntTy.i32 a, .int IntTy.i32 b,
    .int IntTy.i32 c, .int IntTy.i32 d]
  let frame : State := ⟨frameLocals combineFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.int IntTy.i32 a) := by
    simp [frame, vs, combineFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.int IntTy.i32 b) := by
    simp [frame, vs, combineFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.int IntTy.i32 c) := by
    simp [frame, vs, combineFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.int IntTy.i32 d) := by
    simp [frame, vs, combineFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  let s1 := { frame with locals := frame.locals.upd 4 (.int IntTy.i32 (a &&& b)) }
  let s2 := { s1 with locals := s1.locals.upd 5 (.int IntTy.i32 (if c = d then 1 else 0)) }
  let s3 := { s2 with locals := s2.locals.upd 6 (.int IntTy.i32 ((a &&& b) &&& if c = d then 1 else 0)) }
  have hb4 : StepF n4DecisionProg frame (.bin 4 .band (some IntTy.i32) 0 1) .normal s1 := by
    apply StepF.bin (va := .int IntTy.i32 a) (vb := .int IntTy.i32 b)
      (v := .int IntTy.i32 (a &&& b))
    · exact hf0
    · exact hf1
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.i32]
  have hb5 : StepF n4DecisionProg s1 (.bin 5 .eq (some IntTy.i32) 2 3) .normal s2 := by
    apply StepF.bin (va := .int IntTy.i32 c) (vb := .int IntTy.i32 d)
      (v := .int IntTy.i32 (if c = d then 1 else 0))
    · simp [s2, s1, Locals.upd, hf2]
    · simp [s2, s1, Locals.upd, hf3]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.i32]
  have hb6 : StepF n4DecisionProg s2 (.bin 6 .band (some IntTy.i32) 4 5) .normal s3 := by
    apply StepF.bin (va := .int IntTy.i32 (a &&& b))
      (vb := .int IntTy.i32 (if c = d then 1 else 0))
      (v := .int IntTy.i32 ((a &&& b) &&& if c = d then 1 else 0))
    · simp [s3, s2, s1, Locals.upd]
    · simp [s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.i32]
  have hret : StepF n4DecisionProg s3 (.ret (some 6))
      (.ret (some (.int IntTy.i32 ((a &&& b) &&& if c = d then 1 else 0)))) s3 := by
    apply StepF.retSome
    simp [s3, Locals.upd]
  have hrun : BlockRunsCall n4DecisionProg frame combineFunc 0
      (.ret (some (.int IntTy.i32 ((a &&& b) &&& if c = d then 1 else 0)))) s3 := by
    unfold combineFunc
    exact BlockRunsCall.ret (RunsF.toRunsCall (RunsF.step hb4
      (RunsF.step hb5 (RunsF.step hb6 (RunsF.stop hret (by simp))))))
  have hf : n4DecisionProg.getFunc fid_combine = some combineFunc := by
    change (gtProg ++ #[combineFunc])[gtProg.size]? = some combineFunc
    simp
  have hargs : readArgs s.locals #[0, 1, 2, 3] =
      some #[.int IntTy.i32 a, .int IntTy.i32 b, .int IntTy.i32 c, .int IntTy.i32 d] := by
    simp [readArgs, ha, hb, hc, hd]
  have hstep := StepCall.callSome (p := n4DecisionProg) (dst := dst) (f := fid_combine)
    (args := #[0, 1, 2, 3]) (vs := vs) (fn := combineFunc)
    (v := .int IntTy.i32 ((a &&& b) &&& if c = d then 1 else 0))
    (s' := s3) hargs hf rfl hrun
  simpa [frame, s3, s2, s1, Locals.upd] using hstep

def d02Func : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    [.mov 10 0, .mov 11 1, .mov 12 2,
     .call (some 4) 9 #[10],
     .call (some 0) fid_gt #[4, 12],
     .call (some 5) 9 #[11],
     .call (some 1) fid_gt #[5, 12],
     .const 6 (.f64 0),
     .call (some 2) fid_gt #[10, 6],
     .call (some 3) fid_gt #[11, 6],
     .call (some 7) fid_combine #[0, 1, 2, 3],
     .ret (some 7)].toArray
  ]

def d02Prog : Prog := n4DecisionProg ++ #[d02Func]
def fid_d02 : Nat := n4DecisionProg.size

theorem d02_call_summary (s : State) (dst : Reg) (o1 o2 eps : Nat)
    (h0 : s.locals 0 = some (.f64 o1))
    (h1 : s.locals 1 = some (.f64 o2))
    (h2 : s.locals 2 = some (.f64 eps))
    (hro : s.ro = false) :
    StepCall d02Prog s (.call (some dst) fid_d02 #[0, 1, 2]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (convexDecision o1 o2 eps)) } := by
  let vs : Array Val := #[.f64 o1, .f64 o2, .f64 eps]
  let frame : State := ⟨frameLocals d02Func.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 o1) := by
    simp [frame, vs, d02Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 o2) := by
    simp [frame, vs, d02Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 eps) := by
    simp [frame, vs, d02Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfro : frame.ro = false := by simp [frame, hro]
  let a := if fgt (dabsM o1) eps = true then 1 else 0
  let b := if fgt (dabsM o2) eps = true then 1 else 0
  let c := if fgt o1 0 = true then 1 else 0
  let d := if fgt o2 0 = true then 1 else 0
  let u1 := { frame with locals := (frame.locals.upd 10 (.f64 o1)).upd 11 (.f64 o2) }
  let u2 := { u1 with locals := u1.locals.upd 12 (.f64 eps) }
  have hm10 : StepCall d02Prog frame (.mov 10 0) .normal
      { frame with locals := frame.locals.upd 10 (.f64 o1) } := by
    apply StepCall.lift
    apply StepF.mov
    exact hf0
  have hm11 : StepCall d02Prog { frame with locals := frame.locals.upd 10 (.f64 o1) }
      (.mov 11 1) .normal u1 := by
    apply StepCall.lift
    apply StepF.mov
    simp [u1, Locals.upd, hf1]
  have hm12 : StepCall d02Prog u1 (.mov 12 2) .normal u2 := by
    apply StepCall.lift
    apply StepF.mov
    simpa [u2, u1, Locals.upd] using hf2
  let u3 := { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) }
  have hD1 : StepCall d02Prog u2 (.call (some 4) 9 #[10]) .normal u3 := by
    have hb := tobj_dabs_call_summary u2 4 10 o1 (by simpa [u2, u1, Locals.upd] using (by simp [u1, Locals.upd] : u1.locals 10 = some (.f64 o1))) (by simp [u2, u1, hfro])
    have hb2 : StepCall prog u2 (.call (some 4) 9 #[10]) .normal
        { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) } := by simpa using hb
    have hb3 : StepCall n4DecisionProg u2 (.call (some 4) 9 #[10]) .normal
        { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) } :=
      stepCall_weaken_append (p := prog) (q := #[gtFunc, combineFunc]) hb2
    have hb4 : StepCall d02Prog u2 (.call (some 4) 9 #[10]) .normal
        { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u3] using hb4
  let u4 := { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) }
  have hG1 : StepCall d02Prog u3 (.call (some 0) fid_gt #[4, 12]) .normal u4 := by
    have hb := gt_call_summary u3 0 4 12 (dabsM o1) eps
      (by simp [u4, u3, Locals.upd]) (by simp [u4, u3, u2, Locals.upd])
    have hb2 : StepCall gtProg u3 (.call (some 0) fid_gt #[4, 12]) .normal
        { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) } := by simpa [a] using hb
    have hb3 : StepCall n4DecisionProg u3 (.call (some 0) fid_gt #[4, 12]) .normal
        { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u3 (.call (some 0) fid_gt #[4, 12]) .normal
        { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u4] using hb4
  let u5 := { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) }
  have hD2 : StepCall d02Prog u4 (.call (some 5) 9 #[11]) .normal u5 := by
    have h11u4 : u4.locals 11 = some (.f64 o2) := by simp [u4, u3, u2, u1, Locals.upd]
    have hro4 : u4.ro = false := by simp [u4, u3, u2, u1, hfro]
    have hb := tobj_dabs_call_summary u4 5 11 o2 h11u4 hro4
    have hb2 : StepCall prog u4 (.call (some 5) 9 #[11]) .normal
        { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) } := by simpa using hb
    have hb3 : StepCall n4DecisionProg u4 (.call (some 5) 9 #[11]) .normal
        { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) } :=
      stepCall_weaken_append (p := prog) (q := #[gtFunc, combineFunc]) hb2
    have hb4 : StepCall d02Prog u4 (.call (some 5) 9 #[11]) .normal
        { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u5] using hb4
  let u6 := { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) }
  have hG2 : StepCall d02Prog u5 (.call (some 1) fid_gt #[5, 12]) .normal u6 := by
    have hb := gt_call_summary u5 1 5 12 (dabsM o2) eps
      (by simp [u6, u5, Locals.upd]) (by simp [u6, u5, u4, u3, u2, Locals.upd])
    have hb2 : StepCall gtProg u5 (.call (some 1) fid_gt #[5, 12]) .normal
        { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) } := by simpa [b] using hb
    have hb3 : StepCall n4DecisionProg u5 (.call (some 1) fid_gt #[5, 12]) .normal
        { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u5 (.call (some 1) fid_gt #[5, 12]) .normal
        { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u6] using hb4
  let u7 := { u6 with locals := u6.locals.upd 6 (.f64 0) }
  have hc6 : StepCall d02Prog u6 (.const 6 (.f64 0)) .normal u7 := StepCall.lift StepF.const
  let u8 := { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) }
  have hG3 : StepCall d02Prog u7 (.call (some 2) fid_gt #[10, 6]) .normal u8 := by
    have hb := gt_call_summary u7 2 10 6 o1 0
      (by simp [u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]) (by simp [u8, u7, Locals.upd])
    have hb2 : StepCall gtProg u7 (.call (some 2) fid_gt #[10, 6]) .normal
        { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) } := by simpa [c] using hb
    have hb3 : StepCall n4DecisionProg u7 (.call (some 2) fid_gt #[10, 6]) .normal
        { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u7 (.call (some 2) fid_gt #[10, 6]) .normal
        { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u8] using hb4
  let u9 := { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) }
  have hG4 : StepCall d02Prog u8 (.call (some 3) fid_gt #[11, 6]) .normal u9 := by
    have h11u8 : u8.locals 11 = some (.f64 o2) := by simp [u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    have h6u8 : u8.locals 6 = some (.f64 0) := by simp [u8, u7, Locals.upd]
    have hb := gt_call_summary u8 3 11 6 o2 0 h11u8 h6u8
    have hb2 : StepCall gtProg u8 (.call (some 3) fid_gt #[11, 6]) .normal
        { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) } := by simpa [d] using hb
    have hb3 : StepCall n4DecisionProg u8 (.call (some 3) fid_gt #[11, 6]) .normal
        { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u8 (.call (some 3) fid_gt #[11, 6]) .normal
        { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u9] using hb4
  let u10 := { u9 with locals := u9.locals.upd 7 (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)) }
  have hComb : StepCall d02Prog u9 (.call (some 7) fid_combine #[0, 1, 2, 3]) .normal u10 := by
    have hb := combine_call_summary u9 7 a b c d
      (by simp [u9, u8, u7, u6, u5, u4, Locals.upd, a])
      (by simp [u9, u8, u7, u6, u5, Locals.upd, b])
      (by simp [u9, u8, Locals.upd, c]) (by simp [u9, Locals.upd, d])
    have hb2 : StepCall n4DecisionProg u9 (.call (some 7) fid_combine #[0, 1, 2, 3]) .normal
        { u9 with locals := u9.locals.upd 7 (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)) } := by
      simpa using hb
    have hb3 : StepCall d02Prog u9 (.call (some 7) fid_combine #[0, 1, 2, 3]) .normal
        { u9 with locals := u9.locals.upd 7 (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb2
    simpa [u10] using hb3
  have hret : StepCall d02Prog u10 (.ret (some 7))
      (.ret (some (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)))) u10 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [u10, Locals.upd]
  have hrun : BlockRunsCall d02Prog frame d02Func 0
      (.ret (some (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)))) u10 := by
    unfold d02Func
    exact BlockRunsCall.ret (RunsCall.step hm10 (RunsCall.step hm11 (RunsCall.step hm12
      (RunsCall.step hD1 (RunsCall.step hG1 (RunsCall.step hD2 (RunsCall.step hG2
      (RunsCall.step hc6 (RunsCall.step hG3 (RunsCall.step hG4
      (RunsCall.step hComb (RunsCall.stop hret (by simp)))))))))))))
  have hid : a &&& b &&& (if c = d then 1 else 0) = convexDecision o1 o2 eps := by
    simp [a, b, c, d, convexDecision]
    by_cases hA : fgt (dabsM o1) eps = true <;>
    by_cases hB : fgt (dabsM o2) eps = true <;>
    by_cases hC : fgt o1 0 = true <;>
    by_cases hD : fgt o2 0 = true <;>
    simp [hA, hB, hC, hD]
  have hf : d02Prog.getFunc fid_d02 = some d02Func := by
    change (n4DecisionProg ++ #[d02Func])[n4DecisionProg.size]? = some d02Func
    simp
  have hargs : readArgs s.locals #[0, 1, 2] = some #[.f64 o1, .f64 o2, .f64 eps] := by
    simp [readArgs, h0, h1, h2]
  have hstep := StepCall.callSome (p := d02Prog) (dst := dst) (f := fid_d02)
    (args := #[0, 1, 2]) (vs := vs) (fn := d02Func)
    (v := .int IntTy.i32 (a &&& b &&& if c = d then 1 else 0))
    (s' := u10) hargs hf rfl hrun
  simpa [frame, hid, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hstep

theorem d02_call_summary_regs (s : State) (dst : Reg) (o1 o2 eps : Nat)
    (ra rb rc : Reg)
    (h0 : s.locals ra = some (.f64 o1))
    (h1 : s.locals rb = some (.f64 o2))
    (h2 : s.locals rc = some (.f64 eps))
    (hro : s.ro = false) :
    StepCall d02Prog s (.call (some dst) fid_d02 #[ra, rb, rc]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (convexDecision o1 o2 eps)) } := by
  let vs : Array Val := #[.f64 o1, .f64 o2, .f64 eps]
  let frame : State := ⟨frameLocals d02Func.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 o1) := by
    simp [frame, vs, d02Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 o2) := by
    simp [frame, vs, d02Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 eps) := by
    simp [frame, vs, d02Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfro : frame.ro = false := by simp [frame, hro]
  let a := if fgt (dabsM o1) eps = true then 1 else 0
  let b := if fgt (dabsM o2) eps = true then 1 else 0
  let c := if fgt o1 0 = true then 1 else 0
  let d := if fgt o2 0 = true then 1 else 0
  let u1 := { frame with locals := (frame.locals.upd 10 (.f64 o1)).upd 11 (.f64 o2) }
  let u2 := { u1 with locals := u1.locals.upd 12 (.f64 eps) }
  have hm10 : StepCall d02Prog frame (.mov 10 0) .normal
      { frame with locals := frame.locals.upd 10 (.f64 o1) } := by
    apply StepCall.lift
    apply StepF.mov
    exact hf0
  have hm11 : StepCall d02Prog { frame with locals := frame.locals.upd 10 (.f64 o1) }
      (.mov 11 1) .normal u1 := by
    apply StepCall.lift
    apply StepF.mov
    simp [u1, Locals.upd, hf1]
  have hm12 : StepCall d02Prog u1 (.mov 12 2) .normal u2 := by
    apply StepCall.lift
    apply StepF.mov
    simpa [u2, u1, Locals.upd] using hf2
  let u3 := { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) }
  have hD1 : StepCall d02Prog u2 (.call (some 4) 9 #[10]) .normal u3 := by
    have hb := tobj_dabs_call_summary u2 4 10 o1 (by simpa [u2, u1, Locals.upd] using (by simp [u1, Locals.upd] : u1.locals 10 = some (.f64 o1))) (by simp [u2, u1, hfro])
    have hb2 : StepCall prog u2 (.call (some 4) 9 #[10]) .normal
        { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) } := by simpa using hb
    have hb3 : StepCall n4DecisionProg u2 (.call (some 4) 9 #[10]) .normal
        { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) } :=
      stepCall_weaken_append (p := prog) (q := #[gtFunc, combineFunc]) hb2
    have hb4 : StepCall d02Prog u2 (.call (some 4) 9 #[10]) .normal
        { u2 with locals := u2.locals.upd 4 (.f64 (dabsM o1)) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u3] using hb4
  let u4 := { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) }
  have hG1 : StepCall d02Prog u3 (.call (some 0) fid_gt #[4, 12]) .normal u4 := by
    have hb := gt_call_summary u3 0 4 12 (dabsM o1) eps
      (by simp [u4, u3, Locals.upd]) (by simp [u4, u3, u2, Locals.upd])
    have hb2 : StepCall gtProg u3 (.call (some 0) fid_gt #[4, 12]) .normal
        { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) } := by simpa [a] using hb
    have hb3 : StepCall n4DecisionProg u3 (.call (some 0) fid_gt #[4, 12]) .normal
        { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u3 (.call (some 0) fid_gt #[4, 12]) .normal
        { u3 with locals := u3.locals.upd 0 (.int IntTy.i32 a) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u4] using hb4
  let u5 := { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) }
  have hD2 : StepCall d02Prog u4 (.call (some 5) 9 #[11]) .normal u5 := by
    have h11u4 : u4.locals 11 = some (.f64 o2) := by simp [u4, u3, u2, u1, Locals.upd]
    have hro4 : u4.ro = false := by simp [u4, u3, u2, u1, hfro]
    have hb := tobj_dabs_call_summary u4 5 11 o2 h11u4 hro4
    have hb2 : StepCall prog u4 (.call (some 5) 9 #[11]) .normal
        { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) } := by simpa using hb
    have hb3 : StepCall n4DecisionProg u4 (.call (some 5) 9 #[11]) .normal
        { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) } :=
      stepCall_weaken_append (p := prog) (q := #[gtFunc, combineFunc]) hb2
    have hb4 : StepCall d02Prog u4 (.call (some 5) 9 #[11]) .normal
        { u4 with locals := u4.locals.upd 5 (.f64 (dabsM o2)) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u5] using hb4
  let u6 := { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) }
  have hG2 : StepCall d02Prog u5 (.call (some 1) fid_gt #[5, 12]) .normal u6 := by
    have hb := gt_call_summary u5 1 5 12 (dabsM o2) eps
      (by simp [u6, u5, Locals.upd]) (by simp [u6, u5, u4, u3, u2, Locals.upd])
    have hb2 : StepCall gtProg u5 (.call (some 1) fid_gt #[5, 12]) .normal
        { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) } := by simpa [b] using hb
    have hb3 : StepCall n4DecisionProg u5 (.call (some 1) fid_gt #[5, 12]) .normal
        { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u5 (.call (some 1) fid_gt #[5, 12]) .normal
        { u5 with locals := u5.locals.upd 1 (.int IntTy.i32 b) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u6] using hb4
  let u7 := { u6 with locals := u6.locals.upd 6 (.f64 0) }
  have hc6 : StepCall d02Prog u6 (.const 6 (.f64 0)) .normal u7 := StepCall.lift StepF.const
  let u8 := { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) }
  have hG3 : StepCall d02Prog u7 (.call (some 2) fid_gt #[10, 6]) .normal u8 := by
    have hb := gt_call_summary u7 2 10 6 o1 0
      (by simp [u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]) (by simp [u8, u7, Locals.upd])
    have hb2 : StepCall gtProg u7 (.call (some 2) fid_gt #[10, 6]) .normal
        { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) } := by simpa [c] using hb
    have hb3 : StepCall n4DecisionProg u7 (.call (some 2) fid_gt #[10, 6]) .normal
        { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u7 (.call (some 2) fid_gt #[10, 6]) .normal
        { u7 with locals := u7.locals.upd 2 (.int IntTy.i32 c) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u8] using hb4
  let u9 := { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) }
  have hG4 : StepCall d02Prog u8 (.call (some 3) fid_gt #[11, 6]) .normal u9 := by
    have h11u8 : u8.locals 11 = some (.f64 o2) := by simp [u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    have h6u8 : u8.locals 6 = some (.f64 0) := by simp [u8, u7, Locals.upd]
    have hb := gt_call_summary u8 3 11 6 o2 0 h11u8 h6u8
    have hb2 : StepCall gtProg u8 (.call (some 3) fid_gt #[11, 6]) .normal
        { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) } := by simpa [d] using hb
    have hb3 : StepCall n4DecisionProg u8 (.call (some 3) fid_gt #[11, 6]) .normal
        { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) } :=
      stepCall_weaken_append (p := gtProg) (q := #[combineFunc]) hb2
    have hb4 : StepCall d02Prog u8 (.call (some 3) fid_gt #[11, 6]) .normal
        { u8 with locals := u8.locals.upd 3 (.int IntTy.i32 d) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb3
    simpa [u9] using hb4
  let u10 := { u9 with locals := u9.locals.upd 7 (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)) }
  have hComb : StepCall d02Prog u9 (.call (some 7) fid_combine #[0, 1, 2, 3]) .normal u10 := by
    have hb := combine_call_summary u9 7 a b c d
      (by simp [u9, u8, u7, u6, u5, u4, Locals.upd, a])
      (by simp [u9, u8, u7, u6, u5, Locals.upd, b])
      (by simp [u9, u8, Locals.upd, c]) (by simp [u9, Locals.upd, d])
    have hb2 : StepCall n4DecisionProg u9 (.call (some 7) fid_combine #[0, 1, 2, 3]) .normal
        { u9 with locals := u9.locals.upd 7 (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)) } := by
      simpa using hb
    have hb3 : StepCall d02Prog u9 (.call (some 7) fid_combine #[0, 1, 2, 3]) .normal
        { u9 with locals := u9.locals.upd 7 (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)) } :=
      stepCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) hb2
    simpa [u10] using hb3
  have hret : StepCall d02Prog u10 (.ret (some 7))
      (.ret (some (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)))) u10 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [u10, Locals.upd]
  have hrun : BlockRunsCall d02Prog frame d02Func 0
      (.ret (some (.int IntTy.i32 (a &&& b &&& if c = d then 1 else 0)))) u10 := by
    unfold d02Func
    exact BlockRunsCall.ret (RunsCall.step hm10 (RunsCall.step hm11 (RunsCall.step hm12
      (RunsCall.step hD1 (RunsCall.step hG1 (RunsCall.step hD2 (RunsCall.step hG2
      (RunsCall.step hc6 (RunsCall.step hG3 (RunsCall.step hG4
      (RunsCall.step hComb (RunsCall.stop hret (by simp)))))))))))))
  have hid : a &&& b &&& (if c = d then 1 else 0) = convexDecision o1 o2 eps := by
    simp [a, b, c, d, convexDecision]
    by_cases hA : fgt (dabsM o1) eps = true <;>
    by_cases hB : fgt (dabsM o2) eps = true <;>
    by_cases hC : fgt o1 0 = true <;>
    by_cases hD : fgt o2 0 = true <;>
    simp [hA, hB, hC, hD]
  have hf : d02Prog.getFunc fid_d02 = some d02Func := by
    change (n4DecisionProg ++ #[d02Func])[n4DecisionProg.size]? = some d02Func
    simp
  have hargs : readArgs s.locals #[ra, rb, rc] = some #[.f64 o1, .f64 o2, .f64 eps] := by
    simp [readArgs, h0, h1, h2]
  have hstep := StepCall.callSome (p := d02Prog) (dst := dst) (f := fid_d02)
    (args := #[ra, rb, rc]) (vs := vs) (fn := d02Func)
    (v := .int IntTy.i32 (a &&& b &&& if c = d then 1 else 0))
    (s' := u10) hargs hf rfl hrun
  simpa [frame, hid, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hstep

/-! `d13` is the same decision applied to `(o123, o130, eps)`. -/

theorem d13_call_summary (s : State) (dst : Reg) (o1 o2 eps : Nat)
    (h0 : s.locals 0 = some (.f64 o1))
    (h1 : s.locals 1 = some (.f64 o2))
    (h2 : s.locals 2 = some (.f64 eps))
    (hro : s.ro = false) :
    StepCall d02Prog s (.call (some dst) fid_d02 #[0, 1, 2]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (convexDecision o1 o2 eps)) } :=
  d02_call_summary s dst o1 o2 eps h0 h1 h2 hro

end Obj.C0
