import Obj.C0.BBoxFallback
import Obj.C0.Newell

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! Call-shaped helpers for bbox span/drop and fallback writes. -/

def bboxSpan (mx mn : Nat) : Nat := nwSub mx mn

def bboxSpanFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .sub .f64 0 1, .ret (some 2)].toArray
  ]

def bboxLtFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .lt .f64 0 1, .ret (some 2)].toArray
  ]

def bboxRefFunc : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    [.const 3 (.int IntTy.u32 0), .bin 4 .eq (some IntTy.u32) 0 3,
     .branch 4 1 2].toArray,
    [.ret (some 1)].toArray,
    [.ret (some 2)].toArray
  ]

def fid_span : Nat := prog.size
def fid_lt : Nat := prog.size + 1
def fid_ref : Nat := prog.size + 2
def fid_drop : Nat := prog.size + 3

/-!
Drop-axis selection. Params: span0 (reg 0), span1 (reg 1), span2 (reg 2).
Registers: 3 = drop, 4/5/6 = temporaries. Mirrors the C:
  int drop = 0;
  if (span1 < span0) drop = 1;
  if (span2 < (drop == 0 ? span0 : (drop == 1 ? span1 : span2))) drop = 2;
-/
def bboxDropFunc : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    [.const 3 (.int IntTy.u32 0), .call (some 4) fid_lt #[1, 0],
     .branch 4 1 2].toArray,
    [.const 3 (.int IntTy.u32 1), .jump 2].toArray,
    [.call (some 5) fid_ref #[3, 0, 1],
     .call (some 6) fid_lt #[2, 5],
     .branch 6 3 4].toArray,
    [.const 3 (.int IntTy.u32 2), .jump 4].toArray,
    [.ret (some 3)].toArray
  ]

def bboxProg2 : Prog := prog ++
  #[bboxSpanFunc, bboxLtFunc, bboxRefFunc, bboxDropFunc]

theorem bboxDropFunc_eq0 : bboxDropFunc.block 0 =
    [.const 3 (.int IntTy.u32 0), .call (some 4) fid_lt #[1, 0], .branch 4 1 2] := rfl
theorem bboxDropFunc_eq1 : bboxDropFunc.block 1 =
    [.const 3 (.int IntTy.u32 1), .jump 2] := rfl
theorem bboxDropFunc_eq2 : bboxDropFunc.block 2 =
    [.call (some 5) fid_ref #[3, 0, 1], .call (some 6) fid_lt #[2, 5], .branch 6 3 4] := rfl
theorem bboxDropFunc_eq3 : bboxDropFunc.block 3 =
    [.const 3 (.int IntTy.u32 2), .jump 4] := rfl
theorem bboxDropFunc_eq4 : bboxDropFunc.block 4 = [.ret (some 3)] := rfl

theorem span_call_summary (s : State) (dst mxreg mnreg : Reg) (mx mn : Nat)
    (hmx : s.locals mxreg = some (.f64 mx))
    (hmn : s.locals mnreg = some (.f64 mn)) :
    StepCall bboxProg2 s (.call (some dst) fid_span #[mxreg, mnreg]) .normal
      { s with locals := s.locals.upd dst (.f64 (bboxSpan mx mn)) } := by
  let vs : Array Val := #[.f64 mx, .f64 mn]
  let frame : State := ⟨frameLocals bboxSpanFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 mx) := by
    simp [frame, vs, bboxSpanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 mn) := by
    simp [frame, vs, bboxSpanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hbin : StepF bboxProg2 frame (.fbin 2 .sub .f64 0 1) .normal
      { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) } := by
    apply StepF.fbin (va := .f64 mx) (vb := .f64 mn) (v := .f64 (bboxSpan mx mn))
    · exact h0
    · exact h1
    · simp [bboxSpan, Memory.evalFBin, nwSub]
  have hret : StepF bboxProg2 { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) }
      (.ret (some 2)) (.ret (some (.f64 (bboxSpan mx mn))))
      { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) } := by
    apply StepF.retSome
    simp [Locals.upd]
  have hrun : BlockRuns bboxProg2 frame bboxSpanFunc 0 (.ret (some (.f64 (bboxSpan mx mn))))
      { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) } := by
    unfold bboxSpanFunc
    exact BlockRuns.ret (RunsF.step hbin (RunsF.stop hret (by simp)))
  have hstep := StepCall.callSome (dst := dst) (f := fid_span) (args := #[mxreg, mnreg])
    (vs := vs) (fn := bboxSpanFunc) (v := .f64 (bboxSpan mx mn))
    (s' := { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) })
    (readArgs_pair hmx hmn) (by simp [bboxProg2, fid_span, Prog.getFunc]) rfl
    (BlockRuns.toCall hrun)
  simpa [frame, vs, bboxSpan] using hstep

theorem lt_call_summary (s : State) (dst areg breg : Reg) (a b : Nat)
    (ha : s.locals areg = some (.f64 a))
    (hb : s.locals breg = some (.f64 b)) :
    StepCall bboxProg2 s (.call (some dst) fid_lt #[areg, breg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (if Float.lt (Memory.f64Of a) (Memory.f64Of b) then 1 else 0)) } := by
  let vs : Array Val := #[.f64 a, .f64 b]
  let frame : State := ⟨frameLocals bboxLtFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 a) := by
    simp [frame, vs, bboxLtFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 b) := by
    simp [frame, vs, bboxLtFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases h : Float.lt (Memory.f64Of a) (Memory.f64Of b) = true
  · have hbin : StepF bboxProg2 frame (.fbin 2 .lt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.fbin (va := .f64 a) (vb := .f64 b) (v := .int IntTy.i32 1)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hret : StepF bboxProg2 { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
        (.ret (some 2)) (.ret (some (.int IntTy.i32 1)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.retSome
      simp [Locals.upd]
    have hrun : BlockRuns bboxProg2 frame bboxLtFunc 0 (.ret (some (.int IntTy.i32 1)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      unfold bboxLtFunc
      exact BlockRuns.ret (RunsF.step hbin (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_lt) (args := #[areg, breg])
      (vs := vs) (fn := bboxLtFunc) (v := .int IntTy.i32 1)
      (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) })
      (readArgs_pair ha hb) (by simp [bboxProg2, fid_lt, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, h] using hstep
  · have hbin : StepF bboxProg2 frame (.fbin 2 .lt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.fbin (va := .f64 a) (vb := .f64 b) (v := .int IntTy.i32 0)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hret : StepF bboxProg2 { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
        (.ret (some 2)) (.ret (some (.int IntTy.i32 0)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.retSome
      simp [Locals.upd]
    have hrun : BlockRuns bboxProg2 frame bboxLtFunc 0 (.ret (some (.int IntTy.i32 0)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      unfold bboxLtFunc
      exact BlockRuns.ret (RunsF.step hbin (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_lt) (args := #[areg, breg])
      (vs := vs) (fn := bboxLtFunc) (v := .int IntTy.i32 0)
      (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) })
      (readArgs_pair ha hb) (by simp [bboxProg2, fid_lt, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, h] using hstep



theorem ref_call_summary (s : State) (dst dreg s0reg s1reg : Reg) (d s0 s1 : Nat)
    (hd : s.locals dreg = some (.int IntTy.u32 d))
    (hs0 : s.locals s0reg = some (.f64 s0))
    (hs1 : s.locals s1reg = some (.f64 s1)) :
    StepCall bboxProg2 s (.call (some dst) fid_ref #[dreg, s0reg, s1reg]) .normal
      { s with locals := s.locals.upd dst (.f64 (if d = 0 then s0 else s1)) } := by
  let vs : Array Val := #[.int IntTy.u32 d, .f64 s0, .f64 s1]
  let frame : State := ⟨frameLocals bboxRefFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.int IntTy.u32 d) := by
    simp [frame, vs, bboxRefFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 s0) := by
    simp [frame, vs, bboxRefFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h2 : frame.locals 2 = some (.f64 s1) := by
    simp [frame, vs, bboxRefFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases hd0 : d = 0
  · let c1 : State := { frame with locals := frame.locals.upd 3 (.int IntTy.u32 0) }
    have hc3 : StepF bboxProg2 frame (.const 3 (.int IntTy.u32 0)) .normal c1 := StepF.const
    have heq : StepF bboxProg2 c1 (.bin 4 .eq (some IntTy.u32) 0 3) .normal
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      apply StepF.bin (va := .int IntTy.u32 d) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
      · simpa [c1, Locals.upd, hd0] using h0
      · simp [c1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd0]
    have hbr : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) }
        (.branch 4 1 2) (.jump 1) { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) }
        (.ret (some 1)) (.ret (some (.f64 s0)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      apply StepF.retSome
      simp [c1, Locals.upd, h1]
    have hrun : BlockRuns bboxProg2 frame bboxRefFunc 0 (.ret (some (.f64 s0)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      unfold bboxRefFunc
      exact BlockRuns.jump (RunsF.step hc3 (RunsF.step heq (RunsF.stop hbr (by simp))))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_ref)
      (args := #[dreg, s0reg, s1reg]) (vs := vs) (fn := bboxRefFunc)
      (v := .f64 s0) (s' := { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) })
      (by simp [readArgs, vs, hd, hs0, hs1]) (by simp [bboxProg2, fid_ref, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, hd0] using hstep
  · let c1 : State := { frame with locals := frame.locals.upd 3 (.int IntTy.u32 0) }
    have hc3 : StepF bboxProg2 frame (.const 3 (.int IntTy.u32 0)) .normal c1 := StepF.const
    have heq : StepF bboxProg2 c1 (.bin 4 .eq (some IntTy.u32) 0 3) .normal
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      apply StepF.bin (va := .int IntTy.u32 d) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
      · simpa [c1, Locals.upd, hd0] using h0
      · simp [c1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd0]
    have hbr : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) }
        (.branch 4 1 2) (.jump 2) { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) }
        (.ret (some 2)) (.ret (some (.f64 s1)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      apply StepF.retSome
      simp [c1, Locals.upd, h2]
    have hrun : BlockRuns bboxProg2 frame bboxRefFunc 0 (.ret (some (.f64 s1)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      unfold bboxRefFunc
      exact BlockRuns.jump (RunsF.step hc3 (RunsF.step heq (RunsF.stop hbr (by simp))))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_ref)
      (args := #[dreg, s0reg, s1reg]) (vs := vs) (fn := bboxRefFunc)
      (v := .f64 s1) (s' := { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) })
      (by simp [readArgs, vs, hd, hs0, hs1]) (by simp [bboxProg2, fid_ref, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, hd0] using hstep

/-! Drop-axis value: which axis has the smallest extent. -/
def bboxDrop (s0 s1 s2 : Nat) : Nat :=
  let d1 := if Float.lt (Memory.f64Of s1) (Memory.f64Of s0) = true then 1 else 0
  if Float.lt (Memory.f64Of s2)
       (Memory.f64Of (if d1 = 0 then s0 else s1)) = true then 2 else d1

theorem drop_call_summary (s : State) (dst s0reg s1reg s2reg : Reg) (s0 s1 s2 : Nat)
    (hs0 : s.locals s0reg = some (.f64 s0))
    (hs1 : s.locals s1reg = some (.f64 s1))
    (hs2 : s.locals s2reg = some (.f64 s2)) :
    StepCall bboxProg2 s (.call (some dst) fid_drop #[s0reg, s1reg, s2reg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.u32 (bboxDrop s0 s1 s2)) } := by
  let vs : Array Val := #[.f64 s0, .f64 s1, .f64 s2]
  let frame : State := ⟨frameLocals bboxDropFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 s0) := by
    simp [frame, vs, bboxDropFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 s1) := by
    simp [frame, vs, bboxDropFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h2 : frame.locals 2 = some (.f64 s2) := by
    simp [frame, vs, bboxDropFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases hlt1 : Float.lt (Memory.f64Of s1) (Memory.f64Of s0) = true
  · -- drop = 1 after the first test
    let c1 : State := { frame with locals := frame.locals.upd 3 (.int IntTy.u32 0) }
    have hc3 : StepCall bboxProg2 frame (.const 3 (.int IntTy.u32 0)) .normal c1 :=
      StepCall.lift StepF.const
    have hltcall := lt_call_summary c1 4 1 0 s1 s0
      (by simpa [c1, Locals.upd] using h1) (by simpa [c1, Locals.upd] using h0)
    let c2 : State := { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) }
    have hltcall' : StepCall bboxProg2 c1 (.call (some 4) fid_lt #[1, 0]) .normal c2 := by
      simpa [c2, hlt1] using hltcall
    have hbr : StepCall bboxProg2 c2 (.branch 4 1 2) (.jump 1) c2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [c2, c1, Locals.upd]
      · simp [Memory.truthy]
    have hb0 : RunsCall bboxProg2 frame (bboxDropFunc.block 0) (.jump 1) c2 := by
      rw [bboxDropFunc_eq0]
      exact RunsCall.step hc3 (RunsCall.step hltcall' (RunsCall.stop hbr (by simp)))
    -- block 1: drop = 1, jump 2
    let c3 : State := { c2 with locals := c2.locals.upd 3 (.int IntTy.u32 1) }
    have hc3b : StepCall bboxProg2 c2 (.const 3 (.int IntTy.u32 1)) .normal c3 :=
      StepCall.lift StepF.const
    have hj2 : StepCall bboxProg2 c3 (.jump 2) (.jump 2) c3 :=
      StepCall.lift (StepF.jump (target := 2))
    have hb1 : RunsCall bboxProg2 c2 (bboxDropFunc.block 1) (.jump 2) c3 := by
      rw [bboxDropFunc_eq1]
      exact RunsCall.step hc3b (RunsCall.stop hj2 (by simp))
    -- block 2 with drop = 1: ref = s1
    have href := ref_call_summary c3 5 3 0 1 1 s0 s1
      (by simp [c3, c2, c1, Locals.upd]) (by simpa [c3, c2, c1, Locals.upd] using h0)
      (by simpa [c3, c2, c1, Locals.upd] using h1)
    let c4 : State := { c3 with locals := c3.locals.upd 5 (.f64 s1) }
    have href' : StepCall bboxProg2 c3 (.call (some 5) fid_ref #[3, 0, 1]) .normal c4 := by
      simpa [c4] using href
    have hlt2call := lt_call_summary c4 6 2 5 s2 s1
      (by simpa [c4, c3, c2, c1, Locals.upd] using h2) (by simp [c4, c3, c2, c1, Locals.upd])
    by_cases hlt2 : Float.lt (Memory.f64Of s2) (Memory.f64Of s1) = true
    · let c5 : State := { c4 with locals := c4.locals.upd 6 (.int IntTy.i32 1) }
      have hlt2' : StepCall bboxProg2 c4 (.call (some 6) fid_lt #[2, 5]) .normal c5 := by
        simpa [c5, hlt2] using hlt2call
      have hbr2 : StepCall bboxProg2 c5 (.branch 6 3 4) (.jump 3) c5 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [c5, c4, c3, c2, c1, Locals.upd]
        · simp [Memory.truthy]
      have hb2 : RunsCall bboxProg2 c3 (bboxDropFunc.block 2) (.jump 3) c5 := by
        rw [bboxDropFunc_eq2]
        exact RunsCall.step href' (RunsCall.step hlt2' (RunsCall.stop hbr2 (by simp)))
      let c6 : State := { c5 with locals := c5.locals.upd 3 (.int IntTy.u32 2) }
      have hc3c : StepCall bboxProg2 c5 (.const 3 (.int IntTy.u32 2)) .normal c6 :=
        StepCall.lift StepF.const
      have hj4 : StepCall bboxProg2 c6 (.jump 4) (.jump 4) c6 :=
        StepCall.lift (StepF.jump (target := 4))
      have hb3 : RunsCall bboxProg2 c5 (bboxDropFunc.block 3) (.jump 4) c6 := by
        rw [bboxDropFunc_eq3]
        exact RunsCall.step hc3c (RunsCall.stop hj4 (by simp))
      have hret : StepCall bboxProg2 c6 (.ret (some 3)) (.ret (some (.int IntTy.u32 2))) c6 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [c6, c5, c4, c3, c2, c1, Locals.upd]
      have hb4 : RunsCall bboxProg2 c6 (bboxDropFunc.block 4)
          (.ret (some (.int IntTy.u32 2))) c6 := by
        rw [bboxDropFunc_eq4]
        exact RunsCall.stop hret (by simp)
      have hrun : BlockRunsCall bboxProg2 frame bboxDropFunc 0
          (.ret (some (.int IntTy.u32 2))) c6 :=
        BlockRunsCall.jump hb0 (BlockRunsCall.jump hb1
          (BlockRunsCall.jump hb2 (BlockRunsCall.jump hb3 (BlockRunsCall.ret hb4))))
      have hstep := StepCall.callSome (dst := dst) (f := fid_drop)
        (args := #[s0reg, s1reg, s2reg]) (vs := vs) (fn := bboxDropFunc)
        (v := .int IntTy.u32 2) (s' := c6)
        (by simp [readArgs, vs, hs0, hs1, hs2])
        (by simp [bboxProg2, fid_drop, Prog.getFunc]) rfl hrun
      simpa [frame, vs, bboxDrop, hlt1, hlt2] using hstep
    · let c5 : State := { c4 with locals := c4.locals.upd 6 (.int IntTy.i32 0) }
      have hlt2' : StepCall bboxProg2 c4 (.call (some 6) fid_lt #[2, 5]) .normal c5 := by
        simpa [c5, hlt2] using hlt2call
      have hbr2 : StepCall bboxProg2 c5 (.branch 6 3 4) (.jump 4) c5 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [c5, c4, c3, c2, c1, Locals.upd]
        · simp [Memory.truthy]
      have hb2 : RunsCall bboxProg2 c3 (bboxDropFunc.block 2) (.jump 4) c5 := by
        rw [bboxDropFunc_eq2]
        exact RunsCall.step href' (RunsCall.step hlt2' (RunsCall.stop hbr2 (by simp)))
      have hret : StepCall bboxProg2 c5 (.ret (some 3)) (.ret (some (.int IntTy.u32 1))) c5 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [c5, c4, c3, c2, c1, Locals.upd]
      have hb4 : RunsCall bboxProg2 c5 (bboxDropFunc.block 4)
          (.ret (some (.int IntTy.u32 1))) c5 := by
        rw [bboxDropFunc_eq4]
        exact RunsCall.stop hret (by simp)
      have hrun : BlockRunsCall bboxProg2 frame bboxDropFunc 0
          (.ret (some (.int IntTy.u32 1))) c5 :=
        BlockRunsCall.jump hb0 (BlockRunsCall.jump hb1
          (BlockRunsCall.jump hb2 (BlockRunsCall.ret hb4)))
      have hstep := StepCall.callSome (dst := dst) (f := fid_drop)
        (args := #[s0reg, s1reg, s2reg]) (vs := vs) (fn := bboxDropFunc)
        (v := .int IntTy.u32 1) (s' := c5)
        (by simp [readArgs, vs, hs0, hs1, hs2])
        (by simp [bboxProg2, fid_drop, Prog.getFunc]) rfl hrun
      simpa [frame, vs, bboxDrop, hlt1, hlt2] using hstep
  · -- drop = 0 after the first test
    let c1 : State := { frame with locals := frame.locals.upd 3 (.int IntTy.u32 0) }
    have hc3 : StepCall bboxProg2 frame (.const 3 (.int IntTy.u32 0)) .normal c1 :=
      StepCall.lift StepF.const
    have hltcall := lt_call_summary c1 4 1 0 s1 s0
      (by simpa [c1, Locals.upd] using h1) (by simpa [c1, Locals.upd] using h0)
    let c2 : State := { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) }
    have hltcall' : StepCall bboxProg2 c1 (.call (some 4) fid_lt #[1, 0]) .normal c2 := by
      simpa [c2, hlt1] using hltcall
    have hbr : StepCall bboxProg2 c2 (.branch 4 1 2) (.jump 2) c2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [c2, c1, Locals.upd]
      · simp [Memory.truthy]
    have hb0 : RunsCall bboxProg2 frame (bboxDropFunc.block 0) (.jump 2) c2 := by
      rw [bboxDropFunc_eq0]
      exact RunsCall.step hc3 (RunsCall.step hltcall' (RunsCall.stop hbr (by simp)))
    -- block 2 with drop = 0: ref = s0
    have href := ref_call_summary c2 5 3 0 1 0 s0 s1
      (by simp [c2, c1, Locals.upd]) (by simpa [c2, c1, Locals.upd] using h0)
      (by simpa [c2, c1, Locals.upd] using h1)
    let c4 : State := { c2 with locals := c2.locals.upd 5 (.f64 s0) }
    have href' : StepCall bboxProg2 c2 (.call (some 5) fid_ref #[3, 0, 1]) .normal c4 := by
      simpa [c4] using href
    have hlt2call := lt_call_summary c4 6 2 5 s2 s0
      (by simpa [c4, c2, c1, Locals.upd] using h2) (by simp [c4, c2, c1, Locals.upd])
    by_cases hlt2 : Float.lt (Memory.f64Of s2) (Memory.f64Of s0) = true
    · let c5 : State := { c4 with locals := c4.locals.upd 6 (.int IntTy.i32 1) }
      have hlt2' : StepCall bboxProg2 c4 (.call (some 6) fid_lt #[2, 5]) .normal c5 := by
        simpa [c5, hlt2] using hlt2call
      have hbr2 : StepCall bboxProg2 c5 (.branch 6 3 4) (.jump 3) c5 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [c5, c4, c2, c1, Locals.upd]
        · simp [Memory.truthy]
      have hb2 : RunsCall bboxProg2 c2 (bboxDropFunc.block 2) (.jump 3) c5 := by
        rw [bboxDropFunc_eq2]
        exact RunsCall.step href' (RunsCall.step hlt2' (RunsCall.stop hbr2 (by simp)))
      let c6 : State := { c5 with locals := c5.locals.upd 3 (.int IntTy.u32 2) }
      have hc3c : StepCall bboxProg2 c5 (.const 3 (.int IntTy.u32 2)) .normal c6 :=
        StepCall.lift StepF.const
      have hj4 : StepCall bboxProg2 c6 (.jump 4) (.jump 4) c6 :=
        StepCall.lift (StepF.jump (target := 4))
      have hb3 : RunsCall bboxProg2 c5 (bboxDropFunc.block 3) (.jump 4) c6 := by
        rw [bboxDropFunc_eq3]
        exact RunsCall.step hc3c (RunsCall.stop hj4 (by simp))
      have hret : StepCall bboxProg2 c6 (.ret (some 3)) (.ret (some (.int IntTy.u32 2))) c6 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [c6, c5, c4, c2, c1, Locals.upd]
      have hb4 : RunsCall bboxProg2 c6 (bboxDropFunc.block 4)
          (.ret (some (.int IntTy.u32 2))) c6 := by
        rw [bboxDropFunc_eq4]
        exact RunsCall.stop hret (by simp)
      have hrun : BlockRunsCall bboxProg2 frame bboxDropFunc 0
          (.ret (some (.int IntTy.u32 2))) c6 :=
        BlockRunsCall.jump hb0
          (BlockRunsCall.jump hb2 (BlockRunsCall.jump hb3 (BlockRunsCall.ret hb4)))
      have hstep := StepCall.callSome (dst := dst) (f := fid_drop)
        (args := #[s0reg, s1reg, s2reg]) (vs := vs) (fn := bboxDropFunc)
        (v := .int IntTy.u32 2) (s' := c6)
        (by simp [readArgs, vs, hs0, hs1, hs2])
        (by simp [bboxProg2, fid_drop, Prog.getFunc]) rfl hrun
      simpa [frame, vs, bboxDrop, hlt1, hlt2] using hstep
    · let c5 : State := { c4 with locals := c4.locals.upd 6 (.int IntTy.i32 0) }
      have hlt2' : StepCall bboxProg2 c4 (.call (some 6) fid_lt #[2, 5]) .normal c5 := by
        simpa [c5, hlt2] using hlt2call
      have hbr2 : StepCall bboxProg2 c5 (.branch 6 3 4) (.jump 4) c5 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [c5, c4, c2, c1, Locals.upd]
        · simp [Memory.truthy]
      have hb2 : RunsCall bboxProg2 c2 (bboxDropFunc.block 2) (.jump 4) c5 := by
        rw [bboxDropFunc_eq2]
        exact RunsCall.step href' (RunsCall.step hlt2' (RunsCall.stop hbr2 (by simp)))
      have hret : StepCall bboxProg2 c5 (.ret (some 3)) (.ret (some (.int IntTy.u32 0))) c5 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [c5, c4, c2, c1, Locals.upd]
      have hb4 : RunsCall bboxProg2 c5 (bboxDropFunc.block 4)
          (.ret (some (.int IntTy.u32 0))) c5 := by
        rw [bboxDropFunc_eq4]
        exact RunsCall.stop hret (by simp)
      have hrun : BlockRunsCall bboxProg2 frame bboxDropFunc 0
          (.ret (some (.int IntTy.u32 0))) c5 :=
        BlockRunsCall.jump hb0
          (BlockRunsCall.jump hb2 (BlockRunsCall.ret hb4))
      have hstep := StepCall.callSome (dst := dst) (f := fid_drop)
        (args := #[s0reg, s1reg, s2reg]) (vs := vs) (fn := bboxDropFunc)
        (v := .int IntTy.u32 0) (s' := c5)
        (by simp [readArgs, vs, hs0, hs1, hs2])
        (by simp [bboxProg2, fid_drop, Prog.getFunc]) rfl hrun
      simpa [frame, vs, bboxDrop, hlt1, hlt2] using hstep
end Obj.C0
