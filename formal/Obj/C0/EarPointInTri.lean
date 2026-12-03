import Obj.C0.EarMemStep
import Obj.C0.EarDecision

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-- Pure model of `tobj_point_in_tri` for 2D points given as `(x, y)` Nat
pairs of f64 bit patterns. -/
def pointInTriPt (p a b c : Nat × Nat) (wind eps : Nat) : Bool :=
  let d1 := fmulBits wind (orient2d a.1 a.2 b.1 b.2 p.1 p.2)
  let d2 := fmulBits wind (orient2d b.1 b.2 c.1 c.2 p.1 p.2)
  let d3 := fmulBits wind (orient2d c.1 c.2 a.1 a.2 p.1 p.2)
  fgt' d1 eps && fgt' d2 eps && fgt' d3 eps

/-- Pure model of the blocked scan: any reflex candidate strictly inside. -/
def blockedScan (cands : List (Nat × Nat)) (pp pc pn : Nat × Nat) (wind eps : Nat) : Bool :=
  cands.any (fun r => pointInTriPt r pp pc pn wind eps)

def blockedBit (cands : List (Nat × Nat)) (pp pc pn : Nat × Nat) (wind eps : Nat) : Nat :=
  if blockedScan cands pp pc pn wind eps then 1 else 0

theorem blockedBit_zero_or_one (cands pp pc pn wind eps) :
    blockedBit cands pp pc pn wind eps = 0 ∨ blockedBit cands pp pc pn wind eps = 1 := by
  unfold blockedBit; split <;> simp

theorem blockedScan_nil (pp pc pn wind eps) :
    blockedScan [] pp pc pn wind eps = false := rfl

theorem blockedScan_cons (r rs pp pc pn wind eps) :
    blockedScan (r :: rs) pp pc pn wind eps =
      (pointInTriPt r pp pc pn wind eps || blockedScan rs pp pc pn wind eps) := rfl

/-- `clipDecision` with the computed blocked bit: a convex corner is clipped
iff the blocked scan is empty. -/
theorem clipDecision_blockedBit (raw wind eps : Nat)
    (cands : List (Nat × Nat)) (pp pc pn : Nat × Nat) :
    (clipDecision raw wind eps (blockedBit cands pp pc pn wind eps)).1 =
      if fle (dabsM raw) eps then 1
      else if fgt' (fmulBits wind raw) eps then
        (if blockedScan cands pp pc pn wind eps then 0 else 1) else 0 := by
  unfold clipDecision blockedBit
  by_cases hd : fle (dabsM raw) eps = true
  · simp [hd]
  · by_cases hc : fgt' (fmulBits wind raw) eps = true
    · by_cases hb : blockedScan cands pp pc pn wind eps = true <;> simp [hd, hc, hb, blockedBit]
    · simp [hd, hc, blockedBit]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Executable FlatC point-in-triangle function. Params:
`p0 p1 a0 a1 b0 b1 c0 c1 wind eps`. Calls `orient2d` three times, multiplies by
`wind`, compares strictly above `eps`, and ANDs the three bits into reg 20. -/
def pointInTriFunc : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  entry := 0
  blocks := #[
    ([.call (some 10) fid_earOrient2d #[2, 3, 4, 5, 0, 1],
      .fbin 11 .mul .f64 8 10,
      .call (some 12) fid_earOrient2d #[4, 5, 6, 7, 0, 1],
      .fbin 13 .mul .f64 8 12,
      .call (some 14) fid_earOrient2d #[6, 7, 2, 3, 0, 1],
      .fbin 15 .mul .f64 8 14,
      .fbin 16 .gt .f64 11 9,
      .fbin 17 .gt .f64 13 9,
      .fbin 18 .gt .f64 15 9,
      .bin 19 .band (some IntTy.i32) 16 17,
      .bin 20 .band (some IntTy.i32) 19 18,
      .ret (some 20)] : List Instr).toArray
  ]

def pointInTriProg : Prog := earMemLoopProg ++ #[pointInTriFunc]
def fid_pointInTri : Nat := earMemLoopProg.size

theorem fid_pointInTri_correct :
    Prog.getFunc pointInTriProg fid_pointInTri = some pointInTriFunc := by
  simp [pointInTriProg, fid_pointInTri, Prog.getFunc]

theorem pointInTriFunc_params : pointInTriFunc.params.size = 10 := rfl

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem orient2d_call_pointInTri
    (dst : Nat) (s : State) (a0 a1 b0 b1 c0 c1 : Nat) (r0 r1 r2 r3 r4 r5 : Reg)
    (h0 : s.locals r0 = some (.f64 a0))
    (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0))
    (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0))
    (h5 : s.locals r5 = some (.f64 c1)) :
    ∃ sF, StepCall pointInTriProg s (.call (some dst) fid_earOrient2d
      #[r0, r1, r2, r3, r4, r5]) .normal sF ∧
      sF.locals dst = some (.f64 (orient2d a0 a1 b0 b1 c0 c1)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ dst → sF.locals r = s.locals r) := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  have hargs : readArgs s.locals #[r0, r1, r2, r3, r4, r5] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3, h4, h5]
  have hfpre : earMemLoopProg.getFunc fid_earOrient2d = some orient2dFunc :=
    fid_earOrient2d_correct
  have hf : pointInTriProg.getFunc fid_earOrient2d = some orient2dFunc :=
    getFunc_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc]) hfpre
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hmemB⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hBodyMem : BlockRunsCall earMemLoopProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB := by
    change BlockRunsCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc])
      frame orient2dFunc 0 (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB
    exact blockRunsCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) hBody
  have hBody' : BlockRunsCall pointInTriProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB := by
    change BlockRunsCall (earMemLoopProg ++ #[pointInTriFunc]) frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB
    exact blockRunsCall_weaken_append (p := earMemLoopProg) (q := #[pointInTriFunc]) hBodyMem
  have hstep : StepCall pointInTriProg s (.call (some dst) fid_earOrient2d
      #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)), mem := sB.mem } := by
    exact StepCall.callSome (p := pointInTriProg) (dst := dst) (f := fid_earOrient2d)
      (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := orient2dFunc)
      (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sB) hargs hf rfl hBody'
  refine ⟨{ s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)), mem := sB.mem },
    hstep, ?_, ?_, ?_, ?_⟩
  · simp [Locals.upd]
  · simpa [frame] using hmemB
  · rfl
  · intro r hr; simp [Locals.upd, hr]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem pointInTri_calls
    (s : State) (p0 p1 a0 a1 b0 b1 c0 c1 wind eps : Nat)
    (h0 : s.locals 0 = some (.f64 p0)) (h1 : s.locals 1 = some (.f64 p1))
    (h2 : s.locals 2 = some (.f64 a0)) (h3 : s.locals 3 = some (.f64 a1))
    (h4 : s.locals 4 = some (.f64 b0)) (h5 : s.locals 5 = some (.f64 b1))
    (h6 : s.locals 6 = some (.f64 c0)) (h7 : s.locals 7 = some (.f64 c1))
    (h8 : s.locals 8 = some (.f64 wind)) (h9 : s.locals 9 = some (.f64 eps))
    (hro : s.ro = false) :
    ∃ u3, RunsCall pointInTriProg s
      [.call (some 10) fid_earOrient2d #[2, 3, 4, 5, 0, 1],
       .fbin 11 .mul .f64 8 10,
       .call (some 12) fid_earOrient2d #[4, 5, 6, 7, 0, 1],
       .fbin 13 .mul .f64 8 12,
       .call (some 14) fid_earOrient2d #[6, 7, 2, 3, 0, 1],
       .fbin 15 .mul .f64 8 14] .normal u3 ∧
      u3.locals 11 = some (.f64 (fmulBits wind (orient2d a0 a1 b0 b1 p0 p1))) ∧
      u3.locals 13 = some (.f64 (fmulBits wind (orient2d b0 b1 c0 c1 p0 p1))) ∧
      u3.locals 15 = some (.f64 (fmulBits wind (orient2d c0 c1 a0 a1 p0 p1))) ∧
      u3.locals 9 = some (.f64 eps) ∧ u3.mem = s.mem ∧ u3.ro = s.ro := by
  let d1 := fmulBits wind (orient2d a0 a1 b0 b1 p0 p1)
  let d2 := fmulBits wind (orient2d b0 b1 c0 c1 p0 p1)
  let d3 := fmulBits wind (orient2d c0 c1 a0 a1 p0 p1)
  obtain ⟨s1, hcall1, hloc1, hmem1, hro1, hoth1⟩ :=
    orient2d_call_pointInTri 10 s a0 a1 b0 b1 p0 p1 2 3 4 5 0 1 h2 h3 h4 h5 h0 h1
  let u1 := { s1 with locals := s1.locals.upd 11 (.f64 d1) }
  have hu1_8 : u1.locals 8 = some (.f64 wind) := by
    simpa [u1, Locals.upd, hoth1 8 (by decide)] using h8
  have hu1_4 : u1.locals 4 = some (.f64 b0) := by
    simpa [u1, Locals.upd, hoth1 4 (by decide)] using h4
  have hu1_5 : u1.locals 5 = some (.f64 b1) := by
    simpa [u1, Locals.upd, hoth1 5 (by decide)] using h5
  have hu1_6 : u1.locals 6 = some (.f64 c0) := by
    simpa [u1, Locals.upd, hoth1 6 (by decide)] using h6
  have hu1_7 : u1.locals 7 = some (.f64 c1) := by
    simpa [u1, Locals.upd, hoth1 7 (by decide)] using h7
  have hu1_0 : u1.locals 0 = some (.f64 p0) := by
    simpa [u1, Locals.upd, hoth1 0 (by decide)] using h0
  have hu1_1 : u1.locals 1 = some (.f64 p1) := by
    simpa [u1, Locals.upd, hoth1 1 (by decide)] using h1
  have hm1 : StepCall pointInTriProg s1 (.fbin 11 .mul .f64 8 10) .normal u1 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 (orient2d a0 a1 b0 b1 p0 p1)) (v := .f64 d1)
    · simpa [u1, Locals.upd, hoth1 8 (by decide)] using h8
    · simpa [u1, Locals.upd] using hloc1
    · simp [Memory.evalFBin, fmulBits, d1]
  obtain ⟨s3, hcall2, hloc3, hmem3, hro3, hoth3⟩ :=
    orient2d_call_pointInTri 12 u1 b0 b1 c0 c1 p0 p1 4 5 6 7 0 1
      hu1_4 hu1_5 hu1_6 hu1_7 hu1_0 hu1_1
  let u2 := { s3 with locals := s3.locals.upd 13 (.f64 d2) }
  have hu2_8 : u2.locals 8 = some (.f64 wind) := by
    simpa [u2, u1, Locals.upd, hoth3 8 (by decide), hoth1 8 (by decide)] using h8
  have hu2_6 : u2.locals 6 = some (.f64 c0) := by
    simpa [u2, u1, Locals.upd, hoth3 6 (by decide), hoth1 6 (by decide)] using h6
  have hu2_7 : u2.locals 7 = some (.f64 c1) := by
    simpa [u2, u1, Locals.upd, hoth3 7 (by decide), hoth1 7 (by decide)] using h7
  have hu2_2 : u2.locals 2 = some (.f64 a0) := by
    simpa [u2, u1, Locals.upd, hoth3 2 (by decide), hoth1 2 (by decide)] using h2
  have hu2_3 : u2.locals 3 = some (.f64 a1) := by
    simpa [u2, u1, Locals.upd, hoth3 3 (by decide), hoth1 3 (by decide)] using h3
  have hu2_0 : u2.locals 0 = some (.f64 p0) := by
    simpa [u2, u1, Locals.upd, hoth3 0 (by decide), hoth1 0 (by decide)] using h0
  have hu2_1 : u2.locals 1 = some (.f64 p1) := by
    simpa [u2, u1, Locals.upd, hoth3 1 (by decide), hoth1 1 (by decide)] using h1
  have hm2 : StepCall pointInTriProg s3 (.fbin 13 .mul .f64 8 12) .normal u2 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 (orient2d b0 b1 c0 c1 p0 p1)) (v := .f64 d2)
    · simpa [u2, u1, Locals.upd, hoth3 8 (by decide), hoth1 8 (by decide)] using h8
    · simpa [u2, Locals.upd] using hloc3
    · simp [Memory.evalFBin, fmulBits, d2]
  obtain ⟨s5, hcall3, hloc5, hmem5, hro5, hoth5⟩ :=
    orient2d_call_pointInTri 14 u2 c0 c1 a0 a1 p0 p1 6 7 2 3 0 1
      hu2_6 hu2_7 hu2_2 hu2_3 hu2_0 hu2_1
  let u3 := { s5 with locals := s5.locals.upd 15 (.f64 d3) }
  have hu3_8 : u3.locals 8 = some (.f64 wind) := by
    simpa [u3, u2, u1, Locals.upd, hoth5 8 (by decide), hoth3 8 (by decide), hoth1 8 (by decide)] using h8
  have hu3_9 : u3.locals 9 = some (.f64 eps) := by
    simpa [u3, u2, u1, Locals.upd, hoth5 9 (by decide), hoth3 9 (by decide), hoth1 9 (by decide)] using h9
  have hu3_11 : u3.locals 11 = some (.f64 d1) := by
    simpa [u3, u2, u1, Locals.upd, hoth5 11 (by decide), hoth3 11 (by decide)]
  have hu3_13 : u3.locals 13 = some (.f64 d2) := by
    simpa [u3, u2, Locals.upd, hoth5 13 (by decide)]
  have hm3 : StepCall pointInTriProg s5 (.fbin 15 .mul .f64 8 14) .normal u3 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 (orient2d c0 c1 a0 a1 p0 p1)) (v := .f64 d3)
    · simpa [u3, u2, u1, Locals.upd, hoth5 8 (by decide), hoth3 8 (by decide), hoth1 8 (by decide)] using h8
    · simpa [u3, Locals.upd] using hloc5
    · simp [Memory.evalFBin, fmulBits, d3]
  refine ⟨u3, ?_, hu3_11, hu3_13, ?_, hu3_9, ?_, ?_⟩
  · exact RunsCall.step hcall1 (RunsCall.step hm1 (RunsCall.step hcall2
      (RunsCall.step hm2 (RunsCall.step hcall3 (RunsCall.step hm3 RunsCall.nil)))))
  · simp [u3, Locals.upd, d3]
  · simp [u3, u2, u1, hmem1, hmem3, hmem5]
  · simp [u3, u2, u1, hro5, hro3, hro1]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem pointInTri_finish
    (s : State) (d1 d2 d3 eps : Nat)
    (h11 : s.locals 11 = some (.f64 d1))
    (h13 : s.locals 13 = some (.f64 d2))
    (h15 : s.locals 15 = some (.f64 d3))
    (h9 : s.locals 9 = some (.f64 eps)) :
    ∃ sF, RunsCall pointInTriProg s
      [.fbin 16 .gt .f64 11 9,
       .fbin 17 .gt .f64 13 9,
       .fbin 18 .gt .f64 15 9,
       .bin 19 .band (some IntTy.i32) 16 17,
       .bin 20 .band (some IntTy.i32) 19 18,
       .ret (some 20)]
      (.ret (some (.int IntTy.i32
        (if (fgt' d1 eps && fgt' d2 eps && fgt' d3 eps) then 1 else 0)))) sF ∧
      sF.mem = s.mem := by
  let b1 := if fgt' d1 eps then 1 else 0
  let b2 := if fgt' d2 eps then 1 else 0
  let b3 := if fgt' d3 eps then 1 else 0
  let u1 := { s with locals := s.locals.upd 16 (.int IntTy.i32 b1) }
  have hgt1 : StepCall pointInTriProg s (.fbin 16 .gt .f64 11 9) .normal u1 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 d1) (vb := .f64 eps) (v := .int IntTy.i32 b1)
    · simpa [u1, Locals.upd] using h11
    · simpa [u1, Locals.upd] using h9
    · by_cases hg : fgt' d1 eps <;> simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fgt', b1, hg] <;> rfl
  let u2 := { u1 with locals := u1.locals.upd 17 (.int IntTy.i32 b2) }
  have hgt2 : StepCall pointInTriProg u1 (.fbin 17 .gt .f64 13 9) .normal u2 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 d2) (vb := .f64 eps) (v := .int IntTy.i32 b2)
    · simpa [u2, u1, Locals.upd] using h13
    · simpa [u2, u1, Locals.upd] using h9
    · by_cases hg : fgt' d2 eps <;> simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fgt', b2, hg] <;> rfl
  let u3 := { u2 with locals := u2.locals.upd 18 (.int IntTy.i32 b3) }
  have hgt3 : StepCall pointInTriProg u2 (.fbin 18 .gt .f64 15 9) .normal u3 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 d3) (vb := .f64 eps) (v := .int IntTy.i32 b3)
    · simpa [u3, u2, u1, Locals.upd] using h15
    · simpa [u3, u2, u1, Locals.upd] using h9
    · by_cases hg : fgt' d3 eps <;> simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fgt', b3, hg] <;> rfl
  let u4 := { u3 with locals := u3.locals.upd 19 (.int IntTy.i32 (Nat.land b1 b2)) }
  have hb1 : StepCall pointInTriProg u3 (.bin 19 .band (some IntTy.i32) 16 17) .normal u4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 b1) (vb := .int IntTy.i32 b2)
      (v := .int IntTy.i32 (Nat.land b1 b2))
    · simp [u4, u3, u2, u1, Locals.upd]
    · simp [u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalBin]
  let u5 := { u4 with locals := u4.locals.upd 20 (.int IntTy.i32 (if (fgt' d1 eps && fgt' d2 eps && fgt' d3 eps) then 1 else 0)) }
  have hb2 : StepCall pointInTriProg u4 (.bin 20 .band (some IntTy.i32) 19 18) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 (Nat.land b1 b2)) (vb := .int IntTy.i32 b3)
      (v := .int IntTy.i32 (if (fgt' d1 eps && fgt' d2 eps && fgt' d3 eps) then 1 else 0))
    · simp [u5, u4, u3, u2, u1, Locals.upd]
    · simp [u5, u4, u3, u2, u1, Locals.upd]
    · by_cases h1 : fgt' d1 eps <;> by_cases h2 : fgt' d2 eps <;> by_cases h3 : fgt' d3 eps <;>
      simp [Memory.evalBin, b1, b2, b3, h1, h2, h3]
  let u6 := u5
  have hret : StepCall pointInTriProg u5 (.ret (some 20))
      (.ret (some (.int IntTy.i32 (if (fgt' d1 eps && fgt' d2 eps && fgt' d3 eps) then 1 else 0)))) u5 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [u5, u4, u3, u2, u1, Locals.upd]
  refine ⟨u5, ?_, ?_⟩
  · exact RunsCall.step hgt1 (RunsCall.step hgt2 (RunsCall.step hgt3
      (RunsCall.step hb1 (RunsCall.step hb2 (RunsCall.stop (rest := []) hret (by simp))))))
  · simp [u5, u4, u3, u2, u1]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem pointInTri_block
    (s : State) (p0 p1 a0 a1 b0 b1 c0 c1 wind eps : Nat)
    (h0 : s.locals 0 = some (.f64 p0)) (h1 : s.locals 1 = some (.f64 p1))
    (h2 : s.locals 2 = some (.f64 a0)) (h3 : s.locals 3 = some (.f64 a1))
    (h4 : s.locals 4 = some (.f64 b0)) (h5 : s.locals 5 = some (.f64 b1))
    (h6 : s.locals 6 = some (.f64 c0)) (h7 : s.locals 7 = some (.f64 c1))
    (h8 : s.locals 8 = some (.f64 wind)) (h9 : s.locals 9 = some (.f64 eps))
    (hro : s.ro = false) :
    ∃ sF, RunsCall pointInTriProg s (Func.block pointInTriFunc 0)
      (.ret (some (.int IntTy.i32 (if pointInTriPt (p0,p1) (a0,a1) (b0,b1) (c0,c1) wind eps then 1 else 0)))) sF ∧
      sF.mem = s.mem := by
  obtain ⟨u3, hfirst, h11, h13, h15, h9u, hmc, _hro3⟩ :=
    pointInTri_calls s p0 p1 a0 a1 b0 b1 c0 c1 wind eps h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hro
  obtain ⟨sF, hsecond, hmf⟩ := pointInTri_finish u3
    (fmulBits wind (orient2d a0 a1 b0 b1 p0 p1))
    (fmulBits wind (orient2d b0 b1 c0 c1 p0 p1))
    (fmulBits wind (orient2d c0 c1 a0 a1 p0 p1)) eps h11 h13 h15 h9u
  refine ⟨sF, ?_, ?_⟩
  rw [show Func.block pointInTriFunc 0 =
    [.call (some 10) fid_earOrient2d #[2, 3, 4, 5, 0, 1],
     .fbin 11 .mul .f64 8 10,
     .call (some 12) fid_earOrient2d #[4, 5, 6, 7, 0, 1],
     .fbin 13 .mul .f64 8 12,
     .call (some 14) fid_earOrient2d #[6, 7, 2, 3, 0, 1],
     .fbin 15 .mul .f64 8 14] ++
    [.fbin 16 .gt .f64 11 9,
     .fbin 17 .gt .f64 13 9,
     .fbin 18 .gt .f64 15 9,
     .bin 19 .band (some IntTy.i32) 16 17,
     .bin 20 .band (some IntTy.i32) 19 18,
     .ret (some 20)] by simp [pointInTriFunc, Func.block]]
  · exact RunsCall.append_normal hfirst (by
      simpa [pointInTriPt] using hsecond)
  · rw [hmf, hmc]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Executable FlatC ring walk: `r = start` (reg 12), `prev` (reg 13),
`p2d` (reg 14), blocked accumulator (reg 16).  Block 0 stops when `r = prev`
(matching `while (r != prev)`); otherwise it tests the reflex bit at byte
`r>>3`/bit `r&7`, calls `pointInTriFunc` for reflex candidates, ORs the result
into the accumulator, and advances `r := nxt[r]`. -/
def blockedScanFunc : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  entry := 5
  blocks := #[
    ([.bin 23 .eq (some IntTy.u32) 12 13,
      .branch 23 4 1] : List Instr).toArray,
    ([.const 24 (.int IntTy.u32 3),
      .bin 25 .shr (some IntTy.u32) 12 24,
      .index 26 11 25 1,
      .load 26 (.int IntTy.u8) 26,
      .cast 26 IntTy.u32 26,
      .const 27 (.int IntTy.u32 7),
      .bin 28 .band (some IntTy.u32) 12 27,
      .bin 29 .shr (some IntTy.u32) 26 28,
      .const 30 (.int IntTy.u32 1),
      .bin 29 .band (some IntTy.u32) 29 30,
      .branch 29 2 3] : List Instr).toArray,
    ([.index 31 14 12 16,
      .mov 34 31,
      .load 31 (.f64) 31,
      .field 32 34 8,
      .load 32 (.f64) 32,
      .call (some 33) fid_pointInTri #[31, 32, 0, 1, 2, 3, 4, 5, 8, 9],
      .cast 33 IntTy.u32 33,
      .bin 16 .bor (some IntTy.u32) 16 33,
      .jump 3] : List Instr).toArray,
    ([.index 22 10 12 4,
      .load 22 (.int IntTy.u32) 22,
      .mov 12 22, .jump 0] : List Instr).toArray,
    ([.ret (some 16)] : List Instr).toArray,
    ([.const 16 (.int IntTy.u32 0), .jump 0] : List Instr).toArray
  ]

def blockedScanProg : Prog := pointInTriProg ++ #[blockedScanFunc]
def fid_blockedScan : Nat := pointInTriProg.size

theorem fid_blockedScan_correct :
    Prog.getFunc blockedScanProg fid_blockedScan = some blockedScanFunc := by
  simp [blockedScanProg, fid_blockedScan, Prog.getFunc]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Pure ring-scan model matching `blockedScanFunc`. -/
def nxtCell (N : Block) (no r : Nat) : Nat := decodeLE ((N.drop (no + r * 4)).take 4)

def reflexByte (R : Block) (ro r : Nat) : Nat := decodeLE ((R.drop (ro + (r >>> 3))).take 1)

def p2dPt (P : Block) (po i : Nat) : Nat × Nat :=
  (pf64d P po (i * 16), pf64d P po (i * 16 + 8))

def scanRing (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps : Nat) : Nat → Nat → Nat → Nat
  | 0, r, blocked => blocked
  | fuel + 1, r, blocked =>
      if r = 0 then blocked  -- unused sentinel; loop terminates via fuel
      else
        let nxt := nxtCell N no r
        let rb := if (reflexByte R ro r >>> (r &&& 7)) % 2 = 1 then
                    pointInTriPt (p2dPt P po r) pp pc pn wind eps else false
        scanRing N R P no ro po pp pc pn wind eps fuel nxt
          (if rb then Nat.lor blocked 1 else blocked)

theorem scanRing_zero (N R P no ro po pp pc pn wind eps r b) :
    scanRing N R P no ro po pp pc pn wind eps 0 r b = b := rfl

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem scanRing_01 (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps : Nat) (fuel r blocked : Nat)
    (hb : blocked = 0 ∨ blocked = 1) :
    scanRing N R P no ro po pp pc pn wind eps fuel r blocked = 0 ∨
    scanRing N R P no ro po pp pc pn wind eps fuel r blocked = 1 := by
  induction fuel generalizing r blocked with
  | zero => rw [scanRing.eq_1]; exact hb
  | succ f ih =>
      rw [scanRing.eq_2]
      by_cases hr : r = 0
      · simp [hr]; exact hb
      · by_cases hrb : (if (reflexByte R ro r >>> (r &&& 7)) % 2 = 1 then
            pointInTriPt (p2dPt P po r) pp pc pn wind eps else false) = true
        · simp [hr, hrb]; exact ih (nxtCell N no r) (Nat.lor blocked 1) (by
            rcases hb with rfl | rfl <;> simp)
        · simp [hr, hrb]; exact ih (nxtCell N no r) blocked hb

theorem scanRing_lor_one (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps : Nat) (fuel r blocked : Nat)
    (hr0 : r ≠ 0)
    (h : (reflexByte R ro r >>> (r &&& 7)) % 2 = 1)
    (hp : pointInTriPt (p2dPt P po r) pp pc pn wind eps = true) :
    scanRing N R P no ro po pp pc pn wind eps (fuel + 1) r blocked =
      scanRing N R P no ro po pp pc pn wind eps fuel (nxtCell N no r)
        (Nat.lor blocked 1) := by
  rw [scanRing.eq_2]
  simp [hr0, h, hp]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem scanRing_skip (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps : Nat) (fuel r blocked : Nat)
    (hr0 : r ≠ 0)
    (hp : pointInTriPt (p2dPt P po r) pp pc pn wind eps = false) :
    scanRing N R P no ro po pp pc pn wind eps (fuel + 1) r blocked =
      scanRing N R P no ro po pp pc pn wind eps fuel (nxtCell N no r) blocked := by
  rw [scanRing.eq_2]
  by_cases hb : (reflexByte R ro r >>> (r &&& 7)) % 2 = 1
  · simp [hr0, hb, hp]
  · simp [hr0, hb, hp]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Pure specification of `blockedScanFunc`: walk at most `fuel` ring steps from
`start`, accumulating `pointInTri` over reflex candidates. -/
def blockedScanSpec (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps start fuel : Nat) : Nat :=
  scanRing N R P no ro po pp pc pn wind eps fuel start 0

theorem blockedScanSpec_01 (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps start fuel : Nat) :
    blockedScanSpec N R P no ro po pp pc pn wind eps start fuel = 0 ∨
    blockedScanSpec N R P no ro po pp pc pn wind eps start fuel = 1 :=
  scanRing_01 N R P no ro po pp pc pn wind eps fuel start 0 (Or.inl rfl)

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_init (s : State) :
    ∃ s1, RunsCall blockedScanProg s (Func.block blockedScanFunc 5) (.jump 0) s1 ∧
      s1.locals 16 = some (.int IntTy.u32 0) := by
  let s1 := { s with locals := s.locals.upd 16 (.int IntTy.u32 0) }
  have hc : StepCall blockedScanProg s (.const 16 (.int IntTy.u32 0)) .normal s1 :=
    StepCall.lift StepF.const
  have hj : StepCall blockedScanProg s1 (.jump 0) (.jump 0) s1 :=
    StepCall.lift StepF.jump
  refine ⟨s1, ?_, ?_⟩
  · rw [show Func.block blockedScanFunc 5 = [.const 16 (.int IntTy.u32 0), .jump 0]
      by simp [blockedScanFunc, Func.block]]
    exact RunsCall.step hc (RunsCall.stop (rest := []) hj (by simp))
  · simp [s1, Locals.upd]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_exit (s : State) (b : Nat)
    (h16 : s.locals 16 = some (.int IntTy.u32 b)) :
    ∃ sF, RunsCall blockedScanProg s (Func.block blockedScanFunc 4)
      (.ret (some (.int IntTy.u32 b))) sF ∧
      sF.locals 16 = some (.int IntTy.u32 b) ∧ sF.mem = s.mem ∧ sF.ro = s.ro := by
  refine ⟨s, ?_, h16, rfl, rfl⟩
  rw [show Func.block blockedScanFunc 4 = [.ret (some 16)]
    by simp [blockedScanFunc, Func.block]]
  exact RunsCall.stop (rest := [])
    (StepCall.lift (StepF.retSome (p := blockedScanProg) (r := 16) (v := .int IntTy.u32 b) (s := s) h16))
    (by simp)

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_zero_step
    (s : State) (r prev : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (h13 : s.locals 13 = some (.int IntTy.u32 prev))
    (h : r = prev) :
    ∃ sF, RunsCall blockedScanProg s (Func.block blockedScanFunc 0) (.jump 4) sF ∧
      sF.locals 16 = s.locals 16 ∧ sF.mem = s.mem ∧ sF.ro = s.ro := by
  let a1 := { s with locals := s.locals.upd 23 (.int IntTy.i32 1) }
  have heq : StepCall blockedScanProg s (.bin 23 .eq (some IntTy.u32) 12 13) .normal a1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 r) (vb := .int IntTy.u32 prev)
      (v := .int IntTy.i32 1)
    · simpa [a1, Locals.upd] using h12
    · simpa [a1, Locals.upd] using h13
    · simp [Memory.evalBin, Memory.boolVal, IntTy.u32, h]
  have hbr : StepCall blockedScanProg a1 (.branch 23 4 1) (.jump 4) a1 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [a1, Locals.upd]
    · simp [Memory.truthy]
  refine ⟨a1, ?_, ?_, by simp [a1], by simp [a1]⟩
  · rw [show Func.block blockedScanFunc 0 =
      [.bin 23 .eq (some IntTy.u32) 12 13, .branch 23 4 1]
      by simp [blockedScanFunc, Func.block]]
    exact RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp))
  · simp [a1, Locals.upd]


theorem blockedScan_advance
    (s : State) (nb no r nxt : Nat) (N : Block)
    (h10 : s.locals 10 = some (.ptr nb no))
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (hN : s.mem nb = some N)
    (hcell : Cell N (no + r * 4) 4 nxt) :
    ∃ sF, RunsCall blockedScanProg s (Func.block blockedScanFunc 3) (.jump 0) sF ∧
      sF.locals 12 = some (.int IntTy.u32 nxt) ∧
      sF.locals 22 = some (.int IntTy.u32 nxt) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 12 → rr ≠ 22 → sF.locals rr = s.locals rr) := by
  let paddr := no + r * 4
  let a1 := { s with locals := s.locals.upd 22 (.ptr nb paddr) }
  have hidx : StepCall blockedScanProg s (.index 22 10 12 4) .normal a1 := by
    apply StepCall.lift
    apply StepF.index (t := IntTy.u32) (n := r) (pb := .ptr nb no) (p' := .ptr nb paddr)
    · exact h10
    · exact h12
    · obtain ⟨hc1, _, _⟩ := hcell
      simp only [Memory.ptrAddN, hN]
      simp [paddr]
      omega
  let a2 := { a1 with locals := a1.locals.upd 22 (.int IntTy.u32 nxt) }
  have hload : StepCall blockedScanProg a1 (.load 22 (.int IntTy.u32) 22) .normal a2 := by
    apply StepCall.lift
    apply StepF.load (ty := .int IntTy.u32) (pv := .ptr nb paddr) (v := .int IntTy.u32 nxt)
    · simp [a1, a2, Locals.upd, paddr]
    · unfold Memory.load
      simp only [paddr]
      rw [show IntTy.u32.bytes = 4 by decide]
      rw [readBytes_cell a1.mem nb (no + r * 4) 4 nxt N (by simpa [a1] using hN) hcell]
      obtain ⟨_, _, hc3⟩ := hcell
      simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hc3]
  let a3 := { a2 with locals := a2.locals.upd 12 (.int IntTy.u32 nxt) }
  have hmov : StepCall blockedScanProg a2 (.mov 12 22) .normal a3 := by
    apply StepCall.lift
    apply StepF.mov
    simp [a2, a3, a1, Locals.upd]
  have hj : StepCall blockedScanProg a3 (.jump 0) (.jump 0) a3 :=
    StepCall.lift (StepF.jump (target := 0))
  refine ⟨a3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Func.block blockedScanFunc 3 =
      [.index 22 10 12 4, .load 22 (.int IntTy.u32) 22, .mov 12 22, .jump 0]
      by simp [blockedScanFunc, Func.block]]
    exact RunsCall.step hidx (RunsCall.step hload
      (RunsCall.step hmov (RunsCall.stop (rest := []) hj (by simp))))
  · simp [a3, a2, a1, Locals.upd]
  · simp [a3, a2, a1, Locals.upd]
  · simp [a3, a2, a1]
  · simp [a3, a2, a1]
  · intro rr h12' h22'
    simp [a3, a2, a1, Locals.upd, h12', h22']


theorem blockedScan_nonzero_step
    (s : State) (r prev : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (h13 : s.locals 13 = some (.int IntTy.u32 prev))
    (hne : r ≠ prev) :
    ∃ sF, RunsCall blockedScanProg s (Func.block blockedScanFunc 0) (.jump 1) sF ∧
      sF.locals 23 = some (.int IntTy.i32 0) ∧ sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 23 → sF.locals rr = s.locals rr) := by
  let a1 := { s with locals := s.locals.upd 23 (.int IntTy.i32 0) }
  have heq : StepCall blockedScanProg s (.bin 23 .eq (some IntTy.u32) 12 13) .normal a1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 r) (vb := .int IntTy.u32 prev)
      (v := .int IntTy.i32 0)
    · simpa [a1, Locals.upd] using h12
    · simpa [a1, Locals.upd] using h13
    · by_cases h : r = prev
      · contradiction
      · simp [Memory.evalBin, Memory.boolVal, IntTy.u32, h]
  have hbr : StepCall blockedScanProg a1 (.branch 23 4 1) (.jump 1) a1 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [a1, Locals.upd]
    · simp [Memory.truthy]
  refine ⟨a1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Func.block blockedScanFunc 0 =
      [.bin 23 .eq (some IntTy.u32) 12 13, .branch 23 4 1]
      by simp [blockedScanFunc, Func.block]]
    exact RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp))
  · simp [a1, Locals.upd]
  · simp [a1]
  · simp [a1]
  · intro rr hr
    simp [a1, Locals.upd, hr]


theorem reflex_bit_value (byte r : Nat) :
    ((byte >>> (r &&& 7)) &&& 1) =
      if (byte >>> (r &&& 7)) % 2 = 1 then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  split <;> omega

theorem reflex_bit_zero (byte r : Nat)
    (h : (byte >>> (r &&& 7)) % 2 = 0) :
    ((byte >>> (r &&& 7)) &&& 1) = 0 := by
  rw [Nat.and_one_is_mod, h]

theorem reflex_bit_one (byte r : Nat)
    (h : (byte >>> (r &&& 7)) % 2 = 1) :
    ((byte >>> (r &&& 7)) &&& 1) = 1 := by
  rw [Nat.and_one_is_mod, h]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem nxtCell_eq_of_cell (N : Block) (no r v : Nat)
    (h : Cell N (no + r * 4) 4 v) : nxtCell N no r = v := by
  unfold nxtCell
  obtain ⟨_, htake, hlt⟩ := h
  rw [htake]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hlt]

theorem reflexByte_eq_of_cell (R : Block) (ro r v : Nat)
    (h : Cell R (ro + (r >>> 3)) 1 v) : reflexByte R ro r = v := by
  unfold reflexByte
  obtain ⟨_, htake, hlt⟩ := h
  rw [htake]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hlt]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_reflex_load
    (s : State) (rb ro r byte : Nat) (R : Block)
    (h11 : s.locals 11 = some (.ptr rb ro))
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (hR : s.mem rb = some R)
    (hcell : Cell R (ro + (r >>> 3)) 1 byte) :
    ∃ sF, RunsCall blockedScanProg s
      [.const 24 (.int IntTy.u32 3),
       .bin 25 .shr (some IntTy.u32) 12 24,
       .index 26 11 25 1,
       .load 26 (.int IntTy.u8) 26,
       .cast 26 IntTy.u32 26] .normal sF ∧
      sF.locals 26 = some (.int IntTy.u32 byte) ∧ sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 24 → rr ≠ 25 → rr ≠ 26 → sF.locals rr = s.locals rr) := by
  let a1 := { s with locals := s.locals.upd 24 (.int IntTy.u32 3) }
  have hc : StepCall blockedScanProg s (.const 24 (.int IntTy.u32 3)) .normal a1 :=
    StepCall.lift StepF.const
  let a2 := { a1 with locals := a1.locals.upd 25 (.int IntTy.u32 (r >>> 3)) }
  have hshr : StepCall blockedScanProg a1 (.bin 25 .shr (some IntTy.u32) 12 24) .normal a2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 r) (vb := .int IntTy.u32 3) (v := .int IntTy.u32 (r >>> 3))
    · simpa [a1, a2, Locals.upd] using h12
    · simp [a1, a2, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  let a3 := { a2 with locals := a2.locals.upd 26 (.ptr rb (ro + (r >>> 3))) }
  have hidx : StepCall blockedScanProg a2 (.index 26 11 25 1) .normal a3 := by
    apply StepCall.lift
    apply StepF.index (t := IntTy.u32) (n := r >>> 3) (pb := .ptr rb ro) (p' := .ptr rb (ro + (r >>> 3)))
    · simp [a2, a3, a1, Locals.upd, h11]
    · simp [a2, a3, a1, Locals.upd]
    · obtain ⟨hc1, _, _⟩ := hcell
      have hm2 : a2.mem rb = some R := by simp [a2, a1, hR]
      simp [Memory.ptrAddN, hm2, Nat.mul_one]
      omega
  let a4 := { a3 with locals := a3.locals.upd 26 (.int IntTy.u8 byte) }
  have hload : StepCall blockedScanProg a3 (.load 26 (.int IntTy.u8) 26) .normal a4 := by
    apply StepCall.lift
    apply StepF.load (ty := .int IntTy.u8) (pv := .ptr rb (ro + (r >>> 3))) (v := .int IntTy.u8 byte)
    · simp [a3, a4, a2, a1, Locals.upd]
    · rw [load_u8_cell a3.mem rb rb (ro + (r >>> 3)) byte R
        (by simpa [a3, a2, a1] using hR) hcell]
  let a5 := { a4 with locals := a4.locals.upd 26 (.int IntTy.u32 byte) }
  have hcast : StepCall blockedScanProg a4 (.cast 26 IntTy.u32 26) .normal a5 := by
    apply StepCall.lift
    apply StepF.cast (t := IntTy.u32) (va := .int IntTy.u8 byte) (v := .int IntTy.u32 byte)
    · simp [a4, a5, a3, a2, a1, Locals.upd]
    · obtain ⟨_, _, hbyte⟩ := hcell
      simp [Memory.evalCast, IntTy.u32, IntTy.u8, IntTy.wrap, IntTy.modulus]
      omega
  refine ⟨a5, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hc (RunsCall.step hshr (RunsCall.step hidx (RunsCall.step hload (RunsCall.step hcast RunsCall.nil))))
  · simp [a5, a4, a3, a2, a1, Locals.upd]
  · simp [a5, a4, a3, a2, a1]
  · simp [a5, a4, a3, a2, a1]
  · intro rr h24 h25 h26
    simp [a5, a4, a3, a2, a1, Locals.upd, h24, h25, h26]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_reflex_false
    (s : State) (r byte : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (h26 : s.locals 26 = some (.int IntTy.u32 byte))
    (hbit : (byte >>> (r &&& 7)) % 2 = 0) :
    ∃ sF, RunsCall blockedScanProg s
      [.const 27 (.int IntTy.u32 7),
       .bin 28 .band (some IntTy.u32) 12 27,
       .bin 29 .shr (some IntTy.u32) 26 28,
       .const 30 (.int IntTy.u32 1),
       .bin 29 .band (some IntTy.u32) 29 30,
       .branch 29 2 3] (.jump 3) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 27 → rr ≠ 28 → rr ≠ 29 → rr ≠ 30 → sF.locals rr = s.locals rr) := by
  let a1 := { s with locals := s.locals.upd 27 (.int IntTy.u32 7) }
  have hc : StepCall blockedScanProg s (.const 27 (.int IntTy.u32 7)) .normal a1 :=
    StepCall.lift StepF.const
  let a2 := { a1 with locals := a1.locals.upd 28 (.int IntTy.u32 (r &&& 7)) }
  have hb1 : StepCall blockedScanProg a1 (.bin 28 .band (some IntTy.u32) 12 27) .normal a2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 r) (vb := .int IntTy.u32 7) (v := .int IntTy.u32 (r &&& 7))
    · simpa [a1, a2, Locals.upd] using h12
    · simp [a1, a2, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  let a3 := { a2 with locals := a2.locals.upd 29 (.int IntTy.u32 (byte >>> (r &&& 7))) }
  have hs : StepCall blockedScanProg a2 (.bin 29 .shr (some IntTy.u32) 26 28) .normal a3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 byte) (vb := .int IntTy.u32 (r &&& 7))
      (v := .int IntTy.u32 (byte >>> (r &&& 7)))
    · simpa [a2, a3, a1, Locals.upd] using h26
    · simp [a2, a3, a1, Locals.upd]
    · have hlt : (r &&& 7) < 32 := by
        have := Nat.and_le_right (n := r) (m := 7); omega
      simp [Memory.evalBin, IntTy.u32, hlt]
  let a4 := { a3 with locals := a3.locals.upd 30 (.int IntTy.u32 1) }
  have hc30 : StepCall blockedScanProg a3 (.const 30 (.int IntTy.u32 1)) .normal a4 :=
    StepCall.lift StepF.const
  let a5 := { a4 with locals := a4.locals.upd 29 (.int IntTy.u32 ((byte >>> (r &&& 7)) &&& 1)) }
  have hb2 : StepCall blockedScanProg a4 (.bin 29 .band (some IntTy.u32) 29 30) .normal a5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (byte >>> (r &&& 7))) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 ((byte >>> (r &&& 7)) &&& 1))
    · simp [a4, a5, a3, a2, a1, Locals.upd]
    · simp [a4, a5, a3, a2, a1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  have hbr : StepCall blockedScanProg a5 (.branch 29 2 3) (.jump 3) a5 := by
    have h0 : ((byte >>> (r &&& 7)) &&& 1) = 0 := reflex_bit_zero byte r hbit
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.u32 (((byte >>> (r &&& 7)) &&& 1))) (b := false)
    · simp [a5, a4, a3, a2, a1, Locals.upd, h0]
    · simp [Memory.truthy, h0]
  refine ⟨a5, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hc (RunsCall.step hb1 (RunsCall.step hs (RunsCall.step hc30
      (RunsCall.step hb2 (RunsCall.stop (rest := []) hbr (by simp))))))
  · simp [a5, a4, a3, a2, a1]
  · simp [a5, a4, a3, a2, a1]
  · intro rr h27 h28 h29 h30
    simp [a5, a4, a3, a2, a1, Locals.upd, h27, h28, h29, h30]

theorem blockedScan_reflex_true
    (s : State) (r byte : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (h26 : s.locals 26 = some (.int IntTy.u32 byte))
    (hbit : (byte >>> (r &&& 7)) % 2 = 1) :
    ∃ sF, RunsCall blockedScanProg s
      [.const 27 (.int IntTy.u32 7),
       .bin 28 .band (some IntTy.u32) 12 27,
       .bin 29 .shr (some IntTy.u32) 26 28,
       .const 30 (.int IntTy.u32 1),
       .bin 29 .band (some IntTy.u32) 29 30,
       .branch 29 2 3] (.jump 2) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 27 → rr ≠ 28 → rr ≠ 29 → rr ≠ 30 → sF.locals rr = s.locals rr) := by
  let a1 := { s with locals := s.locals.upd 27 (.int IntTy.u32 7) }
  have hc : StepCall blockedScanProg s (.const 27 (.int IntTy.u32 7)) .normal a1 :=
    StepCall.lift StepF.const
  let a2 := { a1 with locals := a1.locals.upd 28 (.int IntTy.u32 (r &&& 7)) }
  have hb1 : StepCall blockedScanProg a1 (.bin 28 .band (some IntTy.u32) 12 27) .normal a2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 r) (vb := .int IntTy.u32 7) (v := .int IntTy.u32 (r &&& 7))
    · simpa [a1, a2, Locals.upd] using h12
    · simp [a1, a2, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  let a3 := { a2 with locals := a2.locals.upd 29 (.int IntTy.u32 (byte >>> (r &&& 7))) }
  have hs : StepCall blockedScanProg a2 (.bin 29 .shr (some IntTy.u32) 26 28) .normal a3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 byte) (vb := .int IntTy.u32 (r &&& 7))
      (v := .int IntTy.u32 (byte >>> (r &&& 7)))
    · simpa [a2, a3, a1, Locals.upd] using h26
    · simp [a2, a3, a1, Locals.upd]
    · have hlt : (r &&& 7) < 32 := by
        have := Nat.and_le_right (n := r) (m := 7); omega
      simp [Memory.evalBin, IntTy.u32, hlt]
  let a4 := { a3 with locals := a3.locals.upd 30 (.int IntTy.u32 1) }
  have hc30 : StepCall blockedScanProg a3 (.const 30 (.int IntTy.u32 1)) .normal a4 :=
    StepCall.lift StepF.const
  let a5 := { a4 with locals := a4.locals.upd 29 (.int IntTy.u32 ((byte >>> (r &&& 7)) &&& 1)) }
  have hb2 : StepCall blockedScanProg a4 (.bin 29 .band (some IntTy.u32) 29 30) .normal a5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (byte >>> (r &&& 7))) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 ((byte >>> (r &&& 7)) &&& 1))
    · simp [a4, a5, a3, a2, a1, Locals.upd]
    · simp [a4, a5, a3, a2, a1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  have hbr : StepCall blockedScanProg a5 (.branch 29 2 3) (.jump 2) a5 := by
    have h1 : ((byte >>> (r &&& 7)) &&& 1) = 1 := reflex_bit_one byte r hbit
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.u32 (((byte >>> (r &&& 7)) &&& 1))) (b := true)
    · simp [a5, a4, a3, a2, a1, Locals.upd, h1]
    · simp [Memory.truthy, h1]
  refine ⟨a5, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hc (RunsCall.step hb1 (RunsCall.step hs (RunsCall.step hc30
      (RunsCall.step hb2 (RunsCall.stop (rest := []) hbr (by simp))))))
  · simp [a5, a4, a3, a2, a1]
  · simp [a5, a4, a3, a2, a1]
  · intro rr h27 h28 h29 h30
    simp [a5, a4, a3, a2, a1, Locals.upd, h27, h28, h29, h30]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem load_f64_cell (m : Mem) (b blk : Nat) (o v : Nat) (R : Block)
    (hm : m blk = some R) (hc : Cell R o 8 v) :
    Memory.load m (.f64) (.ptr blk o) = .ok (.f64 v) := by
  simp [Memory.load, readBytes_cell m blk o 8 v R hm hc,
    decodeLE_encodeLE, Nat.mod_eq_of_lt hc.2.2]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_point_load
    (s : State) (p2b p2o r x y : Nat) (P2 : Block)
    (h14 : s.locals 14 = some (.ptr p2b p2o))
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (hP2 : s.mem p2b = some P2)
    (hx : Cell P2 (p2o + r * 16) 8 x)
    (hy : Cell P2 (p2o + r * 16 + 8) 8 y) :
    ∃ sF, RunsCall blockedScanProg s
      [.index 31 14 12 16,
       .mov 34 31,
       .load 31 (.f64) 31,
       .field 32 34 8,
       .load 32 (.f64) 32] .normal sF ∧
      sF.locals 31 = some (.f64 x) ∧ sF.locals 32 = some (.f64 y) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 31 → rr ≠ 32 → rr ≠ 34 → sF.locals rr = s.locals rr) := by
  let a1 := { s with locals := s.locals.upd 31 (.ptr p2b (p2o + r * 16)) }
  have hidx : StepCall blockedScanProg s (.index 31 14 12 16) .normal a1 := by
    apply StepCall.lift
    apply StepF.index (t := IntTy.u32) (n := r) (pb := .ptr p2b p2o) (p' := .ptr p2b (p2o + r * 16))
    · exact h14
    · exact h12
    · obtain ⟨hx1, _, _⟩ := hx
      simp [Memory.ptrAddN, hP2]
      omega
  let a2 := { a1 with locals := a1.locals.upd 34 (.ptr p2b (p2o + r * 16)) }
  have hmv : StepCall blockedScanProg a1 (.mov 34 31) .normal a2 := by
    apply StepCall.lift
    apply StepF.mov (v := .ptr p2b (p2o + r * 16))
    simp [a1, a2, Locals.upd]
  let a3 := { a2 with locals := a2.locals.upd 31 (.f64 x) }
  have hl1 : StepCall blockedScanProg a2 (.load 31 (.f64) 31) .normal a3 := by
    apply StepCall.lift
    apply StepF.load (ty := .f64) (pv := .ptr p2b (p2o + r * 16)) (v := .f64 x)
    · simp [a2, a3, a1, Locals.upd]
    · rw [load_f64_cell a2.mem p2b p2b (p2o + r * 16) x P2 (by simpa [a2, a1] using hP2) hx]
  let a4 := { a3 with locals := a3.locals.upd 32 (.ptr p2b (p2o + r * 16 + 8)) }
  have hf : StepCall blockedScanProg a3 (.field 32 34 8) .normal a4 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr p2b (p2o + r * 16)) (p' := .ptr p2b (p2o + r * 16 + 8))
    · simp [a3, a4, a2, a1, Locals.upd]
    · have hm : a3.mem p2b = some P2 := by simp [a3, a2, a1, hP2]
      obtain ⟨hy1, _, _⟩ := hy
      simp [Memory.ptrAddN, hm]
      omega
  let a5 := { a4 with locals := a4.locals.upd 32 (.f64 y) }
  have hl2 : StepCall blockedScanProg a4 (.load 32 (.f64) 32) .normal a5 := by
    apply StepCall.lift
    apply StepF.load (ty := .f64) (pv := .ptr p2b (p2o + r * 16 + 8)) (v := .f64 y)
    · simp [a4, a5, a3, a2, a1, Locals.upd]
    · rw [load_f64_cell a4.mem p2b p2b (p2o + r * 16 + 8) y P2
        (by simpa [a4, a3, a2, a1] using hP2) hy]
  refine ⟨a5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hidx (RunsCall.step hmv (RunsCall.step hl1
      (RunsCall.step hf (RunsCall.step hl2 RunsCall.nil))))
  · simp [a5, a4, a3, a2, a1, Locals.upd]
  · simp [a5, a4, a3, a2, a1, Locals.upd]
  · simp [a5, a4, a3, a2, a1]
  · simp [a5, a4, a3, a2, a1]
  · intro rr h31 h32 h34
    simp [a5, a4, a3, a2, a1, Locals.upd, h31, h32, h34]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_point_call
    (s : State) (x y a0 a1 b0 b1 c0 c1 wind eps blocked : Nat)
    (h31 : s.locals 31 = some (.f64 x)) (h32 : s.locals 32 = some (.f64 y))
    (h0 : s.locals 0 = some (.f64 a0)) (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0)) (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0)) (h5 : s.locals 5 = some (.f64 c1))
    (h8 : s.locals 8 = some (.f64 wind)) (h9 : s.locals 9 = some (.f64 eps))
    (h16 : s.locals 16 = some (.int IntTy.u32 blocked))
    (hro : s.ro = false) :
    ∃ sF, RunsCall blockedScanProg s
      [.call (some 33) fid_pointInTri #[31, 32, 0, 1, 2, 3, 4, 5, 8, 9],
       .cast 33 IntTy.u32 33,
       .bin 16 .bor (some IntTy.u32) 16 33,
       .jump 3] (.jump 3) sF ∧
      sF.locals 16 = some (.int IntTy.u32
        (Nat.lor blocked (if pointInTriPt (x,y) (a0,a1) (b0,b1) (c0,c1) wind eps then 1 else 0))) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 16 → rr ≠ 33 → sF.locals rr = s.locals rr) := by
  let bit := if pointInTriPt (x,y) (a0,a1) (b0,b1) (c0,c1) wind eps then 1 else 0
  let vs : Array Val := #[.f64 x, .f64 y, .f64 a0, .f64 a1, .f64 b0, .f64 b1,
    .f64 c0, .f64 c1, .f64 wind, .f64 eps]
  have hargs : readArgs s.locals #[31, 32, 0, 1, 2, 3, 4, 5, 8, 9] = some vs := by
    simp [vs, readArgs, h31, h32, h0, h1, h2, h3, h4, h5, h8, h9]
  have hfpre : pointInTriProg.getFunc fid_pointInTri = some pointInTriFunc := fid_pointInTri_correct
  have hf : blockedScanProg.getFunc fid_pointInTri = some pointInTriFunc :=
    getFunc_weaken_append (p := pointInTriProg) (q := #[blockedScanFunc]) hfpre
  let frame : State := ⟨frameLocals pointInTriFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 x) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 y) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 a0) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 a1) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 b0) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 b1) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf6 : frame.locals 6 = some (.f64 c0) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf7 : frame.locals 7 = some (.f64 c1) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf8 : frame.locals 8 = some (.f64 wind) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf9 : frame.locals 9 = some (.f64 eps) := by simp [frame, vs, pointInTriFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hmemB⟩ := pointInTri_block frame x y a0 a1 b0 b1 c0 c1 wind eps
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 (by simpa [frame] using hro)
  have hBodyW : RunsCall blockedScanProg frame (Func.block pointInTriFunc 0)
      (.ret (some (.int IntTy.i32 bit))) sB := by
    simpa [blockedScanProg, bit, pointInTriFunc, Func.block] using
      runsCall_weaken_append (p := pointInTriProg) (q := #[blockedScanFunc]) hBody
  have hstep : StepCall blockedScanProg s
      (.call (some 33) fid_pointInTri #[31, 32, 0, 1, 2, 3, 4, 5, 8, 9]) .normal
      { s with locals := s.locals.upd 33 (.int IntTy.i32 bit), mem := sB.mem } := by
    exact StepCall.callSome (p := blockedScanProg) (dst := 33) (f := fid_pointInTri)
      (args := #[31, 32, 0, 1, 2, 3, 4, 5, 8, 9]) (vs := vs) (fn := pointInTriFunc)
      (v := .int IntTy.i32 bit) (s' := sB) hargs hf rfl (BlockRunsCall.ret hBodyW)
  let a1 := { s with locals := s.locals.upd 33 (.int IntTy.i32 bit), mem := sB.mem }
  let a2 := { a1 with locals := a1.locals.upd 33 (.int IntTy.u32 bit) }
  have hcast : StepCall blockedScanProg a1 (.cast 33 IntTy.u32 33) .normal a2 := by
    apply StepCall.lift
    apply StepF.cast (t := IntTy.u32) (va := .int IntTy.i32 bit) (v := .int IntTy.u32 bit)
    · simp [a1, a2, Locals.upd]
    · have hbitlt : bit < 2 ^ 32 := by unfold bit; split <;> omega
      simp [Memory.evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.modulus]
      omega
  let a3 := { a2 with locals := a2.locals.upd 16 (.int IntTy.u32 (Nat.lor blocked bit)) }
  have hbor : StepCall blockedScanProg a2 (.bin 16 .bor (some IntTy.u32) 16 33) .normal a3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 blocked) (vb := .int IntTy.u32 bit)
      (v := .int IntTy.u32 (Nat.lor blocked bit))
    · simpa [a2, a3, a1, Locals.upd] using h16
    · simp [a2, a3, a1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  have hj : StepCall blockedScanProg a3 (.jump 3) (.jump 3) a3 :=
    StepCall.lift StepF.jump
  refine ⟨a3, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hstep (RunsCall.step hcast (RunsCall.step hbor
      (RunsCall.stop (rest := []) hj (by simp))))
  · simp [a3, a2, a1, Locals.upd, bit]
  · have hm : a1.mem = s.mem := by simp [a1, hmemB, frame]
    simp [a3, a2, hm]
  · simp [a3, a2, a1]
  · intro rr h16 h33
    simp [a3, a2, a1, Locals.upd, h16, h33]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_label2
    (s : State) (p2b p2o r x y a0 a1 b0 b1 c0 c1 wind eps blocked : Nat) (P2 : Block)
    (h14 : s.locals 14 = some (.ptr p2b p2o))
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (hP2 : s.mem p2b = some P2)
    (hx : Cell P2 (p2o + r * 16) 8 x)
    (hy : Cell P2 (p2o + r * 16 + 8) 8 y)
    (h0 : s.locals 0 = some (.f64 a0)) (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0)) (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0)) (h5 : s.locals 5 = some (.f64 c1))
    (h8 : s.locals 8 = some (.f64 wind)) (h9 : s.locals 9 = some (.f64 eps))
    (h16 : s.locals 16 = some (.int IntTy.u32 blocked))
    (hro : s.ro = false) :
    ∃ sF, RunsCall blockedScanProg s
      ([.index 31 14 12 16,
       .mov 34 31,
       .load 31 (.f64) 31,
       .field 32 34 8,
       .load 32 (.f64) 32] ++
       [.call (some 33) fid_pointInTri #[31, 32, 0, 1, 2, 3, 4, 5, 8, 9],
        .cast 33 IntTy.u32 33,
        .bin 16 .bor (some IntTy.u32) 16 33,
        .jump 3]) (.jump 3) sF ∧
      sF.locals 16 = some (.int IntTy.u32
        (Nat.lor blocked (if pointInTriPt (x,y) (a0,a1) (b0,b1) (c0,c1) wind eps then 1 else 0))) ∧
      (∀ rr, rr ≠ 16 → rr ≠ 31 → rr ≠ 32 → rr ≠ 33 → rr ≠ 34 →
        sF.locals rr = s.locals rr) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨s1, hl, h31, h32, hm1p, hro1, hp1⟩ :=
    blockedScan_point_load s p2b p2o r x y P2 h14 h12 hP2 hx hy
  obtain ⟨s2, hc, h16', hm2, hr2, hp2⟩ :=
    blockedScan_point_call s1 x y a0 a1 b0 b1 c0 c1 wind eps blocked
      h31 h32
      (by simpa [hp1 0 (by decide) (by decide) (by decide)] using h0)
      (by simpa [hp1 1 (by decide) (by decide) (by decide)] using h1)
      (by simpa [hp1 2 (by decide) (by decide) (by decide)] using h2)
      (by simpa [hp1 3 (by decide) (by decide) (by decide)] using h3)
      (by simpa [hp1 4 (by decide) (by decide) (by decide)] using h4)
      (by simpa [hp1 5 (by decide) (by decide) (by decide)] using h5)
      (by simpa [hp1 8 (by decide) (by decide) (by decide)] using h8)
      (by simpa [hp1 9 (by decide) (by decide) (by decide)] using h9)
      (by simpa [hp1 16 (by decide) (by decide) (by decide)] using h16)
      (by rw [hro1]; exact hro)
  refine ⟨s2, ?_, h16', ?_, ?_, ?_⟩
  · exact RunsCall.append_normal hl hc
  · intro rr h16r h31r h32r h33r h34r
    rw [hp2 rr h16r h33r, hp1 rr h31r h32r h34r]
  · rw [hm2, hm1p]
  · rw [hr2, hro1]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Fuel-indexed control-flow loop over basic blocks of `fn`: run the current
block, follow an explicit jump (or fall through on `.normal`), and stop at
`ret`/`brk`/`cont` or when fuel is exhausted. -/
inductive LoopRuns (p : Prog) (fn : Func) : Nat → State → Label → Outcome → State → Prop where
  | zero (s : State) (l : Label) : LoopRuns p fn 0 s l .normal s
  | ret {fuel s l v s1} :
      RunsCall p s (fn.block l) (.ret v) s1 →
      LoopRuns p fn (fuel + 1) s l (.ret v) s1
  | brk {fuel s l s1} :
      RunsCall p s (fn.block l) .brk s1 →
      LoopRuns p fn (fuel + 1) s l .brk s1
  | cont {fuel s l s1} :
      RunsCall p s (fn.block l) .cont s1 →
      LoopRuns p fn (fuel + 1) s l .cont s1
  | normal {fuel s l s1 o s2} :
      RunsCall p s (fn.block l) .normal s1 →
      LoopRuns p fn fuel s1 (l + 1) o s2 →
      LoopRuns p fn (fuel + 1) s l o s2
  | jump {fuel s l l' s1 o s2} :
      RunsCall p s (fn.block l) (.jump l') s1 →
      LoopRuns p fn fuel s1 l' o s2 →
      LoopRuns p fn (fuel + 1) s l o s2

theorem LoopRuns.zero_eq (p fn s l) : LoopRuns p fn 0 s l .normal s := LoopRuns.zero s l

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

inductive LoopAt (p : Prog) (fn : Func) : Nat → State → Label → Label → Outcome → State → Prop where
  | zero (s : State) (l : Label) : LoopAt p fn 0 s l l .normal s
  | ret {fuel s l l' v s1} :
      RunsCall p s (fn.block l) (.ret v) s1 →
      LoopAt p fn (fuel + 1) s l l' (.ret v) s1
  | brk {fuel s l l' s1} :
      RunsCall p s (fn.block l) .brk s1 →
      LoopAt p fn (fuel + 1) s l l' .brk s1
  | cont {fuel s l l' s1} :
      RunsCall p s (fn.block l) .cont s1 →
      LoopAt p fn (fuel + 1) s l l' .cont s1
  | normal {fuel s l l' s1 o s2} :
      RunsCall p s (fn.block l) .normal s1 →
      LoopAt p fn fuel s1 (l + 1) l' o s2 →
      LoopAt p fn (fuel + 1) s l l' o s2
  | jump {fuel s l l1 l' s1 o s2} :
      RunsCall p s (fn.block l) (.jump l1) s1 →
      LoopAt p fn fuel s1 l1 l' o s2 →
      LoopAt p fn (fuel + 1) s l l' o s2

theorem LoopAt.trans {p : Prog} {fn : Func} {fuel1 fuel2 : Nat}
    {s s' s'' : State} {l l1 l2 : Label} {o : Outcome}
    (h : LoopAt p fn fuel1 s l l1 .normal s')
    (t : LoopAt p fn fuel2 s' l1 l2 o s'') :
    LoopAt p fn (fuel1 + fuel2) s l l2 o s'' := by
  induction fuel1 generalizing s l with
  | zero =>
      cases h with
      | zero => simpa using t
  | succ f ih =>
      cases h with
      | normal hrun rest =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            LoopAt.normal hrun (ih rest)
      | jump hrun rest =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            LoopAt.jump hrun (ih rest)

end Obj.C0


namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_iter_true
    (s : State) (nb no r prev nxt rb ro byte p2b p2o x y a0 a1 b0 b1 c0 c1 wind eps blocked : Nat)
    (N R P2 : Block)
    (h10 : s.locals 10 = some (.ptr nb no))
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (h13 : s.locals 13 = some (.int IntTy.u32 prev))
    (hN : s.mem nb = some N)
    (hcellN : Cell N (no + r * 4) 4 nxt)
    (hne : r ≠ prev)
    (h11 : s.locals 11 = some (.ptr rb ro))
    (hR : s.mem rb = some R)
    (hcellR : Cell R (ro + (r >>> 3)) 1 byte)
    (h14 : s.locals 14 = some (.ptr p2b p2o))
    (hP2 : s.mem p2b = some P2)
    (hx : Cell P2 (p2o + r * 16) 8 x)
    (hy : Cell P2 (p2o + r * 16 + 8) 8 y)
    (h0 : s.locals 0 = some (.f64 a0)) (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0)) (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0)) (h5 : s.locals 5 = some (.f64 c1))
    (h8 : s.locals 8 = some (.f64 wind)) (h9 : s.locals 9 = some (.f64 eps))
    (h16 : s.locals 16 = some (.int IntTy.u32 blocked))
    (hbit : (byte >>> (r &&& 7)) % 2 = 1)
    (hro : s.ro = false) :
    ∃ s5, LoopAt blockedScanProg blockedScanFunc 4 s 0 0 .normal s5 ∧
      s5.locals 12 = some (.int IntTy.u32 nxt) ∧
      s5.locals 16 = some (.int IntTy.u32
        (Nat.lor blocked (if pointInTriPt (x,y) (a0,a1) (b0,b1) (c0,c1) wind eps then 1 else 0))) ∧
      s5.mem = s.mem ∧ s5.ro = s.ro ∧
      (∀ rr, rr ≠ 12 → rr ≠ 16 → rr ≠ 22 → rr ≠ 23 → rr ≠ 24 → rr ≠ 25 →
        rr ≠ 26 → rr ≠ 27 → rr ≠ 28 → rr ≠ 29 → rr ≠ 30 → rr ≠ 31 →
        rr ≠ 32 → rr ≠ 33 → rr ≠ 34 → s5.locals rr = s.locals rr) := by
  obtain ⟨s1, h0run, _h23s1, hm0, hr0, hp0⟩ :=
    blockedScan_nonzero_step s r prev h12 h13 hne
  obtain ⟨s2, hload, h26s2, hmL, hrL, hpL⟩ := blockedScan_reflex_load s1 rb ro r byte R
    (by simpa [hp0 11 (by decide)] using h11)
    (by simpa [hp0 12 (by decide)] using h12)
    (by rw [hm0]; exact hR) hcellR
  obtain ⟨s3, htrue, hm3, hr3, hpt⟩ := blockedScan_reflex_true s2 r byte
    (by rw [hpL 12 (by decide) (by decide) (by decide), hp0 12 (by decide)]; exact h12) h26s2 hbit
  have hsloc : ∀ rr, rr ≠ 22 → rr ≠ 23 → rr ≠ 24 → rr ≠ 25 → rr ≠ 26 →
      rr ≠ 27 → rr ≠ 28 → rr ≠ 29 → rr ≠ 30 → s3.locals rr = s.locals rr := by
    intro rr h22 h23 h24 h25 h26 h27 h28 h29 h30
    rw [hpt rr h27 h28 h29 h30, hpL rr h24 h25 h26, hp0 rr h23]
  have hb1 : RunsCall blockedScanProg s1 (Func.block blockedScanFunc 1) (.jump 2) s3 := by
    have hload' : RunsCall blockedScanProg s1 [.const 24 (.int IntTy.u32 3),
      .bin 25 .shr (some IntTy.u32) 12 24, .index 26 11 25 1,
      .load 26 (.int IntTy.u8) 26, .cast 26 IntTy.u32 26] .normal s2 := hload
    have htrue' : RunsCall blockedScanProg s2 [.const 27 (.int IntTy.u32 7),
      .bin 28 .band (some IntTy.u32) 12 27, .bin 29 .shr (some IntTy.u32) 26 28,
      .const 30 (.int IntTy.u32 1), .bin 29 .band (some IntTy.u32) 29 30,
      .branch 29 2 3] (.jump 2) s3 := htrue
    rw [show Func.block blockedScanFunc 1 =
      ([.const 24 (.int IntTy.u32 3), .bin 25 .shr (some IntTy.u32) 12 24,
        .index 26 11 25 1, .load 26 (.int IntTy.u8) 26, .cast 26 IntTy.u32 26] ++
       [.const 27 (.int IntTy.u32 7), .bin 28 .band (some IntTy.u32) 12 27,
        .bin 29 .shr (some IntTy.u32) 26 28, .const 30 (.int IntTy.u32 1),
        .bin 29 .band (some IntTy.u32) 29 30, .branch 29 2 3]) by
        simp [blockedScanFunc, Func.block]]
    exact RunsCall.append_normal hload' htrue'
  obtain ⟨s4, hl2, h16', hp4, hm4, hro4⟩ := blockedScan_label2 s3 p2b p2o r x y a0 a1 b0 b1 c0 c1 wind eps
    blocked P2
    (by rw [hsloc 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
    (by rw [hsloc 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
    (by rw [hm3, hmL, hm0]; exact hP2) hx hy
    (by rw [hsloc 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
    (by rw [hsloc 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
    (by rw [hsloc 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
    (by rw [hsloc 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
    (by rw [hsloc 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4)
    (by rw [hsloc 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5)
    (by rw [hsloc 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8)
    (by rw [hsloc 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9)
    (by rw [hsloc 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16)
    (by rw [hr3, hrL, hr0]; exact hro)
  have h10s4 : s4.locals 10 = some (.ptr nb no) := by
    rw [hp4 10 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpt 10 (by decide) (by decide) (by decide) (by decide),
        hpL 10 (by decide) (by decide) (by decide),
        hp0 10 (by decide)]
    exact h10
  have h12s4 : s4.locals 12 = some (.int IntTy.u32 r) := by
    rw [hp4 12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpt 12 (by decide) (by decide) (by decide) (by decide),
        hpL 12 (by decide) (by decide) (by decide),
        hp0 12 (by decide)]
    exact h12
  have hN4 : s4.mem nb = some N := by rw [hm4, hm3, hmL, hm0]; exact hN
  obtain ⟨s5, hadv, h12', _h22', hmadv, hroadv, hpa⟩ :=
    blockedScan_advance s4 nb no r nxt N h10s4 h12s4 hN4 hcellN
  refine ⟨s5, ?_, h12', ?_, ?_, ?_, ?_⟩
  · have hb0 : RunsCall blockedScanProg s (Func.block blockedScanFunc 0) (.jump 1) s1 := by
      simpa [blockedScanFunc, Func.block] using h0run
    have hl2' : RunsCall blockedScanProg s3 (Func.block blockedScanFunc 2) (.jump 3) s4 := by
      simpa [blockedScanFunc, Func.block] using hl2
    exact LoopAt.jump hb0 (LoopAt.jump hb1 (LoopAt.jump hl2' (LoopAt.jump hadv (LoopAt.zero s5 0))))
  · simpa [hpa 16 (by decide)] using h16'
  · rw [hmadv, hm4, hm3, hmL, hm0]
  · rw [hroadv, hro4, hr3, hrL, hr0]
  · intro rr h12 h16 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34
    rw [hpa rr h12 h22, hp4 rr h16 h31 h32 h33 h34, hpt rr h27 h28 h29 h30,
        hpL rr h24 h25 h26, hp0 rr h23]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem scanRing_iter_eq (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel r blocked : Nat)
    (hr0 : r ≠ 0)
    (hbit : (reflexByte R ro r >>> (r &&& 7)) % 2 = 1) :
    scanRing N R P no ro po pp pc pn wind eps (fuel + 1) r blocked =
      scanRing N R P no ro po pp pc pn wind eps fuel (nxtCell N no r)
        (Nat.lor blocked (if pointInTriPt (p2dPt P po r) pp pc pn wind eps then 1 else 0)) := by
  rw [scanRing.eq_2]
  simp [hr0, hbit]
  by_cases hp : pointInTriPt (p2dPt P po r) pp pc pn wind eps = true
  · simp [hp]
  · simp [hp]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Per-iteration invariant for the blocked ring scan: pointers/memory blocks,
parameter registers, global cell availability for `nxt`/reflex/p2d, and the
current `r`/`prev`/`blocked`. -/
structure ScanInv (s : State) (nb no rb ro p2b p2o r prev blocked : Nat)
    (N R P2 : Block) (a0 a1 b0 b1 c0 c1 wind eps : Nat) : Prop where
  h10 : s.locals 10 = some (.ptr nb no)
  h11 : s.locals 11 = some (.ptr rb ro)
  h12 : s.locals 12 = some (.int IntTy.u32 r)
  h13 : s.locals 13 = some (.int IntTy.u32 prev)
  h14 : s.locals 14 = some (.ptr p2b p2o)
  h16 : s.locals 16 = some (.int IntTy.u32 blocked)
  h0 : s.locals 0 = some (.f64 a0)
  h1 : s.locals 1 = some (.f64 a1)
  h2 : s.locals 2 = some (.f64 b0)
  h3 : s.locals 3 = some (.f64 b1)
  h4 : s.locals 4 = some (.f64 c0)
  h5 : s.locals 5 = some (.f64 c1)
  h8 : s.locals 8 = some (.f64 wind)
  h9 : s.locals 9 = some (.f64 eps)
  hN : s.mem nb = some N
  hR : s.mem rb = some R
  hP2 : s.mem p2b = some P2
  hro : s.ro = false
  hcellN : ∀ q, no + q * 4 + 4 ≤ N.length → Cell N (no + q * 4) 4 (nxtCell N no q)
  hcellR : ∀ q, ro + (q >>> 3) + 1 ≤ R.length → Cell R (ro + (q >>> 3)) 1 (reflexByte R ro q)
  hcellP2x : ∀ q, p2o + q * 16 + 8 ≤ P2.length → Cell P2 (p2o + q * 16) 8 (pf64d P2 p2o (q * 16))
  hcellP2y : ∀ q, p2o + q * 16 + 8 + 8 ≤ P2.length → Cell P2 (p2o + q * 16 + 8) 8 (pf64d P2 p2o (q * 16 + 8))

theorem ScanInv.start {s nb no rb ro p2b p2o r prev blocked N R P2 a0 a1 b0 b1 c0 c1 wind eps}
    (h : ScanInv s nb no rb ro p2b p2o r prev blocked N R P2 a0 a1 b0 b1 c0 c1 wind eps) :
    s.locals 10 = some (.ptr nb no) := h.h10

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- The ring vertex `r` indexes valid cells of all four scan arrays. -/
def ScanRange (N R P2 : Block) (no ro p2o r : Nat) : Prop :=
  no + r * 4 + 4 ≤ N.length ∧ ro + (r >>> 3) + 1 ≤ R.length ∧
  p2o + r * 16 + 8 ≤ P2.length ∧ p2o + r * 16 + 8 + 8 ≤ P2.length

theorem blockedScan_iter_inv
    {s : State} {nb no r prev rb ro p2b p2o blocked : Nat}
    {N R P2 : Block} {a0 a1 b0 b1 c0 c1 wind eps : Nat}
    (inv : ScanInv s nb no rb ro p2b p2o r prev blocked N R P2 a0 a1 b0 b1 c0 c1 wind eps)
    (hbit : (reflexByte R ro r >>> (r &&& 7)) % 2 = 1)
    (hne : r ≠ prev) (hrg : ScanRange N R P2 no ro p2o r) :
    ∃ s5, LoopAt blockedScanProg blockedScanFunc 4 s 0 0 .normal s5 ∧
      ScanInv s5 nb no rb ro p2b p2o (nxtCell N no r) prev
        (Nat.lor blocked (if pointInTriPt
          (pf64d P2 p2o (r * 16), pf64d P2 p2o (r * 16 + 8))
          (a0,a1) (b0,b1) (c0,c1) wind eps then 1 else 0))
        N R P2 a0 a1 b0 b1 c0 c1 wind eps ∧
      s5.mem = s.mem ∧ s5.ro = s.ro := by
  obtain ⟨s5, hrun, h12', h16', hmem5, hro5, hpres⟩ :=
    blockedScan_iter_true s nb no r prev (nxtCell N no r) rb ro
      (reflexByte R ro r) p2b p2o
      (pf64d P2 p2o (r * 16)) (pf64d P2 p2o (r * 16 + 8))
      a0 a1 b0 b1 c0 c1 wind eps blocked N R P2
      inv.h10 inv.h12 inv.h13 inv.hN (inv.hcellN r hrg.1) hne
      inv.h11 inv.hR (inv.hcellR r hrg.2.1) inv.h14 inv.hP2 (inv.hcellP2x r hrg.2.2.1) (inv.hcellP2y r hrg.2.2.2)
      inv.h0 inv.h1 inv.h2 inv.h3 inv.h4 inv.h5 inv.h8 inv.h9 inv.h16
      hbit inv.hro
  have hp0 : s5.locals 0 = some (.f64 a0) := by
    rw [hpres 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h0
  have hp1 : s5.locals 1 = some (.f64 a1) := by
    rw [hpres 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h1
  have hp2 : s5.locals 2 = some (.f64 b0) := by
    rw [hpres 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h2
  have hp3 : s5.locals 3 = some (.f64 b1) := by
    rw [hpres 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h3
  have hp4 : s5.locals 4 = some (.f64 c0) := by
    rw [hpres 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h4
  have hp5 : s5.locals 5 = some (.f64 c1) := by
    rw [hpres 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h5
  have hp8 : s5.locals 8 = some (.f64 wind) := by
    rw [hpres 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h8
  have hp9 : s5.locals 9 = some (.f64 eps) := by
    rw [hpres 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h9
  have hp10 : s5.locals 10 = some (.ptr nb no) := by
    rw [hpres 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h10
  have hp11 : s5.locals 11 = some (.ptr rb ro) := by
    rw [hpres 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h11
  have hp13 : s5.locals 13 = some (.int IntTy.u32 prev) := by
    rw [hpres 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h13
  have hp14 : s5.locals 14 = some (.ptr p2b p2o) := by
    rw [hpres 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact inv.h14
  have hN5 : s5.mem nb = some N := by rw [hmem5]; exact inv.hN
  have hR5 : s5.mem rb = some R := by rw [hmem5]; exact inv.hR
  have hP25 : s5.mem p2b = some P2 := by rw [hmem5]; exact inv.hP2
  have hro5' : s5.ro = false := by rw [hro5]; exact inv.hro
  refine ⟨s5, hrun, ?_, hmem5, hro5⟩
  exact ScanInv.mk hp10 hp11 h12' hp13 hp14 h16' hp0 hp1 hp2 hp3 hp4 hp5
    hp8 hp9 hN5 hR5 hP25 hro5' inv.hcellN inv.hcellR inv.hcellP2x inv.hcellP2y

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0


namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem scanRing_iter_skip_reflex (N R P : Block) (no ro po : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel r blocked : Nat)
    (hr0 : r ≠ 0)
    (hbit : (reflexByte R ro r >>> (r &&& 7)) % 2 = 0) :
    scanRing N R P no ro po pp pc pn wind eps (fuel + 1) r blocked =
      scanRing N R P no ro po pp pc pn wind eps fuel (nxtCell N no r) blocked := by
  rw [scanRing.eq_2]
  simp [hr0, hbit]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_iter_false
    (s : State) (nb no r prev nxt rb ro byte : Nat) (N R : Block)
    (h10 : s.locals 10 = some (.ptr nb no))
    (h12 : s.locals 12 = some (.int IntTy.u32 r))
    (h13 : s.locals 13 = some (.int IntTy.u32 prev))
    (hN : s.mem nb = some N) (hcellN : Cell N (no + r * 4) 4 nxt)
    (hne : r ≠ prev)
    (h11 : s.locals 11 = some (.ptr rb ro))
    (hR : s.mem rb = some R) (hcellR : Cell R (ro + (r >>> 3)) 1 byte)
    (hbit : (byte >>> (r &&& 7)) % 2 = 0)
    (hro : s.ro = false) :
    ∃ s4, LoopAt blockedScanProg blockedScanFunc 3 s 0 0 .normal s4 ∧
      s4.locals 12 = some (.int IntTy.u32 nxt) ∧ s4.mem = s.mem ∧ s4.ro = s.ro ∧
      (∀ rr, rr ≠ 12 → rr ≠ 22 → rr ≠ 23 → rr ≠ 24 → rr ≠ 25 → rr ≠ 26 →
        rr ≠ 27 → rr ≠ 28 → rr ≠ 29 → rr ≠ 30 → s4.locals rr = s.locals rr) := by
  obtain ⟨s1, h0run, _h23s1, hm0, hr0, hp0⟩ :=
    blockedScan_nonzero_step s r prev h12 h13 hne
  obtain ⟨s2, hload, h26s2, hmL, hrL, hpL⟩ := blockedScan_reflex_load s1 rb ro r byte R
    (by simpa [hp0 11 (by decide)] using h11)
    (by simpa [hp0 12 (by decide)] using h12)
    (by rw [hm0]; exact hR) hcellR
  obtain ⟨s3, hfalse, hmF, hrF, hpF⟩ := blockedScan_reflex_false s2 r byte
    (by rw [hpL 12 (by decide) (by decide) (by decide), hp0 12 (by decide)]; exact h12)
    h26s2 hbit
  have hb1 : RunsCall blockedScanProg s1 (Func.block blockedScanFunc 1) (.jump 3) s3 := by
    have hload' : RunsCall blockedScanProg s1 [.const 24 (.int IntTy.u32 3),
      .bin 25 .shr (some IntTy.u32) 12 24, .index 26 11 25 1,
      .load 26 (.int IntTy.u8) 26, .cast 26 IntTy.u32 26] .normal s2 := hload
    have hfalse' : RunsCall blockedScanProg s2 [.const 27 (.int IntTy.u32 7),
      .bin 28 .band (some IntTy.u32) 12 27, .bin 29 .shr (some IntTy.u32) 26 28,
      .const 30 (.int IntTy.u32 1), .bin 29 .band (some IntTy.u32) 29 30,
      .branch 29 2 3] (.jump 3) s3 := hfalse
    rw [show Func.block blockedScanFunc 1 =
      ([.const 24 (.int IntTy.u32 3), .bin 25 .shr (some IntTy.u32) 12 24,
        .index 26 11 25 1, .load 26 (.int IntTy.u8) 26, .cast 26 IntTy.u32 26] ++
       [.const 27 (.int IntTy.u32 7), .bin 28 .band (some IntTy.u32) 12 27,
        .bin 29 .shr (some IntTy.u32) 26 28, .const 30 (.int IntTy.u32 1),
        .bin 29 .band (some IntTy.u32) 29 30, .branch 29 2 3]) by
        simp [blockedScanFunc, Func.block]]
    exact RunsCall.append_normal hload' hfalse'
  have h10s3 : s3.locals 10 = some (.ptr nb no) := by
    rw [hpF 10 (by decide) (by decide) (by decide) (by decide),
        hpL 10 (by decide) (by decide) (by decide), hp0 10 (by decide)]
    exact h10
  have h12s3 : s3.locals 12 = some (.int IntTy.u32 r) := by
    rw [hpF 12 (by decide) (by decide) (by decide) (by decide),
        hpL 12 (by decide) (by decide) (by decide), hp0 12 (by decide)]
    exact h12
  have hN3 : s3.mem nb = some N := by rw [hmF, hmL, hm0]; exact hN
  obtain ⟨s4, hadv, h12', _h22', hmA, hrA, hpA⟩ :=
    blockedScan_advance s3 nb no r nxt N h10s3 h12s3 hN3 hcellN
  refine ⟨s4, ?_, h12', ?_, ?_, ?_⟩
  have hb0 : RunsCall blockedScanProg s (Func.block blockedScanFunc 0) (.jump 1) s1 := by
    simpa [blockedScanFunc, Func.block] using h0run
  have hb3 : RunsCall blockedScanProg s3 (Func.block blockedScanFunc 3) (.jump 0) s4 := by
    simpa [blockedScanFunc, Func.block] using hadv
  · exact LoopAt.jump hb0 (LoopAt.jump hb1 (LoopAt.jump hb3 (LoopAt.zero s4 0)))
  · rw [hmA, hmF, hmL, hm0]
  · rw [hrA, hrF, hrL, hr0]
  · intro rr h12 h22 h23 h24 h25 h26 h27 h28 h29 h30
    rw [hpA rr h12 h22, hpF rr h27 h28 h29 h30, hpL rr h24 h25 h26, hp0 rr h23]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem blockedScan_iter_false_inv
    {s : State} {nb no r prev rb ro p2b p2o blocked : Nat}
    {N R P2 : Block} {a0 a1 b0 b1 c0 c1 wind eps : Nat}
    (inv : ScanInv s nb no rb ro p2b p2o r prev blocked N R P2 a0 a1 b0 b1 c0 c1 wind eps)
    (hbit : (reflexByte R ro r >>> (r &&& 7)) % 2 = 0)
    (hne : r ≠ prev) (hrg : ScanRange N R P2 no ro p2o r) :
    ∃ s4, LoopAt blockedScanProg blockedScanFunc 3 s 0 0 .normal s4 ∧
      ScanInv s4 nb no rb ro p2b p2o (nxtCell N no r) prev blocked
        N R P2 a0 a1 b0 b1 c0 c1 wind eps ∧
      s4.mem = s.mem ∧ s4.ro = s.ro := by
  obtain ⟨s4, hrun, h12', hmem4, hro4, hpres⟩ :=
    blockedScan_iter_false s nb no r prev (nxtCell N no r) rb ro
      (reflexByte R ro r) N R inv.h10 inv.h12 inv.h13 inv.hN (inv.hcellN r hrg.1) hne
      inv.h11 inv.hR (inv.hcellR r hrg.2.1) hbit inv.hro
  have hp0 : s4.locals 0 = some (.f64 a0) := by
    rw [hpres 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h0
  have hp1 : s4.locals 1 = some (.f64 a1) := by
    rw [hpres 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h1
  have hp2 : s4.locals 2 = some (.f64 b0) := by
    rw [hpres 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h2
  have hp3 : s4.locals 3 = some (.f64 b1) := by
    rw [hpres 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h3
  have hp4 : s4.locals 4 = some (.f64 c0) := by
    rw [hpres 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h4
  have hp5 : s4.locals 5 = some (.f64 c1) := by
    rw [hpres 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h5
  have hp8 : s4.locals 8 = some (.f64 wind) := by
    rw [hpres 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h8
  have hp9 : s4.locals 9 = some (.f64 eps) := by
    rw [hpres 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h9
  have hp10 : s4.locals 10 = some (.ptr nb no) := by
    rw [hpres 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h10
  have hp11 : s4.locals 11 = some (.ptr rb ro) := by
    rw [hpres 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h11
  have hp13 : s4.locals 13 = some (.int IntTy.u32 prev) := by
    rw [hpres 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h13
  have hp14 : s4.locals 14 = some (.ptr p2b p2o) := by
    rw [hpres 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h14
  have hp16 : s4.locals 16 = some (.int IntTy.u32 blocked) := by
    rw [hpres 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact inv.h16
  have hN4 : s4.mem nb = some N := by rw [hmem4]; exact inv.hN
  have hR4 : s4.mem rb = some R := by rw [hmem4]; exact inv.hR
  have hP24 : s4.mem p2b = some P2 := by rw [hmem4]; exact inv.hP2
  have hro4' : s4.ro = false := by rw [hro4]; exact inv.hro
  refine ⟨s4, hrun, ?_, hmem4, hro4⟩
  exact ScanInv.mk hp10 hp11 h12' hp13 hp14 hp16 hp0 hp1 hp2 hp3 hp4 hp5 hp8 hp9
    hN4 hR4 hP24 hro4' inv.hcellN inv.hcellR inv.hcellP2x inv.hcellP2y

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Ring-terminating scan model: walks from `r` until `r = prev`. -/
def scanRingC (N R P : Block) (no ro po : Nat) (prev : Nat)
    (pp pc pn : Nat × Nat) (wind eps : Nat) : Nat → Nat → Nat → Nat
  | 0, r, blocked => blocked
  | fuel + 1, r, blocked =>
      if r = prev then blocked
      else
        let rb := if (reflexByte R ro r >>> (r &&& 7)) % 2 = 1 then
                    pointInTriPt (p2dPt P po r) pp pc pn wind eps else false
        scanRingC N R P no ro po prev pp pc pn wind eps fuel (nxtCell N no r)
          (if rb then Nat.lor blocked 1 else blocked)

theorem scanRingC_close (N R P : Block) (no ro po prev : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel r blocked : Nat)
    (h : r = prev) :
    scanRingC N R P no ro po prev pp pc pn wind eps (fuel + 1) r blocked = blocked := by
  rw [scanRingC.eq_2]
  simp [h]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem scanRingC_iter_eq (N R P : Block) (no ro po prev : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel r blocked : Nat)
    (hr : r ≠ prev)
    (hbit : (reflexByte R ro r >>> (r &&& 7)) % 2 = 1) :
    scanRingC N R P no ro po prev pp pc pn wind eps (fuel + 1) r blocked =
      scanRingC N R P no ro po prev pp pc pn wind eps fuel (nxtCell N no r)
        (Nat.lor blocked (if pointInTriPt (p2dPt P po r) pp pc pn wind eps then 1 else 0)) := by
  rw [scanRingC.eq_2]
  simp [hr, hbit]
  by_cases hp : pointInTriPt (p2dPt P po r) pp pc pn wind eps = true <;> simp [hp]

theorem scanRingC_iter_skip (N R P : Block) (no ro po prev : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel r blocked : Nat)
    (hr : r ≠ prev)
    (hbit : (reflexByte R ro r >>> (r &&& 7)) % 2 = 0) :
    scanRingC N R P no ro po prev pp pc pn wind eps (fuel + 1) r blocked =
      scanRingC N R P no ro po prev pp pc pn wind eps fuel (nxtCell N no r) blocked := by
  rw [scanRingC.eq_2]
  simp [hr, hbit]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen


end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- The C scan starts at `nxt[next]` and stops at `prev`. -/
def blockedScanStart (N R P : Block) (no ro po : Nat) (prev next : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel : Nat) : Nat :=
  scanRingC N R P no ro po prev pp pc pn wind eps fuel (nxtCell N no next) 0

theorem lor01 {b : Nat} (hb : b = 0 ∨ b = 1) :
    Nat.lor b 1 = 0 ∨ Nat.lor b 1 = 1 := by
  rcases hb with hb | hb <;> subst b
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)

theorem scanRingC_01 (N R P : Block) (no ro po prev : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel r b : Nat)
    (hb : b = 0 ∨ b = 1) :
    scanRingC N R P no ro po prev pp pc pn wind eps fuel r b = 0 ∨
    scanRingC N R P no ro po prev pp pc pn wind eps fuel r b = 1 := by
  induction fuel generalizing r b with
  | zero => exact hb
  | succ f ih =>
      rw [scanRingC.eq_2]
      by_cases h : r = prev
      · rw [if_pos h]; exact hb
      · rw [if_neg h]
        dsimp only
        split
        · split
          · apply ih; exact lor01 hb
          · apply ih; exact hb
        · apply ih; exact hb

theorem blockedScanStart_01 (N R P : Block) (no ro po prev next : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel : Nat) :
    blockedScanStart N R P no ro po prev next pp pc pn wind eps fuel = 0 ∨
    blockedScanStart N R P no ro po prev next pp pc pn wind eps fuel = 1 :=
  scanRingC_01 N R P no ro po prev pp pc pn wind eps fuel
    (nxtCell N no next) 0 (Or.inl rfl)

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- Weaken a fuel-indexed loop to a larger program (same function layout). -/
theorem LoopAt.weaken_append {p q : Prog} {fn : Func} {fuel : Nat}
    {s : State} {l l' : Label} {o : Outcome} {s' : State}
    (h : LoopAt p fn fuel s l l' o s') :
    LoopAt (p ++ q) fn fuel s l l' o s' := by
  induction h with
  | zero => exact LoopAt.zero _ _
  | ret hrun => exact LoopAt.ret (runsCall_weaken_append hrun)
  | brk hrun => exact LoopAt.brk (runsCall_weaken_append hrun)
  | cont hrun => exact LoopAt.cont (runsCall_weaken_append hrun)
  | normal hrun rest ih => exact LoopAt.normal (runsCall_weaken_append hrun) ih
  | jump hrun rest ih => exact LoopAt.jump (runsCall_weaken_append hrun) ih

/-- A terminating fuel loop (outcome not `.normal`) is a block run. -/
theorem LoopAt.toBlockRunsCall {p : Prog} {fn : Func} {fuel : Nat}
    {s : State} {l l' : Label} {o : Outcome} {s' : State}
    (h : LoopAt p fn fuel s l l' o s') (ho : o ≠ .normal) :
    BlockRunsCall p s fn l o s' := by
  induction h with
  | zero => exact (ho rfl).elim
  | ret hrun => exact BlockRunsCall.ret hrun
  | brk hrun => exact BlockRunsCall.brk hrun
  | cont hrun => exact BlockRunsCall.cont hrun
  | normal hrun rest ih => exact BlockRunsCall.normal hrun (ih ho)
  | jump hrun rest ih => exact BlockRunsCall.jump hrun (ih ho)

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-! `tobj_tess.c` runs

```
uint32_t r = w->nxt[next];
while (r != prev) {
  if (tobj_tess_is_reflex(w, r) && tobj_point_in_tri(...)) blocked = 1;
  r = w->nxt[r];
}
```

so it *tests* every `r` with `r ≠ prev`.  The executed `blockedScanFunc`
instead compares the loaded successor `nxt[r]` with `prev` at the top of its
loop, and exits without testing `r` when `nxt[r] = prev`.  This lemma pins the
current control flow so the one-vertex discrepancy is checkable; fixing it
requires changing block 0/3 and re-proving the scan refinement. -/
theorem blockedScan_block0_control :
    Func.block blockedScanFunc 0 =
      [Instr.bin 23 BinOp.eq (some IntTy.u32) 12 13,
       Instr.branch 23 4 1] := rfl

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- With only the block-length bound, the `nxt`/`prv` cell value `nxtCell` is a
valid 4-byte cell.  This removes the need to assume the `prv` cell separately;
only the numeric bound (`nxtCell … ≤ n`) remains context-specific. -/
theorem cell_nxtCell (N : Block) (no r : Nat)
    (h : no + r * 4 + 4 ≤ N.length) :
    Cell N (no + r * 4) 4 (nxtCell N no r) := by
  have hlen : ((N.drop (no + r * 4)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨h, ?_, ?_⟩
  · simp only [nxtCell]
    rw [encodeLE_decodeLE 4 ((N.drop (no + r * 4)).take 4) hlen]
  · simp only [nxtCell]
    have hlt := decodeLE_lt ((N.drop (no + r * 4)).take 4)
    rw [hlen] at hlt
    exact hlt


theorem cell_reflexByte (R : Block) (ro q : Nat)
    (h : ro + (q >>> 3) + 1 ≤ R.length) :
    Cell R (ro + (q >>> 3)) 1 (reflexByte R ro q) := by
  have hlen : ((R.drop (ro + (q >>> 3))).take 1).length = 1 := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨h, ?_, ?_⟩
  · simp only [reflexByte]
    rw [encodeLE_decodeLE 1 ((R.drop (ro + (q >>> 3))).take 1) hlen]
  · simp only [reflexByte]
    have hlt := decodeLE_lt ((R.drop (ro + (q >>> 3))).take 1)
    rw [hlen] at hlt
    exact hlt

theorem cell_pf64d (P2 : Block) (po o : Nat)
    (h : po + o + 8 ≤ P2.length) :
    Cell P2 (po + o) 8 (pf64d P2 po o) := by
  have hlen : ((P2.drop (po + o)).take 8).length = 8 := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨h, ?_, ?_⟩
  · simp only [pf64d]
    rw [encodeLE_decodeLE 8 ((P2.drop (po + o)).take 8) hlen]
  · simp only [pf64d]
    have hlt := decodeLE_lt ((P2.drop (po + o)).take 8)
    rw [hlen] at hlt
    exact hlt

/-- With a clear reflex array the scan never accumulates a block bit, so the
computed value is exactly the incoming accumulator (in particular `0`). -/
theorem scanRingC_of_reflex_zero (N R P : Block) (no ro po prev : Nat)
    (pp pc pn : Nat × Nat) (wind eps : Nat)
    (hR0 : ∀ q, reflexByte R ro q = 0) :
    ∀ fuel r b, scanRingC N R P no ro po prev pp pc pn wind eps fuel r b = b := by
  intro fuel
  induction fuel with
  | zero => intro r b; rfl
  | succ f ih =>
      intro r b
      by_cases h : r = prev
      · rw [scanRingC.eq_2]; simp [h]
      · rw [scanRingC.eq_2]
        simp only [h, if_false]
        have hrb : reflexByte R ro r = 0 := hR0 r
        rw [hrb]
        simp
        exact ih (nxtCell N no r) b


/-- A clear reflex array makes the C-start scan return exactly `0`. -/
theorem blockedScanStart_zero_of_reflex_zero (N R P : Block) (no ro po prev next : Nat)
    (pp pc pn : Nat × Nat) (wind eps fuel : Nat)
    (hR0 : ∀ q, reflexByte R ro q = 0) :
    blockedScanStart N R P no ro po prev next pp pc pn wind eps fuel = 0 := by
  unfold blockedScanStart
  exact scanRingC_of_reflex_zero N R P no ro po prev pp pc pn wind eps hR0 fuel
    (nxtCell N no next) 0

end Obj.C0
