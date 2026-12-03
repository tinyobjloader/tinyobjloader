import Obj.C0.Orient2dUnfused
import Obj.C0.Build

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# FlatC fused `tobj_orient2d` (`TOBJ_TESS_USE_FMA`)

C: `fma(b0-a0, c1-a1, -((b1-a1)*(c0-a0)))`.  Uses the `ffma` instruction
(IEEE `fusedMultiplyAdd`, one rounding).  The Rocq side
(`formal/rocq/Orient2dFma.v`) proves its error band.
-/

def nwNeg (a : Nat) : Nat := Memory.f64Bits (Float.neg (Memory.f64Of a))
def nwFma (a b c : Nat) : Nat :=
  Memory.f64Bits (Float.fma (Memory.f64Of a) (Memory.f64Of b) (Memory.f64Of c))

def orient2dF (a0 a1 b0 b1 c0 c1 : Nat) : Nat :=
  nwFma (nwSub b0 a0) (nwSub c1 a1) (nwNeg (nwMul (nwSub b1 a1) (nwSub c0 a0)))

def orient2dFFunc : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.fbin 6 .sub .f64 2 0,
     .fbin 7 .sub .f64 5 1,
     .fbin 8 .sub .f64 3 1,
     .fbin 9 .sub .f64 4 0,
     .fbin 11 .mul .f64 8 9,
     .fun 13 .neg .f64 11,
     .ffma 12 6 7 13,
     .ret (some 12)].toArray
  ]

theorem orient2dF_refines (s : State) (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals 0 = some (.f64 a0))
    (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0))
    (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0))
    (h5 : s.locals 5 = some (.f64 c1)) :
    ∃ sF, BlockRunsCall prog s orient2dFFunc 0
        (.ret (some (.f64 (orient2dF a0 a1 b0 b1 c0 c1)))) sF ∧
      sF.mem = s.mem := by
  let o1 : State := { s with locals := s.locals.upd 6 (.f64 (nwSub b0 a0)) }
  let o2 : State := { o1 with locals := o1.locals.upd 7 (.f64 (nwSub c1 a1)) }
  let o3 : State := { o2 with locals := o2.locals.upd 8 (.f64 (nwSub b1 a1)) }
  let o4 : State := { o3 with locals := o3.locals.upd 9 (.f64 (nwSub c0 a0)) }
  let o5 : State := { o4 with locals := o4.locals.upd 11 (.f64 (nwMul (nwSub b1 a1) (nwSub c0 a0))) }
  let o6 : State := { o5 with locals := o5.locals.upd 13 (.f64 (nwNeg (nwMul (nwSub b1 a1) (nwSub c0 a0)))) }
  let o7 : State := { o6 with locals := o6.locals.upd 12 (.f64 (orient2dF a0 a1 b0 b1 c0 c1)) }
  have hs6 : StepF prog s (.fbin 6 .sub .f64 2 0) .normal o1 := by
    apply StepF.fbin (va := .f64 b0) (vb := .f64 a0) (v := .f64 (nwSub b0 a0))
    · exact h2
    · exact h0
    · simp [nwSub, Memory.evalFBin]
  have hs7 : StepF prog o1 (.fbin 7 .sub .f64 5 1) .normal o2 := by
    apply StepF.fbin (va := .f64 c1) (vb := .f64 a1) (v := .f64 (nwSub c1 a1))
    · simpa [o2, o1, Locals.upd] using h5
    · simpa [o2, o1, Locals.upd] using h1
    · simp [nwSub, Memory.evalFBin]
  have hs8 : StepF prog o2 (.fbin 8 .sub .f64 3 1) .normal o3 := by
    apply StepF.fbin (va := .f64 b1) (vb := .f64 a1) (v := .f64 (nwSub b1 a1))
    · simpa [o3, o2, o1, Locals.upd] using h3
    · simpa [o3, o2, o1, Locals.upd] using h1
    · simp [nwSub, Memory.evalFBin]
  have hs9 : StepF prog o3 (.fbin 9 .sub .f64 4 0) .normal o4 := by
    apply StepF.fbin (va := .f64 c0) (vb := .f64 a0) (v := .f64 (nwSub c0 a0))
    · simpa [o4, o3, o2, o1, Locals.upd] using h4
    · simpa [o4, o3, o2, o1, Locals.upd] using h0
    · simp [nwSub, Memory.evalFBin]
  have hs11 : StepF prog o4 (.fbin 11 .mul .f64 8 9) .normal o5 := by
    apply StepF.fbin (va := .f64 (nwSub b1 a1)) (vb := .f64 (nwSub c0 a0))
      (v := .f64 (nwMul (nwSub b1 a1) (nwSub c0 a0)))
    · simp [o4, o3, Locals.upd]
    · simp [o4, Locals.upd]
    · simp [nwMul, Memory.evalFBin]
  have hs13 : StepF prog o5 (.fun 13 .neg .f64 11) .normal o6 := by
    apply StepF.fun (va := .f64 (nwMul (nwSub b1 a1) (nwSub c0 a0)))
    · simp [o5, Locals.upd]
    · simp [nwNeg, Memory.evalFUn]
  have hs12 : StepF prog o6 (.ffma 12 6 7 13) .normal o7 := by
    apply StepF.ffma (va := .f64 (nwSub b0 a0)) (vb := .f64 (nwSub c1 a1))
      (vc := .f64 (nwNeg (nwMul (nwSub b1 a1) (nwSub c0 a0))))
    · simp [o6, o5, o4, o3, o2, o1, Locals.upd]
    · simp [o6, o5, o4, o3, o2, o1, Locals.upd]
    · simp [o6, Locals.upd]
    · simp [orient2dF, nwFma, Memory.evalFma]
  have hret : StepF prog o7 (.ret (some 12))
      (.ret (some (.f64 (orient2dF a0 a1 b0 b1 c0 c1)))) o7 := by
    apply StepF.retSome
    simp [o7, Locals.upd]
  have hrun : BlockRuns prog s orient2dFFunc 0
      (.ret (some (.f64 (orient2dF a0 a1 b0 b1 c0 c1)))) o7 := by
    unfold orient2dFFunc
    exact BlockRuns.ret (RunsF.step hs6 (RunsF.step hs7 (RunsF.step hs8
      (RunsF.step hs9 (RunsF.step hs11 (RunsF.step hs13
      (RunsF.step hs12 (RunsF.stop hret (by simp)))))))))
  refine ⟨o7, BlockRuns.toCall hrun, ?_⟩
  simp [o7, o6, o5, o4, o3, o2, o1]

/-- The fused `orient2dF` genuinely differs from the unfused `orient2dU` (so the model is not
vacuous): `b = (1+2^-27, 1)`, `c = (1+2^-26, 1+2^-27)` gives `0` unfused, `2^-54` fused. -/
theorem orient2dU_ne_orient2dF :
    orient2dU 0 0 (4607182418800017408 + 2 ^ 25) 4607182418800017408
        (4607182418800017408 + 2 ^ 26) (4607182418800017408 + 2 ^ 25) ≠
      orient2dF 0 0 (4607182418800017408 + 2 ^ 25) 4607182418800017408
        (4607182418800017408 + 2 ^ 26) (4607182418800017408 + 2 ^ 25) := by
  decide +kernel

/-- The modelled `tobj_orient2d` for the selected build (`fusedBuild`). -/
def orient2d (a0 a1 b0 b1 c0 c1 : Nat) : Nat :=
  if fusedBuild then orient2dF a0 a1 b0 b1 c0 c1 else orient2dU a0 a1 b0 b1 c0 c1

def orient2dFunc : Func := if fusedBuild then orient2dFFunc else orient2dUFunc

theorem orient2dFunc_params : orient2dFunc.params = #[0, 1, 2, 3, 4, 5] := by
  unfold orient2dFunc; cases fusedBuild <;> rfl

theorem orient2d_refines (s : State) (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals 0 = some (.f64 a0))
    (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0))
    (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0))
    (h5 : s.locals 5 = some (.f64 c1)) :
    ∃ sF, BlockRunsCall prog s orient2dFunc 0
        (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF ∧
      sF.mem = s.mem := by
  unfold orient2dFunc orient2d
  cases hb : fusedBuild
  · simpa using orient2dU_refines s a0 a1 b0 b1 c0 c1 h0 h1 h2 h3 h4 h5
  · simpa using orient2dF_refines s a0 a1 b0 b1 c0 c1 h0 h1 h2 h3 h4 h5

def orient2dProg : Prog := prog ++ #[orient2dFunc]
def fid_orient2d : Nat := prog.size

theorem orient2d_call_summary (s : State) (dst r0 r1 r2 r3 r4 r5 : Reg)
    (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals r0 = some (.f64 a0))
    (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0))
    (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0))
    (h5 : s.locals r5 = some (.f64 c1)) :
    StepCall orient2dProg s (.call (some dst) fid_orient2d #[r0, r1, r2, r3, r4, r5])
      .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)) } := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by
    simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by
    simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by
    simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by
    simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by
    simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by
    simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ :=
    orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hf : orient2dProg.getFunc fid_orient2d = some orient2dFunc := by
    change (prog ++ #[orient2dFunc])[prog.size]? = some orient2dFunc
    simp
  have hrun2 : BlockRunsCall orient2dProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF :=
    blockRunsCall_weaken_append hrun
  have hstep := StepCall.callSome (p := orient2dProg) (dst := dst)
    (f := fid_orient2d) (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs)
    (fn := orient2dFunc) (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) hf rfl hrun2
  simpa [frame, hmem] using hstep

end Obj.C0
