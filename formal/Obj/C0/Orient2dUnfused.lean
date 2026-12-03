import Obj.C0.Run2d
import Obj.C0.Weaken
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# FlatC unfused `tobj_orient2d` computation (build without `TOBJ_TESS_USE_FMA`)

Computes `(b0-a0)*(c1-a1) - (b1-a1)*(c0-a0)` over six f64 bit patterns.
The helper is appended to the program; its call summary is proved by a
program-extension weakening of the atomic block proof.
-/

def orient2dU (a0 a1 b0 b1 c0 c1 : Nat) : Nat :=
  nwSub (nwMul (nwSub b0 a0) (nwSub c1 a1))
    (nwMul (nwSub b1 a1) (nwSub c0 a0))

def orient2dUFunc : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.fbin 6 .sub .f64 2 0,
     .fbin 7 .sub .f64 5 1,
     .fbin 8 .sub .f64 3 1,
     .fbin 9 .sub .f64 4 0,
     .fbin 10 .mul .f64 6 7,
     .fbin 11 .mul .f64 8 9,
     .fbin 12 .sub .f64 10 11,
     .ret (some 12)].toArray
  ]

theorem orient2dU_refines (s : State) (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals 0 = some (.f64 a0))
    (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0))
    (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0))
    (h5 : s.locals 5 = some (.f64 c1)) :
    ∃ sF, BlockRunsCall prog s orient2dUFunc 0
        (.ret (some (.f64 (orient2dU a0 a1 b0 b1 c0 c1)))) sF ∧
      sF.mem = s.mem := by
  let o1 : State := { s with locals := s.locals.upd 6 (.f64 (nwSub b0 a0)) }
  let o2 : State := { o1 with locals := o1.locals.upd 7 (.f64 (nwSub c1 a1)) }
  let o3 : State := { o2 with locals := o2.locals.upd 8 (.f64 (nwSub b1 a1)) }
  let o4 : State := { o3 with locals := o3.locals.upd 9 (.f64 (nwSub c0 a0)) }
  let o5 : State := { o4 with locals := o4.locals.upd 10 (.f64 (nwMul (nwSub b0 a0) (nwSub c1 a1))) }
  let o6 : State := { o5 with locals := o5.locals.upd 11 (.f64 (nwMul (nwSub b1 a1) (nwSub c0 a0))) }
  let o7 : State := { o6 with locals := o6.locals.upd 12 (.f64 (orient2dU a0 a1 b0 b1 c0 c1)) }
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
  have hs10 : StepF prog o4 (.fbin 10 .mul .f64 6 7) .normal o5 := by
    apply StepF.fbin (va := .f64 (nwSub b0 a0)) (vb := .f64 (nwSub c1 a1))
      (v := .f64 (nwMul (nwSub b0 a0) (nwSub c1 a1)))
    · simp [o5, o4, o3, o2, o1, Locals.upd]
    · simpa [o5, o4, o3, o2, o1, Locals.upd] using (show o2.locals 7 = some (.f64 (nwSub c1 a1)) by
        simp [o2, o1, Locals.upd])
    · simp [nwMul, Memory.evalFBin]
  have hs11 : StepF prog o5 (.fbin 11 .mul .f64 8 9) .normal o6 := by
    apply StepF.fbin (va := .f64 (nwSub b1 a1)) (vb := .f64 (nwSub c0 a0))
      (v := .f64 (nwMul (nwSub b1 a1) (nwSub c0 a0)))
    · simp [o6, o5, o4, o3, o2, o1, Locals.upd]
    · simp [o6, o5, o4, o3, o2, o1, Locals.upd]
    · simp [nwMul, Memory.evalFBin]
  have hs12 : StepF prog o6 (.fbin 12 .sub .f64 10 11) .normal o7 := by
    apply StepF.fbin (va := .f64 (nwMul (nwSub b0 a0) (nwSub c1 a1)))
      (vb := .f64 (nwMul (nwSub b1 a1) (nwSub c0 a0)))
      (v := .f64 (orient2dU a0 a1 b0 b1 c0 c1))
    · simp [o7, o6, o5, o4, o3, o2, o1, Locals.upd]
    · simp [o7, o6, o5, o4, o3, o2, o1, Locals.upd]
    · simp [orient2dU, nwSub, Memory.evalFBin]
  have hret : StepF prog o7 (.ret (some 12))
      (.ret (some (.f64 (orient2dU a0 a1 b0 b1 c0 c1)))) o7 := by
    apply StepF.retSome
    simp [o7, Locals.upd]
  have hrun : BlockRuns prog s orient2dUFunc 0
      (.ret (some (.f64 (orient2dU a0 a1 b0 b1 c0 c1)))) o7 := by
    unfold orient2dUFunc
    exact BlockRuns.ret (RunsF.step hs6 (RunsF.step hs7 (RunsF.step hs8
      (RunsF.step hs9 (RunsF.step hs10 (RunsF.step hs11
      (RunsF.step hs12 (RunsF.stop hret (by simp)))))))))
  refine ⟨o7, BlockRuns.toCall hrun, ?_⟩
  simp [o7, o6, o5, o4, o3, o2, o1]

def orient2dUProg : Prog := prog ++ #[orient2dUFunc]
def fid_orient2dU : Nat := prog.size

theorem orient2dU_call_summary (s : State) (dst r0 r1 r2 r3 r4 r5 : Reg)
    (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals r0 = some (.f64 a0))
    (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0))
    (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0))
    (h5 : s.locals r5 = some (.f64 c1)) :
    StepCall orient2dUProg s (.call (some dst) fid_orient2dU #[r0, r1, r2, r3, r4, r5])
      .normal
      { s with locals := s.locals.upd dst (.f64 (orient2dU a0 a1 b0 b1 c0 c1)) } := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  let frame : State := ⟨frameLocals orient2dUFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by
    simp [frame, vs, orient2dUFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by
    simp [frame, vs, orient2dUFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by
    simp [frame, vs, orient2dUFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by
    simp [frame, vs, orient2dUFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by
    simp [frame, vs, orient2dUFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by
    simp [frame, vs, orient2dUFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ :=
    orient2dU_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hf : orient2dUProg.getFunc fid_orient2dU = some orient2dUFunc := by
    change (prog ++ #[orient2dUFunc])[prog.size]? = some orient2dUFunc
    simp
  have hrun2 : BlockRunsCall orient2dUProg frame orient2dUFunc 0
      (.ret (some (.f64 (orient2dU a0 a1 b0 b1 c0 c1)))) sF :=
    blockRunsCall_weaken_append hrun
  have hstep := StepCall.callSome (p := orient2dUProg) (dst := dst)
    (f := fid_orient2dU) (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs)
    (fn := orient2dUFunc) (v := .f64 (orient2dU a0 a1 b0 b1 c0 c1)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) hf rfl hrun2
  simpa [frame, hmem] using hstep

end Obj.C0
