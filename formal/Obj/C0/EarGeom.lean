import Obj.C0.EarDecision
import Obj.C0.Orient2d

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Callable geometry preparation for an ear decision: load the six f64
coordinates of `prev`, `cur`, `next` from the p2d block and call `orient2d`,
producing the raw value used by `earDecisionPure`. -/

def fid_earGeomPrep : Nat := prog.size
def fid_earGeomOrient : Nat := prog.size + 1

def earGeomPrepFunc : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.index 6 0 1 16,
     .load 7 (.f64) 6,
     .field 8 6 8,
     .load 9 (.f64) 8,
     .index 10 0 2 16,
     .load 11 (.f64) 10,
     .field 12 10 8,
     .load 13 (.f64) 12,
     .index 14 0 3 16,
     .load 15 (.f64) 14,
     .field 16 14 8,
     .load 17 (.f64) 16,
     .call (some 18) fid_earGeomOrient #[7, 9, 11, 13, 15, 17],
     .ret (some 18)].toArray
  ]

def earGeomProg : Prog := prog ++ #[earGeomPrepFunc, orient2dFunc]

theorem fid_earGeomPrep_correct :
    earGeomProg.getFunc fid_earGeomPrep = some earGeomPrepFunc := by
  simp [earGeomProg, fid_earGeomPrep, Prog.getFunc]

theorem fid_earGeomOrient_correct :
    earGeomProg.getFunc fid_earGeomOrient = some orient2dFunc := by
  simp [earGeomProg, fid_earGeomOrient, Prog.getFunc]

/-! A single p2d point load: given `w->p2d` pointer in register 0 and an index
in register 1, load the two f64 coordinates into registers 2 and 3. -/

def p2dPointFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.index 4 0 1 16,
     .load 2 (.f64) 4,
     .field 5 4 8,
     .load 3 (.f64) 5,
     .ret none].toArray
  ]

def p2dPointProg : Prog := prog ++ #[p2dPointFunc]

theorem p2d_point_refines
    (s : State) (p2b p2o i : Nat) (P2 : Block)
    (h0 : s.locals 0 = some (.ptr p2b p2o))
    (h1 : s.locals 1 = some (.int IntTy.u32 i))
    (hP2 : s.mem p2b = some P2)
    (hbound : p2o + i * 16 + 16 ≤ P2.length)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall p2dPointProg s p2dPointFunc 0 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (pf64d P2 p2o (i * 16))) ∧
      sF.locals 3 = some (.f64 (pf64d P2 p2o (i * 16 + 8))) ∧
      sF.mem = s.mem := by
  let p : Val := .ptr p2b (p2o + i * 16)
  let s1 : State := { s with locals := s.locals.upd 4 p }
  have hidx : StepCall p2dPointProg s (.index 4 0 1 16) .normal s1 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr p2b p2o) (t := IntTy.u32) (n := i) (p' := p)
    · simpa [s1] using h0
    · simpa [s1] using h1
    · simp [p, Memory.ptrAddN, hP2]
      omega
  let s2 : State := { s1 with locals := s1.locals.upd 2 (.f64 (pf64d P2 p2o (i * 16))) }
  have hld2 : StepCall p2dPointProg s1 (.load 2 (.f64) 4) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := p) (v := .f64 (pf64d P2 p2o (i * 16)))
    · simp [s2, s1, Locals.upd]
    · have hb : p2o + i * 16 + 8 ≤ P2.length := by omega
      have hb' : p2o + (i * 16 + 8) ≤ P2.length := by omega
      simp [p, Memory.load, readBytes, pf64d, hP2, hb, hb', s1]
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.ptr p2b (p2o + i * 16 + 8)) }
  have hfld : StepCall p2dPointProg s2 (.field 5 4 8) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := p) (p' := .ptr p2b (p2o + i * 16 + 8))
    · rfl
    · simp [p, s2, s1, Memory.ptrAddN, hP2]
      omega
  let s4 : State := { s3 with locals := s3.locals.upd 3 (.f64 (pf64d P2 p2o (i * 16 + 8))) }
  have hld3 : StepCall p2dPointProg s3 (.load 3 (.f64) 5) .normal s4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + i * 16 + 8)) (v := .f64 (pf64d P2 p2o (i * 16 + 8)))
    · simp [s4, s3, Locals.upd]
    · have hb : p2o + i * 16 + 8 + 8 ≤ P2.length := by omega
      have hb' : p2o + (i * 16 + 8) + 8 ≤ P2.length := by omega
      have hb'' : p2o + (i * 16 + 8) = p2o + i * 16 + 8 := by omega
      simp [Memory.load, readBytes, pf64d, hP2, hb, hb', hb'', s3, s2, s1]
  have hret : StepCall p2dPointProg s4 (.ret none) (.ret none) s4 :=
    StepCall.lift StepF.retNone
  refine ⟨s4, ?_, ?_, ?_, ?_⟩
  · exact BlockRunsCall.ret (by
      unfold p2dPointFunc
      exact RunsCall.step hidx (RunsCall.step hld2
        (RunsCall.step hfld (RunsCall.step hld3
          (RunsCall.stop (rest := []) hret (by simp))))))
  · rfl
  · rfl
  · simp [s4, s3, s2, s1]

end Obj.C0
