import Obj.C0.EarDecision
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: FlatC geometric clip decision (branch-free)

`deg = (dabs(raw) <= eps)`, `convex = (wind*raw > eps)` and `blocked` are
i32 bits. The clip flag is `deg | (convex & (1 - blocked))` and the status is
`deg`. Computing it branch-free keeps the whole decision in one basic block,
so the refinement is a simple `Runs` chain.
-/

def clipBits (deg convex blocked : Nat) : Nat × Nat :=
  (Nat.lor deg (Nat.land convex (1 - blocked)), deg)

def earFlatDecisionFunc : Func where
  params := #[20, 21, 22, 23]
  entry := 0
  blocks := #[
    [.call (some 25) 9 #[20],
     .fbin 24 .mul .f64 21 20,
     .fbin 27 .le .f64 25 22,
     .fbin 28 .gt .f64 24 22,
     .const 29 (.int IntTy.i32 1),
     .bin 31 .sub (some IntTy.i32) 29 23,
     .bin 32 .band (some IntTy.i32) 28 31,
     .bin 26 .bor (some IntTy.i32) 27 32,
     .mov 15 27,
     .ret none].toArray
  ]

def earFlatDecisionProg : Prog := prog ++ #[earFlatDecisionFunc]
def fid_earFlatDecision : Nat := prog.size

theorem clipBits_eq_clipDecision (raw wind eps blocked : Nat)
    (hblocked : blocked = 0 ∨ blocked = 1) :
    let deg := if fle (dabsM raw) eps = true then 1 else 0
    let convex := if fgt' (fmulBits wind raw) eps = true then 1 else 0
    clipBits deg convex blocked = clipDecision raw wind eps blocked := by
  dsimp only
  rcases hblocked with rfl | rfl <;>
    by_cases hd : fle (dabsM raw) eps <;>
    by_cases hc : fgt' (fmulBits wind raw) eps <;>
    simp [clipBits, clipDecision, hd, hc]

theorem ear_flat_decision_refines
    (s : State) (raw wind eps blocked : Nat)
    (h20 : s.locals 20 = some (.f64 raw))
    (h21 : s.locals 21 = some (.f64 wind))
    (h22 : s.locals 22 = some (.f64 eps))
    (h23 : s.locals 23 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hro : s.ro = false) :
    let deg := if fle (dabsM raw) eps = true then 1 else 0
    let convex := if fgt' (fmulBits wind raw) eps = true then 1 else 0
    ∃ sF, BlockRunsCall earFlatDecisionProg s earFlatDecisionFunc 0 (.ret none) sF ∧
      sF.locals 26 = some (.int IntTy.i32 (clipBits deg convex blocked).1) ∧
      sF.locals 15 = some (.int IntTy.i32 (clipBits deg convex blocked).2) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 25 (.f64 (dabsM raw)) }
  have hDabs0 : StepCall prog s (.call (some 25) 9 #[20]) .normal u1 := by
    simpa [u1] using tobj_dabs_call_summary s 25 20 raw h20 hro
  have hDabs : StepCall earFlatDecisionProg s (.call (some 25) 9 #[20]) .normal u1 := by
    change StepCall (prog ++ #[earFlatDecisionFunc]) s (.call (some 25) 9 #[20]) .normal u1
    exact stepCall_weaken_append (p := prog) (q := #[earFlatDecisionFunc]) hDabs0
  let u2 := { u1 with locals := u1.locals.upd 24 (.f64 (fmulBits wind raw)) }
  have hmul : StepCall earFlatDecisionProg u1 (.fbin 24 .mul .f64 21 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 raw) (v := .f64 (fmulBits wind raw))
    · simpa [u1, Locals.upd] using h21
    · simpa [u2, u1, Locals.upd] using h20
    · simp [Memory.evalFBin, fmulBits]
  let deg := if fle (dabsM raw) eps = true then 1 else 0
  let convex := if fgt' (fmulBits wind raw) eps = true then 1 else 0
  let u3 := { u2 with locals := u2.locals.upd 27 (.int IntTy.i32 deg) }
  have hle : StepCall earFlatDecisionProg u2 (.fbin 27 .le .f64 25 22) .normal u3 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (dabsM raw)) (vb := .f64 eps) (v := .int IntTy.i32 deg)
    · rfl
    · simpa [u3, u2, u1, Locals.upd] using h22
    · rfl
  let u4 := { u3 with locals := u3.locals.upd 28 (.int IntTy.i32 convex) }
  have hgt : StepCall earFlatDecisionProg u3 (.fbin 28 .gt .f64 24 22) .normal u4 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (fmulBits wind raw)) (vb := .f64 eps) (v := .int IntTy.i32 convex)
    · rfl
    · simpa [u4, u3, u2, u1, Locals.upd] using h22
    · rfl
  let u5 := { u4 with locals := u4.locals.upd 29 (.int IntTy.i32 1) }
  have hc29 : StepCall earFlatDecisionProg u4 (.const 29 (.int IntTy.i32 1)) .normal u5 :=
    StepCall.lift StepF.const
  let nb := 1 - blocked
  let u6 := { u5 with locals := u5.locals.upd 31 (.int IntTy.i32 nb) }
  have hsub : StepCall earFlatDecisionProg u5 (.bin 31 .sub (some IntTy.i32) 29 23) .normal u6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 1) (vb := .int IntTy.i32 blocked)
      (v := .int IntTy.i32 nb)
    · simp [u6, u5, Locals.upd]
    · simpa [u6, u5, u4, u3, u2, u1, Locals.upd] using h23
    · dsimp [nb]
      rcases hblocked with rfl | rfl <;>
        simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  let u7 := { u6 with locals := u6.locals.upd 32 (.int IntTy.i32 (Nat.land convex nb)) }
  have hband : StepCall earFlatDecisionProg u6 (.bin 32 .band (some IntTy.i32) 28 31) .normal u7 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 convex) (vb := .int IntTy.i32 nb)
      (v := .int IntTy.i32 (Nat.land convex nb))
    · rfl
    · rfl
    · simp [Memory.evalBin, IntTy.i32, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  let u8 := { u7 with locals := u7.locals.upd 26 (.int IntTy.i32 (clipBits deg convex blocked).1) }
  have hbor : StepCall earFlatDecisionProg u7 (.bin 26 .bor (some IntTy.i32) 27 32) .normal u8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 deg) (vb := .int IntTy.i32 (Nat.land convex nb))
      (v := .int IntTy.i32 (clipBits deg convex blocked).1)
    · rfl
    · simp [u8, u7, Locals.upd, clipBits, nb]
    · simp [Memory.evalBin, IntTy.i32, IntTy.inRange, IntTy.minVal, IntTy.maxVal, clipBits, nb]
  let u9 := { u8 with locals := u8.locals.upd 15 (.int IntTy.i32 deg) }
  have hmov : StepCall earFlatDecisionProg u8 (.mov 15 27) .normal u9 := by
    apply StepCall.lift
    apply StepF.mov
    rfl
  have hret : StepCall earFlatDecisionProg u9 (.ret none) (.ret none) u9 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earFlatDecisionProg s earFlatDecisionFunc 0 (.ret none) u9 := by
    unfold earFlatDecisionFunc
    exact BlockRunsCall.ret (RunsCall.step hDabs <| RunsCall.step hmul <|
      RunsCall.step hle <| RunsCall.step hgt <| RunsCall.step hc29 <|
      RunsCall.step hsub <| RunsCall.step hband <| RunsCall.step hbor <|
      RunsCall.step hmov (RunsCall.stop hret (by simp)))
  refine ⟨u9, hrun, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1]
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, hro]

end Obj.C0
