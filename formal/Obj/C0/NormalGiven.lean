
import Obj.C0.ProjectPrefix
import Obj.C0.Generated

set_option linter.unusedSimpArgs false

/-!
# `NORMAL_GIVEN` branch of the projection normal selection
-/
namespace Obj.C0

open Obj.C0.Gen

open Obj.C0.Gen

def normalGivenFunc : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    #[
      .const 7 (.int IntTy.u32 4),
      .bin 8 .band (some IntTy.u32) 2 7,
      .branch 8 1 2
    ],
    #[
      .field 9 3 0,
      .load 4 .f32 9,
      .fcast 4 .f64 4,
      .field 9 3 4,
      .load 5 .f32 9,
      .fcast 5 .f64 5,
      .field 9 3 8,
      .load 6 .f32 9,
      .fcast 6 .f64 6,
      .jump 2
    ],
    #[
      .ret none
    ]
  ]

theorem normal_given_refines
    (s : State) (pb po flags : Nat) (gn : Nat) (P Q : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h2 : s.locals 2 = some (.int IntTy.u32 flags))
    (h3 : s.locals 3 = some (.ptr gn 0))  -- given_normal base (simplified)
    (hP : s.mem pb = some P)
    (hgn : s.mem gn = some Q)
    (hlenP : po + 12 ≤ P.length)
    (hlenQ : 12 ≤ Q.length)
    (hband : flags &&& 4 ≠ 0)
    (hro : s.ro = false) :
    let q0 := pf64 Q 0 0
    let q1 := pf64 Q 0 4
    let q2 := pf64 Q 0 8
    ∃ sF : State, BlockRunsCall prog s normalGivenFunc 0 (.ret none) sF ∧
      sF.locals 4 = some (.f64 q0) ∧
      sF.locals 5 = some (.f64 q1) ∧
      sF.locals 6 = some (.f64 q2) ∧
      sF.mem = s.mem := by
  dsimp only
  have hlen4 : 4 ≤ Q.length := by omega
  have hlen8 : 8 ≤ Q.length := by omega
  have hlen12 : 12 ≤ Q.length := hlenQ
  let u1 : State := { s with locals := s.locals.upd 7 (.int IntTy.u32 4) }
  let u2 : State := { u1 with locals := u1.locals.upd 8 (.int IntTy.u32 (flags &&& 4)) }
  let sA : State := { u2 with locals := u2.locals.upd 9 (.ptr gn 0) }
  let sB : State := { sA with locals := sA.locals.upd 4 (.f32 (pf32 Q 0 0)) }
  let sC : State := { sB with locals := sB.locals.upd 4 (.f64 (pf64 Q 0 0)) }
  let sD : State := { sC with locals := sC.locals.upd 9 (.ptr gn 4) }
  let sE : State := { sD with locals := sD.locals.upd 5 (.f32 (pf32 Q 0 4)) }
  let sF : State := { sE with locals := sE.locals.upd 5 (.f64 (pf64 Q 0 4)) }
  let sG : State := { sF with locals := sF.locals.upd 9 (.ptr gn 8) }
  let sH : State := { sG with locals := sG.locals.upd 6 (.f32 (pf32 Q 0 8)) }
  let sI : State := { sH with locals := sH.locals.upd 6 (.f64 (pf64 Q 0 8)) }
  have hc : StepCall prog s (.const 7 (.int IntTy.u32 4)) .normal u1 := StepCall.lift StepF.const
  have hb : StepCall prog u1 (.bin 8 .band (some IntTy.u32) 2 7) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 4)
      (v := .int IntTy.u32 (flags &&& 4))
    · simpa [u1, Locals.upd] using h2
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  have hbr : StepCall prog u2 (.branch 8 1 2) (.jump 1) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.u32 (flags &&& 4)) (b := true)
    · simp [u2, u1, Locals.upd]
    · simp [Memory.truthy, hband]
  have hf0 : StepCall prog u2 (.field 9 3 0) .normal sA := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr gn 0) (p' := .ptr gn 0)
    · simpa [u2, u1, Locals.upd] using h3
    · dsimp [sA, u2, u1]
      simp [Memory.ptrAddN, hgn, hlenQ]
  have hl0 : StepCall prog sA (.load 4 .f32 9) .normal sB := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr gn 0) (v := .f32 (pf32 Q 0 0))
    · simp [sB, sA, u2, u1, Locals.upd]
    · have hmemgn : sA.mem gn = some Q := by dsimp [sA, u2, u1]; exact hgn
      simp [Memory.load, readBytes, pf32, hmemgn, hlen4]
  have hc0 : StepCall prog sB (.fcast 4 .f64 4) .normal sC := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 Q 0 0)) (v := .f64 (pf64 Q 0 0))
    · simp [sC, sB, sA, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf1 : StepCall prog sC (.field 9 3 4) .normal sD := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr gn 0) (p' := .ptr gn 4)
    · simpa [sC, sB, sA, u2, u1, Locals.upd] using h3
    · simp [Memory.ptrAddN, hgn, hlenQ, sC, sB, sA, u2, u1]; omega
  have hl1 : StepCall prog sD (.load 5 .f32 9) .normal sE := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr gn 4) (v := .f32 (pf32 Q 0 4))
    · simp [sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [sD, sC, sB, sA, u2, u1, Memory.load, readBytes, pf32, hgn, hlen8]
  have hc1 : StepCall prog sE (.fcast 5 .f64 5) .normal sF := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 Q 0 4)) (v := .f64 (pf64 Q 0 4))
    · simp [sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf2 : StepCall prog sF (.field 9 3 8) .normal sG := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr gn 0) (p' := .ptr gn 8)
    · simpa [sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd] using h3
    · simp [Memory.ptrAddN, hgn, hlen8, sG, sF, sE, sD, sC, sB, sA, u2, u1]
  have hl2 : StepCall prog sG (.load 6 .f32 9) .normal sH := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr gn 8) (v := .f32 (pf32 Q 0 8))
    · simp [sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [sG, sF, sE, sD, sC, sB, sA, u2, u1, Memory.load, readBytes, pf32, hgn, hlen12]
  have hc2 : StepCall prog sH (.fcast 6 .f64 6) .normal sI := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 Q 0 8)) (v := .f64 (pf64 Q 0 8))
    · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hjmp : StepCall prog sI (.jump 2) (.jump 2) sI := StepCall.lift (StepF.jump (target := 2))
  have hrun0 : RunsCall prog s (normalGivenFunc.block 0) (.jump 1) u2 := by
    unfold normalGivenFunc
    exact RunsCall.step hc (RunsCall.step hb (RunsCall.stop hbr (by simp)))
  have hrun1 : RunsCall prog u2 (normalGivenFunc.block 1) (.jump 2) sI := by
    unfold normalGivenFunc
    exact RunsCall.step hf0 (RunsCall.step hl0 (RunsCall.step hc0
      (RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.step hc1
      (RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc2
      (RunsCall.stop hjmp (by simp))))))))))
  refine ⟨sI, BlockRunsCall.jump (s := s) (l := 0) (l' := 1) (s' := u2)
    (by simpa [normalGivenFunc] using hrun0)
    (BlockRunsCall.jump (s := u2) (l := 1) (l' := 2) (s' := sI)
      (by simpa [normalGivenFunc] using hrun1)
      (BlockRunsCall.ret (s := sI) (l := 2)
        (RunsCall.stop (StepCall.lift StepF.retNone) (by simp)))), ?_, ?_, ?_, ?_⟩
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1]

end Obj.C0
