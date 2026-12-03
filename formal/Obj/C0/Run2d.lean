import Obj.C0.PolyCore4Proof

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d fan step

`tobj_tess_run2d` takes a fan fast path for convex rings:
`for (k = 1; k + 1 < n; k++) emit(out, &k, 0, k, k+1)`.
This slice proves one iteration of that loop: emit `(0, k, k+1)` through the
generated `tobj_tess_emit` function, then advance `k` by one. Taking the fan
path (rather than the general ear-clipping loop) is an explicit assumption.
-/

def fanStepInit : List Instr :=
  [.const 20 (.int IntTy.u32 0),
   .mov 21 12,
   .const 22 (.int IntTy.u32 1),
   .bin 23 .add (some IntTy.u32) 12 22,
   .jump 1]

def fanStepBody : List Instr :=
  [.call none 8 #[0, 1, 20, 21, 23], .jump 2]

def fanStepTail : List Instr :=
  [.const 24 (.int IntTy.u32 1),
   .bin 12 .add (some IntTy.u32) 12 24,
   .ret none]

def fanStepFunc : Func where
  params := #[0, 1, 12]
  entry := 0
  blocks := #[
    fanStepInit.toArray,
    fanStepBody.toArray,
    fanStepTail.toArray
  ]

theorem fanStepFunc_eq0 : fanStepFunc.block 0 = fanStepInit := rfl
theorem fanStepFunc_eq1 : fanStepFunc.block 1 = fanStepBody := rfl
theorem fanStepFunc_eq2 : fanStepFunc.block 2 = fanStepTail := rfl

theorem fan_step_refines
    (s : State) (ob oo kb ko k : Nat) (O K : Block)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hk32 : k < 2 ^ 32) (hk1_32 : k + 1 < 2 ^ 32)
    (hne : ob ≠ kb)
    (hro : s.ro = false) :
    let k1 := emitKN k
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 k)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 k1)
    let K1 := splice K ko (encodeLE 4 k1)
    ∃ sF, BlockRunsCall prog s fanStepFunc 0 (.ret none) sF ∧
      sF.mem ob = some O3 ∧
      sF.mem kb = some K1 ∧
      sF.locals 12 = some (.int IntTy.u32 k1) ∧
      (∀ x, x ≠ ob → x ≠ kb → sF.mem x = s.mem x) := by
  dsimp only
  let k1 := emitKN k
  -- block 0
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 0) }
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.u32 k) }
  let u3 := { u2 with locals := u2.locals.upd 22 (.int IntTy.u32 1) }
  let u4 := { u3 with locals := u3.locals.upd 23 (.int IntTy.u32 (k + 1)) }
  have hc20 : StepCall prog s (.const 20 (.int IntTy.u32 0)) .normal u1 :=
    StepCall.lift StepF.const
  have hmov21 : StepCall prog u1 (.mov 21 12) .normal u2 := by
    apply StepCall.lift
    apply StepF.mov
    simpa [u2, u1, Locals.upd] using h12
  have hc22 : StepCall prog u2 (.const 22 (.int IntTy.u32 1)) .normal u3 :=
    StepCall.lift StepF.const
  have hadd23 : StepCall prog u3 (.bin 23 .add (some IntTy.u32) 12 22) .normal u4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (k + 1))
    · simpa [u4, u3, u2, u1, Locals.upd] using h12
    · simp [u4, u3, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
      simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using
        wrap_u32_succ k hk1_32
  have hk1eq : k1 = k + 1 := by
    simpa [k1, emitKN, IntTy.wrap, IntTy.modulus, IntTy.u32] using
      wrap_u32_succ k hk1_32
  -- block 1: emit
  obtain ⟨v1, hcall, hO3, hK1, hloc1, hro1, hother1⟩ :=
    emit_call_summary_regs u4 ob oo kb ko 0 k (k + 1) k O K 20 21 23
      (by simp [u4, u3, u2, u1, Locals.upd, h0])
      (by simp [u4, u3, u2, u1, Locals.upd, h1])
      (by simp [u4, u3, u2, u1, Locals.upd])
      (by simp [u4, u3, u2, u1, Locals.upd])
      (by simp [u4, u3, u2, u1, Locals.upd])
      (by simp [u4, u3, u2, u1, hO])
      (by simp [u4, u3, u2, u1, hK])
      (by simpa [u4, u3, u2, u1] using hload)
      hb0 hb1 hb2 hbk hne (by simp [u4, u3, u2, u1, hro])
  have hb1run : RunsCall prog u4 (fanStepFunc.block 1) (.jump 2) v1 := by
    rw [fanStepFunc_eq1]
    unfold fanStepBody
    have hj : StepCall prog v1 (.jump 2) (.jump 2) v1 :=
      StepCall.lift (StepF.jump (target := 2))
    exact RunsCall.step hcall (RunsCall.stop hj (by simp))
  -- block 2: k++
  let v2 := { v1 with locals := v1.locals.upd 24 (.int IntTy.u32 1) }
  let v3 := { v2 with locals := v2.locals.upd 12 (.int IntTy.u32 (k + 1)) }
  have hc24 : StepCall prog v1 (.const 24 (.int IntTy.u32 1)) .normal v2 :=
    StepCall.lift StepF.const
  have haddK : StepCall prog v2 (.bin 12 .add (some IntTy.u32) 12 24) .normal v3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (k + 1))
    · change v1.locals 12 = some (.int IntTy.u32 k)
      rw [hloc1]
      simpa [u4, u3, u2, u1, Locals.upd] using h12
    · simp [v3, v2, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
      simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using
        wrap_u32_succ k hk1_32
  have hret : StepCall prog v3 (.ret none) (.ret none) v3 := StepCall.lift StepF.retNone
  have hb2run : RunsCall prog v1 (fanStepFunc.block 2) (.ret none) v3 := by
    rw [fanStepFunc_eq2]
    unfold fanStepTail
    exact RunsCall.step hc24 (RunsCall.step haddK (RunsCall.stop hret (by simp)))
  refine ⟨v3, BlockRunsCall.jump ?_ (BlockRunsCall.jump hb1run
    (BlockRunsCall.ret hb2run)), ?_, ?_, ?_, ?_⟩
  · rw [fanStepFunc_eq0]
    unfold fanStepInit
    exact RunsCall.step hc20 (RunsCall.step hmov21 (RunsCall.step hc22
      (RunsCall.step hadd23 (RunsCall.stop
        (StepCall.lift (StepF.jump (target := 1))) (by simp)))))
  · have hv3v1 : v3.mem ob = v1.mem ob := by simp [v3, v2]
    rw [hv3v1]
    simpa [k1, hk1eq] using hO3
  · have hv3v1 : v3.mem kb = v1.mem kb := by simp [v3, v2]
    rw [hv3v1]
    simpa [k1, hk1eq] using hK1
  · simp [v3, v2, Locals.upd, k1, hk1eq]
  · intro x hxob hxkb
    have hv3v1 : v3.mem x = v1.mem x := by simp [v3, v2]
    rw [hv3v1]
    exact hother1 x hxob hxkb

end Obj.C0
