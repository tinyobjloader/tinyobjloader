import Obj.C0.Dabs

/-!
# Raw FlatC refinement of `tobj_is_finite`

`x == x && tobj_dabs(x) < 1e308`, with the dabs call and the float
comparison/branch structure.
-/
namespace Obj.C0

open Obj.C0.Gen

def finBits : Nat := 9214871658872686752

def finB (x : Nat) : Bool :=
  (Memory.f64Of x == Memory.f64Of x) &&
    Float.lt (Memory.f64Of (dabsM x)) (Memory.f64Of finBits)

def finVal (x : Nat) : Val := .int IntTy.i32 (if finB x then 1 else 0)

def finB0 : List Instr :=
  [.fbin 1 .eq .f64 0 0,
   .branch 1 1 3]

def finB1 : List Instr :=
  [.call (some 2) 9 #[0],
   .const 3 (.f64 finBits),
   .fbin 4 .lt .f64 2 3,
   .branch 4 2 3]

theorem finB0_eq : tobj_is_finite.block 0 = finB0 := rfl
theorem finB1_eq : tobj_is_finite.block 1 = finB1 := rfl

theorem tobj_is_finite_refines
    (s : State) (x : Nat)
    (h0 : s.locals 0 = some (.f64 x))
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s tobj_is_finite 0 (.ret (some (finVal x))) sF ∧
      sF.mem = s.mem := by
  by_cases heq : (Memory.f64Of x == Memory.f64Of x)
  · by_cases hlt : Float.lt (Memory.f64Of (dabsM x)) (Memory.f64Of finBits)
    · let s1 : State := { s with locals := s.locals.upd 1 (.int IntTy.i32 1) }
      let s2 : State := { s1 with locals := s1.locals.upd 2 (.f64 (dabsM x)) }
      let s3 : State := { s2 with locals := s2.locals.upd 3 (.f64 finBits) }
      let s4 : State := { s3 with locals := s3.locals.upd 4 (.int IntTy.i32 1) }
      let s5 : State := { s4 with locals := s4.locals.upd 5 (.int IntTy.i32 1) }
      have heqstep : StepF prog s (.fbin 1 .eq .f64 0 0) .normal s1 := by
        apply StepF.fbin (va := .f64 x) (vb := .f64 x) (v := .int IntTy.i32 1)
        · simp [h0]
        · simp [h0]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, heq]
      have hbr0 : StepF prog s1 (.branch 1 1 3) (.jump 1) s1 := by
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [s1, Locals.upd]
        · simp [Memory.truthy]
      have hcall : StepCall prog s1 (.call (some 2) 9 #[0]) .normal s2 := by
        simpa [s2] using tobj_dabs_call_summary s1 2 0 x
          (by simp [s1, Locals.upd, h0]) (by simp [s1, hro])
      have hc : StepCall prog s2 (.const 3 (.f64 finBits)) .normal s3 :=
        StepCall.lift StepF.const
      have hltstep : StepCall prog s3 (.fbin 4 .lt .f64 2 3) .normal s4 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 (dabsM x)) (vb := .f64 finBits)
          (v := .int IntTy.i32 1)
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
      have hbr1 : StepCall prog s4 (.branch 4 2 3) (.jump 2) s4 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [s4, s3, s2, s1, Locals.upd]
        · simp [Memory.truthy]
      have hc5 : StepCall prog s4 (.const 5 (.int IntTy.i32 1)) .normal s5 :=
        StepCall.lift StepF.const
      have hret : StepCall prog s5 (.ret (some 5)) (.ret (some (finVal x))) s5 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [s5, s4, s3, s2, s1, Locals.upd, finVal, finB, heq, hlt]
      have hrun0 : RunsF prog s finB0 (.jump 1) s1 := by
        unfold finB0
        exact RunsF.step heqstep (RunsF.stop hbr0 (by simp))
      have hrun1 : RunsCall prog s1 finB1 (.jump 2) s4 := by
        unfold finB1
        exact RunsCall.step hcall (RunsCall.step hc (RunsCall.step hltstep
          (RunsCall.stop hbr1 (by simp))))
      have hrun2 : RunsCall prog s4 (tobj_is_finite.block 2)
          (.ret (some (finVal x))) s5 := by
        simp [tobj_is_finite, Func.block]
        exact RunsCall.step hc5 (RunsCall.stop hret (by simp))
      refine ⟨s5, BlockRunsCall.jump (s := s) (l := 0) (l' := 1) (s' := s1) ?_
        (BlockRunsCall.jump (s := s1) (l := 1) (l' := 2) (s' := s4) ?_
          (BlockRunsCall.ret (s := s4) (l := 2) hrun2)), ?_⟩
      · simpa [finB0_eq] using RunsF.toRunsCall hrun0
      · simpa [finB1_eq] using hrun1
      · simp [s5, s4, s3, s2, s1]
    · let s1 : State := { s with locals := s.locals.upd 1 (.int IntTy.i32 1) }
      let s2 : State := { s1 with locals := s1.locals.upd 2 (.f64 (dabsM x)) }
      let s3 : State := { s2 with locals := s2.locals.upd 3 (.f64 finBits) }
      let s4 : State := { s3 with locals := s3.locals.upd 4 (.int IntTy.i32 0) }
      let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.i32 0) }
      have heqstep : StepF prog s (.fbin 1 .eq .f64 0 0) .normal s1 := by
        apply StepF.fbin (va := .f64 x) (vb := .f64 x) (v := .int IntTy.i32 1)
        · simp [h0]
        · simp [h0]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, heq]
      have hbr0 : StepF prog s1 (.branch 1 1 3) (.jump 1) s1 := by
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [s1, Locals.upd]
        · simp [Memory.truthy]
      have hcall : StepCall prog s1 (.call (some 2) 9 #[0]) .normal s2 := by
        simpa [s2] using tobj_dabs_call_summary s1 2 0 x
          (by simp [s1, Locals.upd, h0]) (by simp [s1, hro])
      have hc : StepCall prog s2 (.const 3 (.f64 finBits)) .normal s3 :=
        StepCall.lift StepF.const
      have hltstep : StepCall prog s3 (.fbin 4 .lt .f64 2 3) .normal s4 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 (dabsM x)) (vb := .f64 finBits)
          (v := .int IntTy.i32 0)
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
      have hbr1 : StepCall prog s4 (.branch 4 2 3) (.jump 3) s4 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [s4, s3, s2, s1, Locals.upd]
        · simp [Memory.truthy]
      have hc6 : StepCall prog s4 (.const 6 (.int IntTy.i32 0)) .normal s5 :=
        StepCall.lift StepF.const
      have hret : StepCall prog s5 (.ret (some 6)) (.ret (some (finVal x))) s5 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [s5, s4, s3, s2, s1, Locals.upd, finVal, finB, heq, hlt]
      have hrun0 : RunsF prog s finB0 (.jump 1) s1 := by
        unfold finB0
        exact RunsF.step heqstep (RunsF.stop hbr0 (by simp))
      have hrun1 : RunsCall prog s1 finB1 (.jump 3) s4 := by
        unfold finB1
        exact RunsCall.step hcall (RunsCall.step hc (RunsCall.step hltstep
          (RunsCall.stop hbr1 (by simp))))
      have hrun3 : RunsCall prog s4 (tobj_is_finite.block 3)
          (.ret (some (finVal x))) s5 := by
        simp [tobj_is_finite, Func.block]
        exact RunsCall.step hc6 (RunsCall.stop hret (by simp))
      refine ⟨s5, BlockRunsCall.jump (s := s) (l := 0) (l' := 1) (s' := s1) ?_
        (BlockRunsCall.jump (s := s1) (l := 1) (l' := 3) (s' := s4) ?_
          (BlockRunsCall.ret (s := s4) (l := 3) hrun3)), ?_⟩
      · simpa [finB0_eq] using RunsF.toRunsCall hrun0
      · simpa [finB1_eq] using hrun1
      · simp [s5, s4, s3, s2, s1]
  · let s1 : State := { s with locals := s.locals.upd 1 (.int IntTy.i32 0) }
    let s2 : State := { s1 with locals := s1.locals.upd 6 (.int IntTy.i32 0) }
    have heqstep : StepF prog s (.fbin 1 .eq .f64 0 0) .normal s1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 x) (v := .int IntTy.i32 0)
      · simp [h0]
      · simp [h0]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, heq]
    have hbr0 : StepF prog s1 (.branch 1 1 3) (.jump 3) s1 := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [s1, Locals.upd]
      · simp [Memory.truthy]
    have hc6 : StepCall prog s1 (.const 6 (.int IntTy.i32 0)) .normal s2 :=
      StepCall.lift StepF.const
    have hret : StepCall prog s2 (.ret (some 6)) (.ret (some (finVal x))) s2 := by
      apply StepCall.lift
      apply StepF.retSome
      simp [s2, s1, Locals.upd, finVal, finB, heq]
    have hrun0 : RunsF prog s finB0 (.jump 3) s1 := by
      unfold finB0
      exact RunsF.step heqstep (RunsF.stop hbr0 (by simp))
    have hrun3 : RunsCall prog s1 (tobj_is_finite.block 3)
        (.ret (some (finVal x))) s2 := by
      simp [tobj_is_finite, Func.block]
      exact RunsCall.step hc6 (RunsCall.stop hret (by simp))
    refine ⟨s2, BlockRunsCall.jump (s := s) (l := 0) (l' := 3) (s' := s1) ?_
      (BlockRunsCall.ret (s := s1) (l := 3) hrun3), ?_⟩
    · simpa [finB0_eq] using RunsF.toRunsCall hrun0
    · simp [s2, s1]


theorem tobj_is_finite_call_summary
    (s : State) (dst src : Reg) (x : Nat)
    (hx : s.locals src = some (.f64 x))
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 10 #[src]) .normal
      { s with locals := s.locals.upd dst (finVal x) } := by
  let vs : Array Val := #[.f64 x]
  let frame : State := ⟨frameLocals tobj_is_finite.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 x) := by
    simp [frame, vs, frameLocals, tobj_is_finite, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  obtain ⟨sF, hF, hmem⟩ := tobj_is_finite_refines frame x h0 (by simp [frame, hro])
  have hstep := StepCall.callSome (dst := dst) (f := 10) (args := #[src])
    (vs := vs) (fn := tobj_is_finite) (v := finVal x)
    (s' := sF) (readArgs_one hx) rfl rfl hF
  simpa [frame, hmem] using hstep

end Obj.C0
