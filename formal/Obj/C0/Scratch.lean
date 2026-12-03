import Obj.C0.Align

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Raw FlatC refinement of `tobj_tess_scratch_size`

The generated function is one basic block with five direct calls to
`tobj_tess_align`.  This proof composes the call summaries with the surrounding
64-bit arithmetic, so it exercises both call lowering and aligned-size
arithmetic.
-/
namespace Obj.C0

open Obj.C0.Gen

/-- Exact 64-bit target of `tobj_tess_scratch_size`. -/
def scratchM (n : Nat) : Nat :=
  let sn := IntTy.wrap IntTy.u64 (n : Int)
  let base := alignM 32 16
  let a := alignM (IntTy.wrap IntTy.u64 ((sn : Int) * 16)) 16
  let b0 := IntTy.wrap IntTy.u64 ((sn : Int) * 4)
  let b := alignM b0 16
  let c := alignM b0 16
  let e := IntTy.wrap IntTy.u64 ((sn : Int) + 7)
  let q := IntTy.wrap IntTy.u64 ((e : Int) / 8)
  let d := alignM q 16
  let t1 := IntTy.wrap IntTy.u64 ((base : Int) + (a : Int))
  let t2 := IntTy.wrap IntTy.u64 ((t1 : Int) + (b : Int))
  let t3 := IntTy.wrap IntTy.u64 ((t2 : Int) + (c : Int))
  IntTy.wrap IntTy.u64 ((t3 : Int) + (d : Int))

def scratchB : List Instr :=
  [.cast 1 IntTy.u64 0,
   .const 2 (.int IntTy.u64 32),
   .const 3 (.int IntTy.u64 16),
   .call (some 4) 4 #[2, 3],
   .const 5 (.int IntTy.u64 16),
   .bin 6 .mul (some IntTy.u64) 1 5,
   .const 7 (.int IntTy.u64 16),
   .call (some 8) 4 #[6, 7],
   .const 9 (.int IntTy.u64 4),
   .bin 10 .mul (some IntTy.u64) 1 9,
   .const 11 (.int IntTy.u64 16),
   .call (some 12) 4 #[10, 11],
   .call (some 13) 4 #[10, 11],
   .const 14 (.int IntTy.u64 7),
   .bin 15 .add (some IntTy.u64) 1 14,
   .const 16 (.int IntTy.u64 8),
   .bin 17 .div (some IntTy.u64) 15 16,
   .const 18 (.int IntTy.u64 16),
   .call (some 19) 4 #[17, 18],
   .bin 20 .add (some IntTy.u64) 4 8,
   .bin 21 .add (some IntTy.u64) 20 12,
   .bin 22 .add (some IntTy.u64) 21 13,
   .bin 23 .add (some IntTy.u64) 22 19,
   .ret (some 23)]

theorem scratchB_eq : tobj_tess_scratch_size.block 0 = scratchB := rfl

@[simp] theorem scratchM_zero : scratchM 0 = 32 := by decide
@[simp] theorem scratchM_one : scratchM 1 = 96 := by decide
@[simp] theorem scratchM_four : scratchM 4 = 144 := by decide

theorem tobj_tess_scratch_size_refines
    (s : State) (n : Nat)
    (h0 : s.locals 0 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s tobj_tess_scratch_size 0
      (.ret (some (.int IntTy.u64 (scratchM n)))) sF ∧ sF.mem = s.mem := by
  let sn := IntTy.wrap IntTy.u64 (n : Int)
  let base := alignM 32 16
  let a := alignM (IntTy.wrap IntTy.u64 ((sn : Int) * 16)) 16
  let b0 := IntTy.wrap IntTy.u64 ((sn : Int) * 4)
  let b := alignM b0 16
  let c := alignM b0 16
  let e := IntTy.wrap IntTy.u64 ((sn : Int) + 7)
  let q := IntTy.wrap IntTy.u64 ((e : Int) / 8)
  let d := alignM q 16
  let t1 := IntTy.wrap IntTy.u64 ((base : Int) + (a : Int))
  let t2 := IntTy.wrap IntTy.u64 ((t1 : Int) + (b : Int))
  let t3 := IntTy.wrap IntTy.u64 ((t2 : Int) + (c : Int))
  let res := IntTy.wrap IntTy.u64 ((t3 : Int) + (d : Int))
  let s1 : State := { s with locals := s.locals.upd 1 (.int IntTy.u64 sn) }
  let s2 : State := { s1 with locals := s1.locals.upd 2 (.int IntTy.u64 32) }
  let s3 : State := { s2 with locals := s2.locals.upd 3 (.int IntTy.u64 16) }
  let s4 : State := { s3 with locals := s3.locals.upd 4 (.int IntTy.u64 base) }
  let s5 : State := { s4 with locals := s4.locals.upd 5 (.int IntTy.u64 16) }
  let s6 : State := { s5 with locals := s5.locals.upd 6 (.int IntTy.u64 (IntTy.wrap IntTy.u64 ((sn : Int) * 16))) }
  let s7 : State := { s6 with locals := s6.locals.upd 7 (.int IntTy.u64 16) }
  let s8 : State := { s7 with locals := s7.locals.upd 8 (.int IntTy.u64 a) }
  let s9 : State := { s8 with locals := s8.locals.upd 9 (.int IntTy.u64 4) }
  let s10 : State := { s9 with locals := s9.locals.upd 10 (.int IntTy.u64 b0) }
  let s11 : State := { s10 with locals := s10.locals.upd 11 (.int IntTy.u64 16) }
  let s12 : State := { s11 with locals := s11.locals.upd 12 (.int IntTy.u64 b) }
  let s13 : State := { s12 with locals := s12.locals.upd 13 (.int IntTy.u64 c) }
  let s14 : State := { s13 with locals := s13.locals.upd 14 (.int IntTy.u64 7) }
  let s15 : State := { s14 with locals := s14.locals.upd 15 (.int IntTy.u64 e) }
  let s16 : State := { s15 with locals := s15.locals.upd 16 (.int IntTy.u64 8) }
  let s17 : State := { s16 with locals := s16.locals.upd 17 (.int IntTy.u64 q) }
  let s18 : State := { s17 with locals := s17.locals.upd 18 (.int IntTy.u64 16) }
  let s19 : State := { s18 with locals := s18.locals.upd 19 (.int IntTy.u64 d) }
  let s20 : State := { s19 with locals := s19.locals.upd 20 (.int IntTy.u64 t1) }
  let s21 : State := { s20 with locals := s20.locals.upd 21 (.int IntTy.u64 t2) }
  let s22 : State := { s21 with locals := s21.locals.upd 22 (.int IntTy.u64 t3) }
  let s23 : State := { s22 with locals := s22.locals.upd 23 (.int IntTy.u64 res) }
  have hro1 : s1.ro = false := by simp [s1, hro]
  have hcast : StepCall prog s (.cast 1 IntTy.u64 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.u32 n) (v := .int IntTy.u64 sn)
    · exact h0
    · rfl
  have h2 : StepCall prog s1 (.const 2 (.int IntTy.u64 32)) .normal s2 :=
    StepCall.lift StepF.const
  have h3 : StepCall prog s2 (.const 3 (.int IntTy.u64 16)) .normal s3 :=
    StepCall.lift StepF.const
  have hcall4 : StepCall prog s3 (.call (some 4) 4 #[2, 3]) .normal s4 := by
    simpa [s4] using tobj_tess_align_call_summary s3 4 2 3 32 16
      (by simp [s3, s2, s1, Locals.upd]) (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, hro])
  have h5 : StepCall prog s4 (.const 5 (.int IntTy.u64 16)) .normal s5 :=
    StepCall.lift StepF.const
  have hmul6 : StepCall prog s5 (.bin 6 .mul (some IntTy.u64) 1 5) .normal s6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 sn) (vb := .int IntTy.u64 16)
      (v := .int IntTy.u64 (IntTy.wrap IntTy.u64 ((sn : Int) * 16)))
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, sn]
  have h7 : StepCall prog s6 (.const 7 (.int IntTy.u64 16)) .normal s7 :=
    StepCall.lift StepF.const
  have hcall8 : StepCall prog s7 (.call (some 8) 4 #[6, 7]) .normal s8 := by
    simpa [s8, a] using tobj_tess_align_call_summary s7 8 6 7
      (IntTy.wrap IntTy.u64 ((sn : Int) * 16)) 16
      (by simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s7, s6, s5, s4, s3, s2, s1, hro])
  have h9 : StepCall prog s8 (.const 9 (.int IntTy.u64 4)) .normal s9 :=
    StepCall.lift StepF.const
  have hmul10 : StepCall prog s9 (.bin 10 .mul (some IntTy.u64) 1 9) .normal s10 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 sn) (vb := .int IntTy.u64 4)
      (v := .int IntTy.u64 b0)
    · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, b0, sn]
  have h11 : StepCall prog s10 (.const 11 (.int IntTy.u64 16)) .normal s11 :=
    StepCall.lift StepF.const
  have hcall12 : StepCall prog s11 (.call (some 12) 4 #[10, 11]) .normal s12 := by
    simpa [s12, b] using tobj_tess_align_call_summary s11 12 10 11 b0 16
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro])
  have hcall13 : StepCall prog s12 (.call (some 13) 4 #[10, 11]) .normal s13 := by
    simpa [s13, c] using tobj_tess_align_call_summary s12 13 10 11 b0 16
      (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro])
  have h14 : StepCall prog s13 (.const 14 (.int IntTy.u64 7)) .normal s14 :=
    StepCall.lift StepF.const
  have hadd15 : StepCall prog s14 (.bin 15 .add (some IntTy.u64) 1 14) .normal s15 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 sn) (vb := .int IntTy.u64 7)
      (v := .int IntTy.u64 e)
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, e, sn]
  have h16 : StepCall prog s15 (.const 16 (.int IntTy.u64 8)) .normal s16 :=
    StepCall.lift StepF.const
  have hdiv17 : StepCall prog s16 (.bin 17 .div (some IntTy.u64) 15 16) .normal s17 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 e) (vb := .int IntTy.u64 8)
      (v := .int IntTy.u64 q)
    · simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, q, e, sn]
  have h18 : StepCall prog s17 (.const 18 (.int IntTy.u64 16)) .normal s18 :=
    StepCall.lift StepF.const
  have hcall19 : StepCall prog s18 (.call (some 19) 4 #[17, 18]) .normal s19 := by
    simpa [s19, d] using tobj_tess_align_call_summary s18 19 17 18 q 16
      (by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro])
  have hadd20 : StepCall prog s19 (.bin 20 .add (some IntTy.u64) 4 8) .normal s20 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 base) (vb := .int IntTy.u64 a)
      (v := .int IntTy.u64 t1)
    · simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, t1, base, a]
  have hadd21 : StepCall prog s20 (.bin 21 .add (some IntTy.u64) 20 12) .normal s21 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 t1) (vb := .int IntTy.u64 b)
      (v := .int IntTy.u64 t2)
    · simp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, t2, t1, b]
  have hadd22 : StepCall prog s21 (.bin 22 .add (some IntTy.u64) 21 13) .normal s22 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 t2) (vb := .int IntTy.u64 c)
      (v := .int IntTy.u64 t3)
    · simp [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, t3, t2, c]
  have hadd23 : StepCall prog s22 (.bin 23 .add (some IntTy.u64) 22 19) .normal s23 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 t3) (vb := .int IntTy.u64 d)
      (v := .int IntTy.u64 res)
    · simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, res, t3, d]
  have hret : StepCall prog s23 (.ret (some 23)) (.ret (some (.int IntTy.u64 res))) s23 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  have hrun : RunsCall prog s scratchB (.ret (some (.int IntTy.u64 res))) s23 := by
    unfold scratchB
    exact RunsCall.step hcast (RunsCall.step h2 (RunsCall.step h3
      (RunsCall.step hcall4 (RunsCall.step h5 (RunsCall.step hmul6
      (RunsCall.step h7 (RunsCall.step hcall8 (RunsCall.step h9
      (RunsCall.step hmul10 (RunsCall.step h11 (RunsCall.step hcall12
      (RunsCall.step hcall13 (RunsCall.step h14 (RunsCall.step hadd15
      (RunsCall.step h16 (RunsCall.step hdiv17 (RunsCall.step h18
      (RunsCall.step hcall19 (RunsCall.step hadd20 (RunsCall.step hadd21
      (RunsCall.step hadd22 (RunsCall.step hadd23
      (RunsCall.stop hret (by simp))))))))))))))))))))))))
  refine ⟨s23, BlockRunsCall.ret ?_, ?_⟩
  · simpa [scratchB_eq, scratchM, sn, base, a, b0, b, c, e, q, d, t1, t2, t3, res]
      using hrun
  · simp [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9,
      s8, s7, s6, s5, s4, s3, s2, s1]

/-- A call-site summary for `tobj_tess_scratch_size`. -/
theorem tobj_tess_scratch_size_call_summary
    (s : State) (dst areg : Reg) (n : Nat)
    (hn : s.locals areg = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 5 #[areg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.u64 (scratchM n)) } := by
  let vs : Array Val := #[.int IntTy.u32 n]
  let frame : State := ⟨frameLocals tobj_tess_scratch_size.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.int IntTy.u32 n) := by
    simp [frame, vs, frameLocals, tobj_tess_scratch_size,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hF, hmem⟩ := tobj_tess_scratch_size_refines frame n h0 hn32 (by simp [frame, hro])
  have hstep := StepCall.callSome (dst := dst) (f := 5) (args := #[areg])
    (vs := vs) (fn := tobj_tess_scratch_size) (v := .int IntTy.u64 (scratchM n))
    (s' := sF) (readArgs_one hn) rfl rfl hF
  simpa [frame, hmem] using hstep

end Obj.C0
