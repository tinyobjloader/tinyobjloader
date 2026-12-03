import Obj.C0.Generated
import Obj.CCall

/-!
# Raw FlatC refinement of `tobj_tess_align`
-/
namespace Obj.C0

open Obj.C0.Gen

def alignM (x a : Nat) : Nat :=
  let y := IntTy.wrap IntTy.u64 ((a : Int) - 1)
  let z := IntTy.wrap IntTy.u64 ((x : Int) + (y : Int))
  z &&& (IntTy.modulus IntTy.u64 - 1 - y)

def alignB : List Instr :=
  [.const 2 (.int IntTy.u64 1),
   .bin 3 .sub (some IntTy.u64) 1 2,
   .bin 4 .add (some IntTy.u64) 0 3,
   .un 5 .bnot IntTy.u64 3,
   .bin 6 .band (some IntTy.u64) 4 5,
   .ret (some 6)]

theorem alignB_eq : tobj_tess_align.block 0 = alignB := rfl

theorem tobj_tess_align_refines
    (s : State) (x a : Nat)
    (h0 : s.locals 0 = some (.int IntTy.u64 x))
    (h1 : s.locals 1 = some (.int IntTy.u64 a)) :
    ∃ sF, BlockRuns prog s tobj_tess_align 0
      (.ret (some (.int IntTy.u64 (alignM x a)))) sF ∧ sF.mem = s.mem := by
  let y := IntTy.wrap IntTy.u64 ((a : Int) - 1)
  let z := IntTy.wrap IntTy.u64 ((x : Int) + (y : Int))
  let w := IntTy.modulus IntTy.u64 - 1 - y
  let s1 : State := { s with locals := s.locals.upd 2 (.int IntTy.u64 1) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int IntTy.u64 y) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.int IntTy.u64 z) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u64 w) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u64 (z &&& w)) }
  have hc : StepF prog s (.const 2 (.int IntTy.u64 1)) .normal s1 := StepF.const
  have hsub : StepF prog s1 (.bin 3 .sub (some IntTy.u64) 1 2) .normal s2 := by
    apply StepF.bin (va := .int IntTy.u64 a) (vb := .int IntTy.u64 1) (v := .int IntTy.u64 y)
    · simp [s1, Locals.upd, h1]
    · simp [s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap, IntTy.modulus, y]
  have hadd : StepF prog s2 (.bin 4 .add (some IntTy.u64) 0 3) .normal s3 := by
    apply StepF.bin (va := .int IntTy.u64 x) (vb := .int IntTy.u64 y) (v := .int IntTy.u64 z)
    · simp [s2, s1, Locals.upd, h0]
    · simp [s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap, IntTy.modulus, z]
  have hbnot : StepF prog s3 (.un 5 .bnot IntTy.u64 3) .normal s4 := by
    apply StepF.un (va := .int IntTy.u64 y) (v := .int IntTy.u64 w)
    · simp [s3, s2, s1, Locals.upd]
    · simp [Memory.evalUn, IntTy.modulus, IntTy.u64, w]
  have hband : StepF prog s4 (.bin 6 .band (some IntTy.u64) 4 5) .normal s5 := by
    apply StepF.bin (va := .int IntTy.u64 z) (vb := .int IntTy.u64 w) (v := .int IntTy.u64 (z &&& w))
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u64]
  have hret : StepF prog s5 (.ret (some 6)) (.ret (some (.int IntTy.u64 (z &&& w)))) s5 := by
    apply StepF.retSome
    simp [s5, s4, s3, s2, s1, Locals.upd]
  have hrun : RunsF prog s alignB (.ret (some (.int IntTy.u64 (z &&& w)))) s5 := by
    unfold alignB
    exact RunsF.step hc (RunsF.step hsub (RunsF.step hadd
      (RunsF.step hbnot (RunsF.step hband (RunsF.stop hret (by simp))))))
  refine ⟨s5, BlockRuns.ret ?_, ?_⟩
  · simpa [alignB_eq, alignM, y, z, w] using hrun
  · simp [s5, s4, s3, s2, s1]


/-- A call-site summary for `tobj_tess_align`. -/
theorem tobj_tess_align_call_summary
    (s : State) (dst xreg areg : Reg) (x a : Nat)
    (hx : s.locals xreg = some (.int IntTy.u64 x))
    (ha : s.locals areg = some (.int IntTy.u64 a))
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 4 #[xreg, areg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.u64 (alignM x a)) } := by
  let vs : Array Val := #[.int IntTy.u64 x, .int IntTy.u64 a]
  let frame : State := ⟨frameLocals tobj_tess_align.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.int IntTy.u64 x) := by
    simp [frame, vs, frameLocals, tobj_tess_align, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have h1 : frame.locals 1 = some (.int IntTy.u64 a) := by
    simp [frame, vs, frameLocals, tobj_tess_align, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  obtain ⟨sF, hF, hmem⟩ := tobj_tess_align_refines frame x a h0 h1
  have hstep := StepCall.callSome (dst := dst) (f := 4) (args := #[xreg, areg])
    (vs := vs) (fn := tobj_tess_align) (v := .int IntTy.u64 (alignM x a))
    (s' := sF) (readArgs_pair hx ha) rfl rfl (BlockRuns.toCall hF)
  simpa [frame, hmem] using hstep

end Obj.C0
