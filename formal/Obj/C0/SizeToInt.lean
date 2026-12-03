import Obj.C0.Generated

/-!
# Raw FlatC refinement of `tobj_size_to_int`

The generated function branches on `v > INT_MAX`, returning `INT_MAX` or the
i32 cast of `v`.
-/
namespace Obj.C0

open Obj.C0.Gen

def sizeB0 : List Instr :=
  [.const 1 (.int IntTy.u64 2147483647),
   .bin 2 .gt (some IntTy.u64) 0 1,
   .branch 2 1 2]

def sizeB1 : List Instr := [.const 3 (.int IntTy.i32 2147483647), .ret (some 3)]

def sizeB2 : List Instr := [.cast 4 IntTy.i32 0, .ret (some 4)]

theorem sizeB0_eq : tobj_size_to_int.block 0 = sizeB0 := rfl
theorem sizeB1_eq : tobj_size_to_int.block 1 = sizeB1 := rfl
theorem sizeB2_eq : tobj_size_to_int.block 2 = sizeB2 := rfl

theorem tobj_size_to_int_refines
    (s : State) (v : Nat) (h0 : s.locals 0 = some (.int IntTy.u64 v)) :
    ∃ sF, BlockRuns prog s tobj_size_to_int 0
      (.ret (some (.int IntTy.i32 (if 2147483647 < v then 2147483647 else IntTy.wrap IntTy.i32 (v : Int))))) sF := by
  let vmax : Val := .int IntTy.u64 2147483647
  let s1 : State := { s with locals := s.locals.upd 1 vmax }
  let cond : Val := .int IntTy.i32 (if 2147483647 < v then 1 else 0)
  let s2 : State := { s1 with locals := s1.locals.upd 2 cond }
  have hconst : StepF prog s (.const 1 vmax) .normal s1 := StepF.const
  have hbin : StepF prog s1 (.bin 2 .gt (some IntTy.u64) 0 1) .normal s2 := by
    apply StepF.bin (va := .int IntTy.u64 v) (vb := vmax) (v := cond)
    · simp [s1, Locals.upd, h0]
    · simp [s1, Locals.upd, vmax]
    · by_cases hgt : 2147483647 < v <;>
        simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u64, cond, vmax, hgt] <;>
        omega
  have hbranch : StepF prog s2 (.branch 2 1 2)
      (.jump (if decide (2147483647 < v) = true then 1 else 2)) s2 := by
    apply StepF.branch (v := cond) (b := decide (2147483647 < v))
    · simp [s2, s1, Locals.upd, cond]
    · by_cases hgt : 2147483647 < v <;>
        simp [Memory.truthy, Memory.boolVal, cond, hgt]
  have hruns0 : RunsF prog s sizeB0
      (.jump (if decide (2147483647 < v) = true then 1 else 2)) s2 := by
    unfold sizeB0
    exact RunsF.step hconst (RunsF.step hbin (RunsF.stop hbranch (by simp)))
  by_cases hgt : 2147483647 < v
  · let s3 : State := { s2 with locals := s2.locals.upd 3 (.int IntTy.i32 2147483647) }
    refine ⟨s3, BlockRuns.jump (l' := 1) (s' := s2) (s'' := s3)
      (o := .ret (some (.int IntTy.i32 (if 2147483647 < v then 2147483647 else IntTy.wrap IntTy.i32 (v : Int))))) ?_ ?_⟩
    · simpa [hgt, sizeB0_eq] using hruns0
    · apply BlockRuns.ret
      rw [sizeB1_eq]
      apply RunsF.step (StepF.const)
      apply RunsF.stop
      · simpa [hgt] using StepF.retSome (v := .int IntTy.i32 2147483647) (by simp [s2, s1, Locals.upd])
      · simp
  · let s4 : State := { s2 with locals := s2.locals.upd 4 (.int IntTy.i32 (IntTy.wrap IntTy.i32 (v : Int))) }
    refine ⟨s4, BlockRuns.jump (l' := 2) (s' := s2) (s'' := s4)
      (o := .ret (some (.int IntTy.i32 (if 2147483647 < v then 2147483647 else IntTy.wrap IntTy.i32 (v : Int))))) ?_ ?_⟩
    · simpa [hgt, sizeB0_eq] using hruns0
    · apply BlockRuns.ret
      rw [sizeB2_eq]
      apply RunsF.step
      · simpa [hgt, s4] using StepF.cast (va := .int IntTy.u64 v) (v := .int IntTy.i32 (IntTy.wrap IntTy.i32 (v : Int)))
          (by simp [s2, s1, Locals.upd, h0])
          (by simp [Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32])
      · rw [if_neg hgt]
        apply RunsF.stop
        · apply StepF.retSome
          simp [s4, Locals.upd]
        · simp

end Obj.C0
