import Obj.C0.Dabs
import Obj.C0.Newell

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

def basisSx (nx ny nz : Nat) : Nat :=
  if Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) &&
     Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz)) then
    Memory.f64Bits (1.0 : Float) else 0

def basisSy (nx ny nz : Nat) : Nat :=
  if !(Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) &&
       Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) &&
     Float.le (Memory.f64Of (dabsM ny)) (Memory.f64Of (dabsM nz)) then
    Memory.f64Bits (1.0 : Float) else 0

def basisSz (nx ny nz : Nat) : Nat :=
  if !(Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) &&
       Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) &&
     !Float.le (Memory.f64Of (dabsM ny)) (Memory.f64Of (dabsM nz)) then
    Memory.f64Bits (1.0 : Float) else 0

def basisUx (ny nz sy sz : Nat) : Nat := nwSub (nwMul ny sz) (nwMul nz sy)
def basisUy (nx nz sx sz : Nat) : Nat := nwSub (nwMul nz sx) (nwMul nx sz)
def basisUz (nx ny sx sy : Nat) : Nat := nwSub (nwMul nx sy) (nwMul ny sx)
def basisVx (ny nz ux uy uz : Nat) : Nat := nwSub (nwMul ny uz) (nwMul nz uy)
def basisVy (nz nx ux uz : Nat) : Nat := nwSub (nwMul nz ux) (nwMul nx uz)
def basisVz (nx ny ux uy : Nat) : Nat := nwSub (nwMul nx uy) (nwMul ny ux)

def basisB0 : List Instr := [
  .call (some 3) 9 #[0],
  .call (some 4) 9 #[1],
  .call (some 5) 9 #[2],
  .jump 1
]

def basisB1 : List Instr := [
  .fbin 6 .le .f64 3 4,
  .fbin 7 .le .f64 3 5,
  .bin 8 .band (some IntTy.i32) 6 7,
  .branch 8 2 3
]

def basisB2 : List Instr := [
  .const 10 (.f64 (Memory.f64Bits (1.0 : Float))),
  .const 11 (.f64 0),
  .const 12 (.f64 0),
  .jump 4
]

def basisB3 : List Instr := [
  .fbin 6 .le .f64 4 5,
  .branch 6 5 6
]

def basisB5 : List Instr := [
  .const 10 (.f64 0),
  .const 11 (.f64 (Memory.f64Bits (1.0 : Float))),
  .const 12 (.f64 0),
  .jump 4
]

def basisB6 : List Instr := [
  .const 10 (.f64 0),
  .const 11 (.f64 0),
  .const 12 (.f64 (Memory.f64Bits (1.0 : Float))),
  .jump 4
]

def basisB4 : List Instr := [
  .fbin 19 .mul .f64 1 12,
  .fbin 20 .mul .f64 2 11,
  .fbin 13 .sub .f64 19 20,
  .fbin 21 .mul .f64 2 10,
  .fbin 22 .mul .f64 0 12,
  .fbin 14 .sub .f64 21 22,
  .fbin 23 .mul .f64 0 11,
  .fbin 24 .mul .f64 1 10,
  .fbin 15 .sub .f64 23 24,
  .fbin 25 .mul .f64 1 15,
  .fbin 26 .mul .f64 2 14,
  .fbin 16 .sub .f64 25 26,
  .fbin 27 .mul .f64 2 13,
  .fbin 28 .mul .f64 0 15,
  .fbin 17 .sub .f64 27 28,
  .fbin 29 .mul .f64 0 14,
  .fbin 30 .mul .f64 1 13,
  .fbin 18 .sub .f64 29 30,
  .ret none
]

def projectBasis : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    basisB0.toArray,
    basisB1.toArray,
    basisB2.toArray,
    basisB3.toArray,
    basisB4.toArray,
    basisB5.toArray,
    basisB6.toArray
  ]

theorem basisB0_eq : projectBasis.block 0 = basisB0 := rfl
theorem basisB1_eq : projectBasis.block 1 = basisB1 := rfl
theorem basisB2_eq : projectBasis.block 2 = basisB2 := rfl
theorem basisB3_eq : projectBasis.block 3 = basisB3 := rfl
theorem basisB4_eq : projectBasis.block 4 = basisB4 := rfl
theorem basisB5_eq : projectBasis.block 5 = basisB5 := rfl
theorem basisB6_eq : projectBasis.block 6 = basisB6 := rfl


theorem basis_b4_refines
    (u : State) (nx ny nz sx sy sz : Nat)
    (h0 : u.locals 0 = some (.f64 nx))
    (h1 : u.locals 1 = some (.f64 ny))
    (h2 : u.locals 2 = some (.f64 nz))
    (h10 : u.locals 10 = some (.f64 sx))
    (h11 : u.locals 11 = some (.f64 sy))
    (h12 : u.locals 12 = some (.f64 sz))
    (hro : u.ro = false) :
    ∃ sF, RunsCall prog u basisB4 (.ret none) sF ∧
      sF.locals 10 = some (.f64 sx) ∧
      sF.locals 11 = some (.f64 sy) ∧
      sF.locals 12 = some (.f64 sz) ∧
      sF.locals 13 = some (.f64 (basisUx ny nz sy sz)) ∧
      sF.locals 14 = some (.f64 (basisUy nx nz sx sz)) ∧
      sF.locals 15 = some (.f64 (basisUz nx ny sx sy)) ∧
      sF.locals 16 = some (.f64 (basisVx ny nz (basisUx ny nz sy sz) (basisUy nx nz sx sz) (basisUz nx ny sx sy))) ∧
      sF.locals 17 = some (.f64 (basisVy nz nx (basisUx ny nz sy sz) (basisUz nx ny sx sy))) ∧
      sF.locals 18 = some (.f64 (basisVz nx ny (basisUx ny nz sy sz) (basisUy nx nz sx sz))) ∧
      sF.mem = u.mem := by
  let a1 : State := { u with locals := u.locals.upd 19 (.f64 (nwMul ny sz)) }
  let a2 : State := { a1 with locals := a1.locals.upd 20 (.f64 (nwMul nz sy)) }
  let a3 : State := { a2 with locals := a2.locals.upd 13 (.f64 (basisUx ny nz sy sz)) }
  let a4 : State := { a3 with locals := a3.locals.upd 21 (.f64 (nwMul nz sx)) }
  let a5 : State := { a4 with locals := a4.locals.upd 22 (.f64 (nwMul nx sz)) }
  let a6 : State := { a5 with locals := a5.locals.upd 14 (.f64 (basisUy nx nz sx sz)) }
  let a7 : State := { a6 with locals := a6.locals.upd 23 (.f64 (nwMul nx sy)) }
  let a8 : State := { a7 with locals := a7.locals.upd 24 (.f64 (nwMul ny sx)) }
  let a9 : State := { a8 with locals := a8.locals.upd 15 (.f64 (basisUz nx ny sx sy)) }
  let a10 : State := { a9 with locals := a9.locals.upd 25 (.f64 (nwMul ny (basisUz nx ny sx sy))) }
  let a11 : State := { a10 with locals := a10.locals.upd 26 (.f64 (nwMul nz (basisUy nx nz sx sz))) }
  let a12 : State := { a11 with locals := a11.locals.upd 16 (.f64 (basisVx ny nz (basisUx ny nz sy sz) (basisUy nx nz sx sz) (basisUz nx ny sx sy))) }
  let a13 : State := { a12 with locals := a12.locals.upd 27 (.f64 (nwMul nz (basisUx ny nz sy sz))) }
  let a14 : State := { a13 with locals := a13.locals.upd 28 (.f64 (nwMul nx (basisUz nx ny sx sy))) }
  let a15 : State := { a14 with locals := a14.locals.upd 17 (.f64 (basisVy nz nx (basisUx ny nz sy sz) (basisUz nx ny sx sy))) }
  let a16 : State := { a15 with locals := a15.locals.upd 29 (.f64 (nwMul nx (basisUy nx nz sx sz))) }
  let a17 : State := { a16 with locals := a16.locals.upd 30 (.f64 (nwMul ny (basisUx ny nz sy sz))) }
  let a18 : State := { a17 with locals := a17.locals.upd 18 (.f64 (basisVz nx ny (basisUx ny nz sy sz) (basisUy nx nz sx sz))) }
  have hs19 : StepCall prog u (.fbin 19 .mul .f64 1 12) .normal a1 := by
    apply nw_mul_step <;> simp [a1, Locals.upd, h1, h12]
  have hs20 : StepCall prog a1 (.fbin 20 .mul .f64 2 11) .normal a2 := by
    apply nw_mul_step <;> simp [a2, a1, Locals.upd, h2, h11]
  have hs13 : StepCall prog a2 (.fbin 13 .sub .f64 19 20) .normal a3 := by
    apply nw_sub_step <;> simp [a3, a2, a1, Locals.upd]
  have hs21 : StepCall prog a3 (.fbin 21 .mul .f64 2 10) .normal a4 := by
    apply nw_mul_step <;> simp [a4, a3, a2, a1, Locals.upd, h2, h10]
  have hs22 : StepCall prog a4 (.fbin 22 .mul .f64 0 12) .normal a5 := by
    apply nw_mul_step <;> simp [a5, a4, a3, a2, a1, Locals.upd, h0, h12]
  have hs14 : StepCall prog a5 (.fbin 14 .sub .f64 21 22) .normal a6 := by
    apply nw_sub_step <;> simp [a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs23 : StepCall prog a6 (.fbin 23 .mul .f64 0 11) .normal a7 := by
    apply nw_mul_step <;> simp [a7, a6, a5, a4, a3, a2, a1, Locals.upd, h0, h11]
  have hs24 : StepCall prog a7 (.fbin 24 .mul .f64 1 10) .normal a8 := by
    apply nw_mul_step <;> simp [a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h1, h10]
  have hs15 : StepCall prog a8 (.fbin 15 .sub .f64 23 24) .normal a9 := by
    apply nw_sub_step <;> simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs25 : StepCall prog a9 (.fbin 25 .mul .f64 1 15) .normal a10 := by
    apply nw_mul_step <;> simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h1]
  have hs26 : StepCall prog a10 (.fbin 26 .mul .f64 2 14) .normal a11 := by
    apply nw_mul_step <;> simp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h2]
  have hs16 : StepCall prog a11 (.fbin 16 .sub .f64 25 26) .normal a12 := by
    apply nw_sub_step <;> simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs27 : StepCall prog a12 (.fbin 27 .mul .f64 2 13) .normal a13 := by
    apply nw_mul_step <;> simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h2]
  have hs28 : StepCall prog a13 (.fbin 28 .mul .f64 0 15) .normal a14 := by
    apply nw_mul_step <;> simp [a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h0]
  have hs17 : StepCall prog a14 (.fbin 17 .sub .f64 27 28) .normal a15 := by
    apply nw_sub_step <;> simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs29 : StepCall prog a15 (.fbin 29 .mul .f64 0 14) .normal a16 := by
    apply nw_mul_step <;> simp [a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h0]
  have hs30 : StepCall prog a16 (.fbin 30 .mul .f64 1 13) .normal a17 := by
    apply nw_mul_step <;> simp [a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h1]
  have hs18 : StepCall prog a17 (.fbin 18 .sub .f64 29 30) .normal a18 := by
    apply nw_sub_step <;> simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hret : StepCall prog a18 (.ret none) (.ret none) a18 := StepCall.lift StepF.retNone
  have hrun : RunsCall prog u basisB4 (.ret none) a18 := by
    unfold basisB4
    exact RunsCall.step hs19 (RunsCall.step hs20 (RunsCall.step hs13
      (RunsCall.step hs21 (RunsCall.step hs22 (RunsCall.step hs14
      (RunsCall.step hs23 (RunsCall.step hs24 (RunsCall.step hs15
      (RunsCall.step hs25 (RunsCall.step hs26 (RunsCall.step hs16
      (RunsCall.step hs27 (RunsCall.step hs28 (RunsCall.step hs17
      (RunsCall.step hs29 (RunsCall.step hs30 (RunsCall.step hs18
      (RunsCall.stop hret (by simp)))))))))))))))))))
  refine ⟨a18, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h10]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h11]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h12]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]


theorem project_basis_refines
    (s : State) (nx ny nz : Nat)
    (h0 : s.locals 0 = some (.f64 nx))
    (h1 : s.locals 1 = some (.f64 ny))
    (h2 : s.locals 2 = some (.f64 nz))
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s projectBasis 0 (.ret none) sF ∧
      sF.locals 10 = some (.f64 (basisSx nx ny nz)) ∧
      sF.locals 11 = some (.f64 (basisSy nx ny nz)) ∧
      sF.locals 12 = some (.f64 (basisSz nx ny nz)) ∧
      sF.locals 13 = some (.f64 (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz))) ∧
      sF.locals 14 = some (.f64 (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz))) ∧
      sF.locals 15 = some (.f64 (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz))) ∧
      sF.locals 16 = some (.f64 (basisVx ny nz
        (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz))
        (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz))
        (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)))) ∧
      sF.locals 17 = some (.f64 (basisVy nz nx
        (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz))
        (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)))) ∧
      sF.locals 18 = some (.f64 (basisVz nx ny
        (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz))
        (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz)))) ∧
      sF.mem = s.mem := by
  let ax := dabsM nx
  let ay := dabsM ny
  let az := dabsM nz
  let s1 : State := { s with locals := s.locals.upd 3 (.f64 ax) }
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.f64 ay) }
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.f64 az) }
  have hcall0 : StepCall prog s (.call (some 3) 9 #[0]) .normal s1 := by
    simpa [s1, ax] using tobj_dabs_call_summary s 3 0 nx h0 hro
  have h0s1 : s1.locals 0 = some (.f64 nx) := by simp [s1, Locals.upd, h0]
  have hcall1 : StepCall prog s1 (.call (some 4) 9 #[1]) .normal s2 := by
    have hx : s1.locals 1 = some (.f64 ny) := by simp [s1, Locals.upd, h1]
    simpa [s2, ay] using tobj_dabs_call_summary s1 4 1 ny hx (by simp [s1, hro])
  have hcall2 : StepCall prog s2 (.call (some 5) 9 #[2]) .normal s3 := by
    have hx : s2.locals 2 = some (.f64 nz) := by simp [s2, s1, Locals.upd, h2]
    simpa [s3, az] using tobj_dabs_call_summary s2 5 2 nz hx (by simp [s2, s1, hro])
  have hjump0 : StepCall prog s3 (.jump 1) (.jump 1) s3 := StepCall.lift (StepF.jump (target := 1))
  have hrun0 : RunsCall prog s (projectBasis.block 0) (.jump 1) s3 := by
    unfold projectBasis
    exact RunsCall.step hcall0 (RunsCall.step hcall1 (RunsCall.step hcall2 (RunsCall.stop hjump0 (by simp))))
  by_cases hfirst : Float.le (Memory.f64Of ax) (Memory.f64Of ay) = true ∧
                    Float.le (Memory.f64Of ax) (Memory.f64Of az) = true
  · have hfirstb : (Float.le (Memory.f64Of ax) (Memory.f64Of ay) && Float.le (Memory.f64Of ax) (Memory.f64Of az)) = true := by
      rw [hfirst.1, hfirst.2]
      rfl
    let t0 : State := { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1)).upd 8 (.int IntTy.i32 1) }
    let u0 : State := { t0 with locals := t0.locals.upd 10 (.f64 (Memory.f64Bits (1.0 : Float))) }
    let u1 : State := { u0 with locals := u0.locals.upd 11 (.f64 0) }
    let u : State := { u1 with locals := u1.locals.upd 12 (.f64 0) }
    have hle1 : StepCall prog s3 (.fbin 6 .le .f64 3 4) .normal
        { s3 with locals := s3.locals.upd 6 (.int IntTy.i32 1) } := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 ax) (vb := .f64 ay) (v := .int IntTy.i32 1)
      · simp [s3, s2, s1, Locals.upd]
      · simp [s3, s2, s1, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hfirst.1]
    have hle2 : StepCall prog { s3 with locals := s3.locals.upd 6 (.int IntTy.i32 1) } (.fbin 7 .le .f64 3 5) .normal
        { s3 with locals := (s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1) } := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 ax) (vb := .f64 az) (v := .int IntTy.i32 1)
      · simp [s3, s2, s1, Locals.upd]
      · simp [s3, s2, s1, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hfirst.2]
    have hband : StepCall prog { s3 with locals := (s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1) } (.bin 8 .band (some IntTy.i32) 6 7) .normal
        { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1)).upd 8 (.int IntTy.i32 1) } := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.i32 1) (vb := .int IntTy.i32 1) (v := .int IntTy.i32 1)
      · simp [s3, s2, s1, Locals.upd]
      · simp [s3, s2, s1, Locals.upd]
      · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.i32]
    have hbr : StepCall prog { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1)).upd 8 (.int IntTy.i32 1) } (.branch 8 2 3) (.jump 2) { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1)).upd 8 (.int IntTy.i32 1) } := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [s3, s2, s1, Locals.upd]
      · simp [Memory.truthy]
    have hrun1 : RunsCall prog s3 (projectBasis.block 1) (.jump 2)
        { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1)).upd 8 (.int IntTy.i32 1) } := by
      unfold projectBasis
      exact RunsCall.step hle1 (RunsCall.step hle2 (RunsCall.step hband (RunsCall.stop hbr (by simp))))
    have hc10 : StepCall prog { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1)).upd 8 (.int IntTy.i32 1) } (.const 10 (.f64 (Memory.f64Bits (1.0 : Float)))) .normal u0 := by
      apply StepCall.lift
      apply StepF.const
    have hc11 : StepCall prog u0 (.const 11 (.f64 0)) .normal u1 := StepCall.lift StepF.const
    have hc12 : StepCall prog u1 (.const 12 (.f64 0)) .normal u := StepCall.lift StepF.const
    have hjump4 : StepCall prog u (.jump 4) (.jump 4) u := StepCall.lift (StepF.jump (target := 4))
    have hrun2 : RunsCall prog { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 1)).upd 7 (.int IntTy.i32 1)).upd 8 (.int IntTy.i32 1) } (projectBasis.block 2) (.jump 4) u := by
      unfold projectBasis
      exact RunsCall.step hc10 (RunsCall.step hc11 (RunsCall.step hc12 (RunsCall.stop hjump4 (by simp))))
    have h0u : u.locals 0 = some (.f64 nx) := by
      have h0a : u.locals 0 = s3.locals 0 := by simp [u, u1, u0, t0, Locals.upd]
      have h0b : s3.locals 0 = s.locals 0 := by simp [s3, s2, s1, Locals.upd]
      rw [h0a, h0b, h0]
    have h1u : u.locals 1 = some (.f64 ny) := by
      have h1a : u.locals 1 = s3.locals 1 := by simp [u, u1, u0, t0, Locals.upd]
      have h1b : s3.locals 1 = s.locals 1 := by simp [s3, s2, s1, Locals.upd]
      rw [h1a, h1b, h1]
    have h2u : u.locals 2 = some (.f64 nz) := by
      have h2a : u.locals 2 = s3.locals 2 := by simp [u, u1, u0, t0, Locals.upd]
      have h2b : s3.locals 2 = s.locals 2 := by simp [s3, s2, s1, Locals.upd]
      rw [h2a, h2b, h2]
    have h10u : u.locals 10 = some (.f64 (Memory.f64Bits (1.0 : Float))) := by simp [u, u1, u0, t0, Locals.upd]
    have h11u : u.locals 11 = some (.f64 0) := by simp [u, u1, u0, t0, Locals.upd]
    have h12u : u.locals 12 = some (.f64 0) := by simp [u, u1, u0, t0, Locals.upd]
    have hro_u : u.ro = false := by
      have : u.ro = s3.ro := by simp [u, u1, u0, t0, Locals.upd]
      rw [this, (by simp [s3, s2, s1, hro] : s3.ro = false)]
    obtain ⟨sF, hF, h10s, h11s, h12s, h13, h14, h15, h16, h17, h18, hmemF⟩ :=
      basis_b4_refines u nx ny nz (Memory.f64Bits (1.0 : Float)) 0 0
        h0u h1u h2u h10u h11u h12u hro_u
    have hbasisSx : basisSx nx ny nz = Memory.f64Bits (1.0 : Float) := by
      unfold basisSx
      rw [hfirstb]
      rfl
    have hbasisSy : basisSy nx ny nz = 0 := by
      unfold basisSy
      rw [hfirstb]
      rfl
    have hbasisSz : basisSz nx ny nz = 0 := by
      unfold basisSz
      rw [hfirstb]
      rfl
    refine ⟨sF, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1 (BlockRunsCall.jump hrun2 (BlockRunsCall.ret hF))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hbasisSx] using h10s
    · simpa [hbasisSy] using h11s
    · simpa [hbasisSz] using h12s
    · have hbasisUx : basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz) = basisUx ny nz 0 0 := by simp [hbasisSy, hbasisSz]
      simpa [hbasisUx] using h13
    · have hbasisUy : basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz) = basisUy nx nz (Memory.f64Bits (1.0 : Float)) 0 := by simp [hbasisSx, hbasisSz]
      simpa [hbasisUy] using h14
    · have hbasisUz : basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz) = basisUz nx ny (Memory.f64Bits (1.0 : Float)) 0 := by simp [hbasisSx, hbasisSy]
      simpa [hbasisUz] using h15
    · have hbasisVx : basisVx ny nz (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz)) (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)) = basisVx ny nz (basisUx ny nz 0 0) (basisUy nx nz (Memory.f64Bits (1.0 : Float)) 0) (basisUz nx ny (Memory.f64Bits (1.0 : Float)) 0) := by simp [hbasisSy, hbasisSz, hbasisSx]
      simpa [hbasisVx] using h16
    · have hbasisVy : basisVy nz nx (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)) = basisVy nz nx (basisUx ny nz 0 0) (basisUz nx ny (Memory.f64Bits (1.0 : Float)) 0) := by simp [hbasisSy, hbasisSz, hbasisSx]
      simpa [hbasisVy] using h17
    · have hbasisVz : basisVz nx ny (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz)) = basisVz nx ny (basisUx ny nz 0 0) (basisUy nx nz (Memory.f64Bits (1.0 : Float)) 0) := by simp [hbasisSy, hbasisSz, hbasisSx]
      simpa [hbasisVz] using h18
    · simpa [u, u1, u0, s3, s2, s1] using hmemF
  · -- else branch
    have hcondFirstFalse : (Float.le (Memory.f64Of ax) (Memory.f64Of ay) && Float.le (Memory.f64Of ax) (Memory.f64Of az)) = false := by
      by_cases ha : Float.le (Memory.f64Of ax) (Memory.f64Of ay) = true
      · by_cases hb : Float.le (Memory.f64Of ax) (Memory.f64Of az) = true
        · exfalso; exact hfirst ⟨ha, hb⟩
        · simp [ha, hb]
      · simp [ha]
    by_cases hsecond : Float.le (Memory.f64Of ay) (Memory.f64Of az) = true
    · -- sy = 1
      let t0 : State := { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) }
      let t1 : State := { t0 with locals := t0.locals.upd 6 (.int IntTy.i32 1) }
      let u0 : State := { t1 with locals := (t1.locals.upd 10 (.f64 0)).upd 11 (.f64 (Memory.f64Bits (1.0 : Float))) }
      let u1 : State := { u0 with locals := u0.locals.upd 12 (.f64 0) }
      let u : State := u1
      have hle1 : StepCall prog s3 (.fbin 6 .le .f64 3 4) .normal
          { s3 with locals := s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0)) } := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 ax) (vb := .f64 ay) (v := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal]
      have hle2 : StepCall prog { s3 with locals := s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0)) } (.fbin 7 .le .f64 3 5) .normal
          { s3 with locals := (s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0)) } := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 ax) (vb := .f64 az) (v := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal]
      have hband : StepCall prog { s3 with locals := (s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0)) } (.bin 8 .band (some IntTy.i32) 6 7) .normal
          { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0)) (vb := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0)) (v := .int IntTy.i32 0)
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · by_cases ha : Float.le (Memory.f64Of ax) (Memory.f64Of ay) = true
          · by_cases hb : Float.le (Memory.f64Of ax) (Memory.f64Of az) = true
            · exfalso; exact hfirst ⟨ha, hb⟩
            · simp [ha, hb, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.i32]
          · simp [ha, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.i32]
      have hbr : StepCall prog { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } (.branch 8 2 3) (.jump 3) { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.truthy]
      have hrun1 : RunsCall prog s3 (projectBasis.block 1) (.jump 3)
          { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } := by
        unfold projectBasis
        exact RunsCall.step hle1 (RunsCall.step hle2 (RunsCall.step hband (RunsCall.stop hbr (by simp))))
      let t1' : State := { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) }
      have hrun1' : RunsCall prog s3 (projectBasis.block 1) (.jump 3) t1' := hrun1
      have hrun3 : RunsCall prog t1' (projectBasis.block 3) (.jump 5) t1 := by
        have hle3 : StepCall prog t1' (.fbin 6 .le .f64 4 5) .normal t1 := by
          apply StepCall.lift
          apply StepF.fbin (va := .f64 ay) (vb := .f64 az) (v := .int IntTy.i32 1)
          · simp [t1', s3, s2, s1, Locals.upd]
          · simp [t1', s3, s2, s1, Locals.upd]
          · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hsecond]
        have hbr3 : StepCall prog t1 (.branch 6 5 6) (.jump 5) t1 := by
          apply StepCall.lift
          apply StepF.branch (v := .int IntTy.i32 1) (b := true)
          · simp [t1, t1', s3, s2, s1, Locals.upd]
          · simp [Memory.truthy]
        unfold projectBasis
        exact RunsCall.step hle3 (RunsCall.stop hbr3 (by simp))
      have hc10 : StepCall prog t1 (.const 10 (.f64 0)) .normal { t1 with locals := t1.locals.upd 10 (.f64 0) } := StepCall.lift StepF.const
      have hc11 : StepCall prog { t1 with locals := t1.locals.upd 10 (.f64 0) } (.const 11 (.f64 (Memory.f64Bits (1.0 : Float)))) .normal u0 := StepCall.lift StepF.const
      have hc12 : StepCall prog u0 (.const 12 (.f64 0)) .normal u := StepCall.lift StepF.const
      have hjump4 : StepCall prog u (.jump 4) (.jump 4) u := StepCall.lift (StepF.jump (target := 4))
      have hrun5 : RunsCall prog t1 (projectBasis.block 5) (.jump 4) u := by
        unfold projectBasis
        exact RunsCall.step hc10 (RunsCall.step hc11 (RunsCall.step hc12 (RunsCall.stop hjump4 (by simp))))
      have h0u : u.locals 0 = some (.f64 nx) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd, h0]
      have h1u : u.locals 1 = some (.f64 ny) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd, h1]
      have h2u : u.locals 2 = some (.f64 nz) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd, h2]
      have h10u : u.locals 10 = some (.f64 0) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
      have h11u : u.locals 11 = some (.f64 (Memory.f64Bits (1.0 : Float))) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
      have h12u : u.locals 12 = some (.f64 0) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
      have hro_u : u.ro = false := by
        have hu : u = u1 := rfl
        rw [hu]
        have : u1.ro = s3.ro := by simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
        rw [this, (by simp [s3, s2, s1, hro] : s3.ro = false)]
      obtain ⟨sF, hF, h10s, h11s, h12s, h13, h14, h15, h16, h17, h18, hmemF⟩ :=
        basis_b4_refines u nx ny nz 0 (Memory.f64Bits (1.0 : Float)) 0
          h0u h1u h2u h10u h11u h12u hro_u
      have hbasisSx : basisSx nx ny nz = 0 := by
        unfold basisSx
        rw [hcondFirstFalse]
        rfl
      have hbasisSy : basisSy nx ny nz = Memory.f64Bits (1.0 : Float) := by
        have hcond' : (Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) && Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) = false := by
          simpa [ax, ay, az] using hcondFirstFalse
        have hsecond' : Float.le (Memory.f64Of (dabsM ny)) (Memory.f64Of (dabsM nz)) = true := by
          simpa [ay, az] using hsecond
        unfold basisSy
        rw [hcond']
        simp [hsecond']
      have hbasisSz : basisSz nx ny nz = 0 := by
        have hcond' : (Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) && Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) = false := by
          simpa [ax, ay, az] using hcondFirstFalse
        have hsecond' : Float.le (Memory.f64Of (dabsM ny)) (Memory.f64Of (dabsM nz)) = true := by
          simpa [ay, az] using hsecond
        unfold basisSz
        rw [hcond']
        simp [hsecond']
      refine ⟨sF, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1 (BlockRunsCall.jump hrun3 (BlockRunsCall.jump hrun5 (BlockRunsCall.ret hF)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hbasisSx] using h10s
      · simpa [hbasisSy] using h11s
      · simpa [hbasisSz] using h12s
      · have hbasisUx : basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz) = basisUx ny nz (Memory.f64Bits (1.0 : Float)) 0 := by simp [hbasisSy, hbasisSz]
        simpa [hbasisUx] using h13
      · have hbasisUy : basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz) = basisUy nx nz 0 0 := by simp [hbasisSx, hbasisSz]
        simpa [hbasisUy] using h14
      · have hbasisUz : basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz) = basisUz nx ny 0 (Memory.f64Bits (1.0 : Float)) := by simp [hbasisSx, hbasisSy]
        simpa [hbasisUz] using h15
      · have hbasisVx : basisVx ny nz (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz)) (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)) = basisVx ny nz (basisUx ny nz (Memory.f64Bits (1.0 : Float)) 0) (basisUy nx nz 0 0) (basisUz nx ny 0 (Memory.f64Bits (1.0 : Float))) := by simp [hbasisSy, hbasisSz, hbasisSx]
        simpa [hbasisVx] using h16
      · have hbasisVy : basisVy nz nx (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)) = basisVy nz nx (basisUx ny nz (Memory.f64Bits (1.0 : Float)) 0) (basisUz nx ny 0 (Memory.f64Bits (1.0 : Float))) := by simp [hbasisSy, hbasisSz, hbasisSx]
        simpa [hbasisVy] using h17
      · have hbasisVz : basisVz nx ny (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz)) = basisVz nx ny (basisUx ny nz (Memory.f64Bits (1.0 : Float)) 0) (basisUy nx nz 0 0) := by simp [hbasisSy, hbasisSz, hbasisSx]
        simpa [hbasisVz] using h18
      · simpa [u, u0, t1, t0, s3, s2, s1] using hmemF
    · -- sz = 1
      let t0 : State := { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) }
      let t1 : State := { t0 with locals := t0.locals.upd 6 (.int IntTy.i32 0) }
      let u0 : State := { t1 with locals := (t1.locals.upd 10 (.f64 0)).upd 11 (.f64 0) }
      let u1 : State := { u0 with locals := u0.locals.upd 12 (.f64 (Memory.f64Bits (1.0 : Float))) }
      let u : State := u1
      have hle1 : StepCall prog s3 (.fbin 6 .le .f64 3 4) .normal
          { s3 with locals := s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0)) } := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 ax) (vb := .f64 ay) (v := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal]
      have hle2 : StepCall prog { s3 with locals := s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0)) } (.fbin 7 .le .f64 3 5) .normal
          { s3 with locals := (s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0)) } := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 ax) (vb := .f64 az) (v := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal]
      have hband : StepCall prog { s3 with locals := (s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0)) } (.bin 8 .band (some IntTy.i32) 6 7) .normal
          { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0)) (vb := .int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0)) (v := .int IntTy.i32 0)
        · simp [s3, s2, s1, Locals.upd]
        · simp [s3, s2, s1, Locals.upd]
        · by_cases ha : Float.le (Memory.f64Of ax) (Memory.f64Of ay) = true
          · by_cases hb : Float.le (Memory.f64Of ax) (Memory.f64Of az) = true
            · exfalso; exact hfirst ⟨ha, hb⟩
            · simp [ha, hb, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.i32]
          · simp [ha, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.i32]
      have hbr : StepCall prog { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } (.branch 8 2 3) (.jump 3) { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [s3, s2, s1, Locals.upd]
        · simp [Memory.truthy]
      have hrun1 : RunsCall prog s3 (projectBasis.block 1) (.jump 3)
          { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) } := by
        unfold projectBasis
        exact RunsCall.step hle1 (RunsCall.step hle2 (RunsCall.step hband (RunsCall.stop hbr (by simp))))
      let t1' : State := { s3 with locals := ((s3.locals.upd 6 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of ay) then 1 else 0))).upd 7 (.int IntTy.i32 (if Float.le (Memory.f64Of ax) (Memory.f64Of az) then 1 else 0))).upd 8 (.int IntTy.i32 0) }
      have hrun1' : RunsCall prog s3 (projectBasis.block 1) (.jump 3) t1' := hrun1
      have hrun3 : RunsCall prog t1' (projectBasis.block 3) (.jump 6) t1 := by
        have hle3 : StepCall prog t1' (.fbin 6 .le .f64 4 5) .normal t1 := by
          apply StepCall.lift
          apply StepF.fbin (va := .f64 ay) (vb := .f64 az) (v := .int IntTy.i32 0)
          · simp [t1', s3, s2, s1, Locals.upd]
          · simp [t1', s3, s2, s1, Locals.upd]
          · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hsecond]
        have hbr3 : StepCall prog t1 (.branch 6 5 6) (.jump 6) t1 := by
          apply StepCall.lift
          apply StepF.branch (v := .int IntTy.i32 0) (b := false)
          · simp [t1, t1', s3, s2, s1, Locals.upd]
          · simp [Memory.truthy]
        unfold projectBasis
        exact RunsCall.step hle3 (RunsCall.stop hbr3 (by simp))
      have hc10 : StepCall prog t1 (.const 10 (.f64 0)) .normal { t1 with locals := t1.locals.upd 10 (.f64 0) } := StepCall.lift StepF.const
      have hc11 : StepCall prog { t1 with locals := t1.locals.upd 10 (.f64 0) } (.const 11 (.f64 0)) .normal u0 := StepCall.lift StepF.const
      have hc12 : StepCall prog u0 (.const 12 (.f64 (Memory.f64Bits (1.0 : Float)))) .normal u := StepCall.lift StepF.const
      have hjump4 : StepCall prog u (.jump 4) (.jump 4) u := StepCall.lift (StepF.jump (target := 4))
      have hrun6 : RunsCall prog t1 (projectBasis.block 6) (.jump 4) u := by
        unfold projectBasis
        exact RunsCall.step hc10 (RunsCall.step hc11 (RunsCall.step hc12 (RunsCall.stop hjump4 (by simp))))
      have h0u : u.locals 0 = some (.f64 nx) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd, h0]
      have h1u : u.locals 1 = some (.f64 ny) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd, h1]
      have h2u : u.locals 2 = some (.f64 nz) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd, h2]
      have h10u : u.locals 10 = some (.f64 0) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
      have h11u : u.locals 11 = some (.f64 0) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
      have h12u : u.locals 12 = some (.f64 (Memory.f64Bits (1.0 : Float))) := by
        have hu : u = u1 := rfl
        rw [hu]
        simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
      have hro_u : u.ro = false := by
        have hu : u = u1 := rfl
        rw [hu]
        have : u1.ro = s3.ro := by simp [u1, u0, t1, t0, s3, s2, s1, Locals.upd]
        rw [this, (by simp [s3, s2, s1, hro] : s3.ro = false)]
      obtain ⟨sF, hF, h10s, h11s, h12s, h13, h14, h15, h16, h17, h18, hmemF⟩ :=
        basis_b4_refines u nx ny nz 0 0 (Memory.f64Bits (1.0 : Float))
          h0u h1u h2u h10u h11u h12u hro_u
      have hbasisSx : basisSx nx ny nz = 0 := by
        unfold basisSx
        rw [hcondFirstFalse]
        rfl
      have hsecond' : Float.le (Memory.f64Of (dabsM ny)) (Memory.f64Of (dabsM nz)) = false := by
        have hval : (Float.le (Memory.f64Of ay) (Memory.f64Of az)) = false := by
          cases h : Float.le (Memory.f64Of ay) (Memory.f64Of az)
          · rfl
          · exfalso
            exact hsecond h
        simpa [ay, az] using hval
      have hbasisSy : basisSy nx ny nz = 0 := by
        have hcond' : (Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) && Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) = false := by
          simpa [ax, ay, az] using hcondFirstFalse
        unfold basisSy
        rw [hcond']
        simp [hsecond']
      have hbasisSz : basisSz nx ny nz = Memory.f64Bits (1.0 : Float) := by
        have hcond' : (Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) && Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) = false := by
          simpa [ax, ay, az] using hcondFirstFalse
        unfold basisSz
        rw [hcond']
        simp [hsecond']
      refine ⟨sF, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1 (BlockRunsCall.jump hrun3 (BlockRunsCall.jump hrun6 (BlockRunsCall.ret hF)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hbasisSx] using h10s
      · simpa [hbasisSy] using h11s
      · simpa [hbasisSz] using h12s
      · have hbasisUx : basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz) = basisUx ny nz 0 (Memory.f64Bits (1.0 : Float)) := by simp [hbasisSy, hbasisSz]
        simpa [hbasisUx] using h13
      · have hbasisUy : basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz) = basisUy nx nz 0 (Memory.f64Bits (1.0 : Float)) := by simp [hbasisSx, hbasisSz]
        simpa [hbasisUy] using h14
      · have hbasisUz : basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz) = basisUz nx ny 0 0 := by simp [hbasisSx, hbasisSy]
        simpa [hbasisUz] using h15
      · have hbasisVx : basisVx ny nz (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz)) (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)) = basisVx ny nz (basisUx ny nz 0 (Memory.f64Bits (1.0 : Float))) (basisUy nx nz 0 (Memory.f64Bits (1.0 : Float))) (basisUz nx ny 0 0) := by simp [hbasisSy, hbasisSz, hbasisSx]
        simpa [hbasisVx] using h16
      · have hbasisVy : basisVy nz nx (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUz nx ny (basisSx nx ny nz) (basisSy nx ny nz)) = basisVy nz nx (basisUx ny nz 0 (Memory.f64Bits (1.0 : Float))) (basisUz nx ny 0 0) := by simp [hbasisSy, hbasisSz, hbasisSx]
        simpa [hbasisVy] using h17
      · have hbasisVz : basisVz nx ny (basisUx ny nz (basisSy nx ny nz) (basisSz nx ny nz)) (basisUy nx nz (basisSx nx ny nz) (basisSz nx ny nz)) = basisVz nx ny (basisUx ny nz 0 (Memory.f64Bits (1.0 : Float))) (basisUy nx nz 0 (Memory.f64Bits (1.0 : Float))) := by simp [hbasisSy, hbasisSz, hbasisSx]
        simpa [hbasisVz] using h18
      · simpa [u, u0, t1, t0, s3, s2, s1] using hmemF
end Obj.C0
