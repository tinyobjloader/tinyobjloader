import Obj.C0.IsFinite

set_option linter.unusedSimpArgs false

/-!
# Raw FlatC refinement of one iteration of the finite-coordinate scan

The full scan is a loop; this module translates the three basic blocks and
proves the loop body.  The successful loop invariant is the next step.
-/
namespace Obj.C0

open Obj.C0.Gen

def pointF32 (P : Block) (po i : Nat) : Nat :=
  decodeLE ((P.drop (po + i * 4)).take 4)

def pointF64 (P : Block) (po i : Nat) : Nat :=
  Memory.f64Bits (Float32.toFloat (Memory.f32Of (pointF32 P po i)))

def pointFinite (P : Block) (po i : Nat) : Bool :=
  finB (pointF64 P po i)

theorem scan_block1_jump2
    (s : State) (k limit : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 limit))
    (h4 : s.locals 4 = some (.int IntTy.u32 k))
    (hk : k < limit) :
    let u1 := { s with locals := s.locals.upd 5 (.int IntTy.i32 1) }
    RunsCall prog s (tobj_tess_finite_scan.block 1) (.jump 2) u1 := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 5 (.int IntTy.i32 1) }
  have hlt : StepCall prog s (.bin 5 .lt (some IntTy.u32) 4 3) .normal u1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 limit)
      (v := .int IntTy.i32 1)
    · simpa [u1, Locals.upd] using h4
    · simpa [u1, Locals.upd] using h3
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
      omega
  have hbr : StepCall prog u1 (.branch 5 2 3) (.jump 2) u1 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u1, Locals.upd]
    · simp [Memory.truthy]
  simp [tobj_tess_finite_scan, Func.block]
  exact RunsCall.step hlt (RunsCall.stop hbr (by simp))

theorem scan_block2_jump5
    (s : State) (pb po k : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h4 : s.locals 4 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hlen : po + k * 4 + 4 ≤ P.length)
    (hfin : pointFinite P po k = true)
    (hro : s.ro = false) :
    let u2 := { s with locals := s.locals.upd 6 (.ptr pb (po + k * 4)) }
    let u3 := { u2 with locals := u2.locals.upd 7 (.f32 (pointF32 P po k)) }
    let u4 := { u3 with locals := u3.locals.upd 8 (.f64 (pointF64 P po k)) }
    let u5 := { u4 with locals := u4.locals.upd 9 (.int IntTy.i32 1) }
    RunsCall prog s (tobj_tess_finite_scan.block 2) (.jump 5) u5 := by
  dsimp only
  let u2 : State := { s with locals := s.locals.upd 6 (.ptr pb (po + k * 4)) }
  let u3 : State := { u2 with locals := u2.locals.upd 7 (.f32 (pointF32 P po k)) }
  let u4 : State := { u3 with locals := u3.locals.upd 8 (.f64 (pointF64 P po k)) }
  let u5 : State := { u4 with locals := u4.locals.upd 9 (.int IntTy.i32 1) }
  have hidx : StepCall prog s (.index 6 0 4 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := k)
      (p' := .ptr pb (po + k * 4))
    · simpa [u2, Locals.upd] using h0
    · simpa [u2, Locals.upd] using h4
    · simp [u2, Memory.ptrAddN, hP, hlen]
      omega
  have hload : StepCall prog u2 (.load 7 .f32 6) .normal u3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + k * 4)) (v := .f32 (pointF32 P po k))
    · simp [u3, u2, Locals.upd]
    · simp [Memory.load, readBytes, pointF32, u2, hP, hlen]
  have hcast : StepCall prog u3 (.fcast 8 .f64 7) .normal u4 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pointF32 P po k)) (v := .f64 (pointF64 P po k))
    · simp [u4, u3, Locals.upd]
    · simp [Memory.evalFCast, pointF64]
  have hfin' : finB (pointF64 P po k) = true := by simpa [pointFinite] using hfin
  have hcall : StepCall prog u4 (.call (some 9) 10 #[8]) .normal u5 := by
    simpa [u5, finVal, hfin'] using
      tobj_is_finite_call_summary u4 9 8 (pointF64 P po k)
        (by simp [u4, u3, u2, Locals.upd]) (by simp [u4, u3, u2, hro])
  have hbr : StepCall prog u5 (.branch 9 5 4) (.jump 5) u5 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u5, u4, u3, u2, Locals.upd]
    · simp [Memory.truthy]
  simp [tobj_tess_finite_scan, Func.block]
  exact RunsCall.step hidx (RunsCall.step hload (RunsCall.step hcast
    (RunsCall.step hcall (RunsCall.stop hbr (by simp)))))

theorem scan_block5_jump1
    (s : State) (k : Nat)
    (h4 : s.locals 4 = some (.int IntTy.u32 k)) :
    let u1 := { s with locals := s.locals.upd 10 (.int IntTy.u32 1) }
    let u2 := { u1 with locals := u1.locals.upd 4 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
    RunsCall prog s (tobj_tess_finite_scan.block 5) (.jump 1) u2 := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 10 (.int IntTy.u32 1) }
  let u2 : State := { u1 with locals := u1.locals.upd 4 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
  have hc : StepCall prog s (.const 10 (.int IntTy.u32 1)) .normal u1 :=
    StepCall.lift StepF.const
  have hadd : StepCall prog u1 (.bin 4 .add (some IntTy.u32) 4 10) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
    · simpa [u1, Locals.upd] using h4
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus]
  simp [tobj_tess_finite_scan, Func.block]
  exact RunsCall.step hc (RunsCall.step hadd
    (RunsCall.stop (StepCall.lift (StepF.jump (target := 1))) (by simp)))

end Obj.C0
