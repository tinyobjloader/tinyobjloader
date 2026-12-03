import Obj.C0.ProjectionLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Bounding-box fallback slice

First step: load one point coordinate and update its min/max pair.
-/

def bboxV0Init : List Instr :=
  [.const 5 (.int IntTy.u32 3),
   .bin 4 .mul (some IntTy.u32) 1 5,
   .index 6 0 4 4,
   .load 7 .f32 6,
   .fcast 8 .f64 7,
   .jump 1]

def bboxV0TestMin : List Instr :=
  [.fbin 9 .lt .f64 8 2, .branch 9 2 3]

def bboxV0SetMin : List Instr := [.mov 2 8, .jump 3]

def bboxV0TestMax : List Instr :=
  [.fbin 9 .gt .f64 8 3, .branch 9 4 5]

def bboxV0SetMax : List Instr := [.mov 3 8, .jump 5]

def bboxV0Ret : List Instr := [.ret none]

def bboxUpdateV0 : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    bboxV0Init.toArray,
    bboxV0TestMin.toArray,
    bboxV0SetMin.toArray,
    bboxV0TestMax.toArray,
    bboxV0SetMax.toArray,
    bboxV0Ret.toArray
  ]

theorem bboxUpdateV0_eq0 : bboxUpdateV0.block 0 = bboxV0Init := rfl
theorem bboxUpdateV0_eq1 : bboxUpdateV0.block 1 = bboxV0TestMin := rfl
theorem bboxUpdateV0_eq2 : bboxUpdateV0.block 2 = bboxV0SetMin := rfl
theorem bboxUpdateV0_eq3 : bboxUpdateV0.block 3 = bboxV0TestMax := rfl
theorem bboxUpdateV0_eq4 : bboxUpdateV0.block 4 = bboxV0SetMax := rfl
theorem bboxUpdateV0_eq5 : bboxUpdateV0.block 5 = bboxV0Ret := rfl

def bboxMin (v mn : Nat) : Nat :=
  if Float.lt (Memory.f64Of v) (Memory.f64Of mn) then v else mn

def bboxMax (v mx : Nat) : Nat :=
  if Float.lt (Memory.f64Of mx) (Memory.f64Of v) then v else mx

theorem bbox_update_v0_refines
    (s : State) (pb po k mn mx : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 k))
    (h2 : s.locals 2 = some (.f64 mn))
    (h3 : s.locals 3 = some (.f64 mx))
    (hP : s.mem pb = some P)
    (hlen : po + 3 * k * 4 + 4 ≤ P.length)
    (hk32 : 3 * k < 2 ^ 32)
    (hro : s.ro = false) :
    let v := pf64 P po (3 * k * 4)
    ∃ sF, BlockRunsCall prog s bboxUpdateV0 0 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (bboxMin v mn)) ∧
      sF.locals 3 = some (.f64 (bboxMax v mx)) ∧
      sF.mem = s.mem := by
  dsimp only
  let v := pf64 P po (3 * k * 4)
  let u1 : State := { s with locals := s.locals.upd 5 (.int IntTy.u32 3) }
  let u2 : State := { u1 with locals := u1.locals.upd 4 (.int IntTy.u32 (3 * k)) }
  let u3 : State := { u2 with locals := u2.locals.upd 6 (.ptr pb (po + 3 * k * 4)) }
  let u4 : State := { u3 with locals := u3.locals.upd 7 (.f32 (pf32 P po (3 * k * 4))) }
  let u5 : State := { u4 with locals := u4.locals.upd 8 (.f64 v) }
  have hi3 : (↑k * 3 % (4294967296 : Int)).toNat = 3 * k := by
    simpa [projI3, IntTy.wrap, IntTy.modulus, IntTy.u32] using projI3_eq k hk32
  have hc5 : StepCall prog s (.const 5 (.int IntTy.u32 3)) .normal u1 := StepCall.lift StepF.const
  have hmul : StepCall prog u1 (.bin 4 .mul (some IntTy.u32) 1 5) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (3 * k))
    · simpa [u1, Locals.upd] using h1
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
      rw [hi3]
  have hidx : StepCall prog u2 (.index 6 0 4 4) .normal u3 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := 3 * k)
      (p' := .ptr pb (po + 3 * k * 4))
    · simpa [u2, u1, Locals.upd] using h0
    · simp [u2, Locals.upd]
    · simp [Memory.ptrAddN, u2, u1, hP]
      omega
  have hload : StepCall prog u3 (.load 7 .f32 6) .normal u4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4))
      (v := .f32 (pf32 P po (3 * k * 4)))
    · simp [u4, u3, Locals.upd]
    · simp [Memory.load, readBytes, pf32, u3, u2, u1, hP, hlen]
  have hcast : StepCall prog u4 (.fcast 8 .f64 7) .normal u5 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4))) (v := .f64 v)
    · simp [u5, u4, u3, u2, u1, Locals.upd, v]
    · simp [Memory.evalFCast, pf64, v]
  have hjump0 : StepCall prog u5 (.jump 1) (.jump 1) u5 := StepCall.lift (StepF.jump (target := 1))
  have hrun0 : RunsCall prog s (bboxUpdateV0.block 0) (.jump 1) u5 := by
    unfold bboxUpdateV0
    exact RunsCall.step hc5 (RunsCall.step hmul (RunsCall.step hidx
      (RunsCall.step hload (RunsCall.step hcast (RunsCall.stop hjump0 (by simp))))))
  have h5mem : u5.mem = s.mem := by simp [u5, u4, u3, u2, u1]
  by_cases hmin : Float.lt (Memory.f64Of v) (Memory.f64Of mn) = true
  · let c1 : State := { u5 with locals := u5.locals.upd 9 (.int IntTy.i32 1) }
    let c2 : State := { c1 with locals := c1.locals.upd 2 (.f64 v) }
    have hlt : StepCall prog u5 (.fbin 9 .lt .f64 8 2) .normal c1 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 v) (vb := .f64 mn) (v := .int IntTy.i32 1)
      · simp [u5, u4, u3, u2, u1, Locals.upd]
      · simpa [u5, u4, u3, u2, u1, Locals.upd] using h2
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmin]
    have hbr : StepCall prog c1 (.branch 9 2 3) (.jump 2) c1 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
      · simp [Memory.truthy]
    have hrun1 : RunsCall prog u5 (bboxUpdateV0.block 1) (.jump 2) c1 := by
      unfold bboxUpdateV0
      exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
    have hmov : StepCall prog c1 (.mov 2 8) .normal c2 := by
      apply StepCall.lift
      apply StepF.mov
      simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd]
    have hj2 : StepCall prog c2 (.jump 3) (.jump 3) c2 := StepCall.lift (StepF.jump (target := 3))
    have hrun2 : RunsCall prog c1 (bboxUpdateV0.block 2) (.jump 3) c2 := by
      unfold bboxUpdateV0
      exact RunsCall.step hmov (RunsCall.stop hj2 (by simp))
    by_cases hmax : Float.lt (Memory.f64Of mx) (Memory.f64Of v) = true
    · let c3 : State := { c2 with locals := c2.locals.upd 9 (.int IntTy.i32 1) }
      let c4 : State := { c3 with locals := c3.locals.upd 3 (.f64 v) }
      have hgt : StepCall prog c2 (.fbin 9 .gt .f64 8 3) .normal c3 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 1)
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c3 (.branch 9 4 5) (.jump 4) c3 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [c3, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c2 (bboxUpdateV0.block 3) (.jump 4) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hmov3 : StepCall prog c3 (.mov 3 8) .normal c4 := by
        apply StepCall.lift
        apply StepF.mov
        simp [c4, c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd]
      have hj4 : StepCall prog c4 (.jump 5) (.jump 5) c4 := StepCall.lift (StepF.jump (target := 5))
      have hrun4 : RunsCall prog c3 (bboxUpdateV0.block 4) (.jump 5) c4 := by
        unfold bboxUpdateV0
        exact RunsCall.step hmov3 (RunsCall.stop hj4 (by simp))
      have hret : StepCall prog c4 (.ret none) (.ret none) c4 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c4 (bboxUpdateV0.block 5) (.ret none) c4 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c4, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3
        (BlockRunsCall.jump hrun4 (BlockRunsCall.ret hrun5))))), ?_, ?_, ?_⟩
      · simp [c4, c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c4, c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c4, c3, c2, c1, h5mem]
    · let c3 : State := { c2 with locals := c2.locals.upd 9 (.int IntTy.i32 0) }
      have hgt : StepCall prog c2 (.fbin 9 .gt .f64 8 3) .normal c3 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 0)
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c3 (.branch 9 4 5) (.jump 5) c3 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [c3, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c2 (bboxUpdateV0.block 3) (.jump 5) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hret : StepCall prog c3 (.ret none) (.ret none) c3 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c3 (bboxUpdateV0.block 5) (.ret none) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c3, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3 (BlockRunsCall.ret hrun5)))), ?_, ?_, ?_⟩
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c3, c2, c1, h5mem]
  · let c1 : State := { u5 with locals := u5.locals.upd 9 (.int IntTy.i32 0) }
    have hlt : StepCall prog u5 (.fbin 9 .lt .f64 8 2) .normal c1 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 v) (vb := .f64 mn) (v := .int IntTy.i32 0)
      · simp [u5, u4, u3, u2, u1, Locals.upd]
      · simpa [u5, u4, u3, u2, u1, Locals.upd] using h2
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmin]
    have hbr : StepCall prog c1 (.branch 9 2 3) (.jump 3) c1 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
      · simp [Memory.truthy]
    have hrun1 : RunsCall prog u5 (bboxUpdateV0.block 1) (.jump 3) c1 := by
      unfold bboxUpdateV0
      exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
    by_cases hmax : Float.lt (Memory.f64Of mx) (Memory.f64Of v) = true
    · let c2 : State := { c1 with locals := c1.locals.upd 9 (.int IntTy.i32 1) }
      let c3 : State := { c2 with locals := c2.locals.upd 3 (.f64 v) }
      have hgt : StepCall prog c1 (.fbin 9 .gt .f64 8 3) .normal c2 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 1)
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c2 (.branch 9 4 5) (.jump 4) c2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [c2, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c1 (bboxUpdateV0.block 3) (.jump 4) c2 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hmov3 : StepCall prog c2 (.mov 3 8) .normal c3 := by
        apply StepCall.lift
        apply StepF.mov
        simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd]
      have hj4 : StepCall prog c3 (.jump 5) (.jump 5) c3 := StepCall.lift (StepF.jump (target := 5))
      have hrun4 : RunsCall prog c2 (bboxUpdateV0.block 4) (.jump 5) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.step hmov3 (RunsCall.stop hj4 (by simp))
      have hret : StepCall prog c3 (.ret none) (.ret none) c3 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c3 (bboxUpdateV0.block 5) (.ret none) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c3, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun3 (BlockRunsCall.jump hrun4 (BlockRunsCall.ret hrun5)))), ?_, ?_, ?_⟩
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c3, c2, c1, h5mem]
    · let c2 : State := { c1 with locals := c1.locals.upd 9 (.int IntTy.i32 0) }
      have hgt : StepCall prog c1 (.fbin 9 .gt .f64 8 3) .normal c2 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 0)
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c2 (.branch 9 4 5) (.jump 5) c2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [c2, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c1 (bboxUpdateV0.block 3) (.jump 5) c2 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hret : StepCall prog c2 (.ret none) (.ret none) c2 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c2 (bboxUpdateV0.block 5) (.ret none) c2 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c2, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun3 (BlockRunsCall.ret hrun5))), ?_, ?_, ?_⟩
      · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c2, c1, h5mem]



/-! Three-coordinate bbox update scaffold. -/

def bboxTripleInit : List Instr :=
  [.const 23 (.int IntTy.u32 3),
   .bin 22 .mul (some IntTy.u32) 1 23,
   .index 20 0 22 4,
   .load 21 .f32 20, .fcast 17 .f64 21,
   .field 21 20 4,
   .load 21 .f32 21, .fcast 18 .f64 21,
   .field 21 20 8,
   .load 21 .f32 21, .fcast 19 .f64 21,
   .jump 1]


/-! Min/max call helpers for bbox updates. -/

def bboxMinFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .lt .f64 0 1, .branch 2 1 2].toArray,
    [.ret (some 0)].toArray,
    [.ret (some 1)].toArray
  ]

def bboxMaxFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .gt .f64 0 1, .branch 2 1 2].toArray,
    [.ret (some 0)].toArray,
    [.ret (some 1)].toArray
  ]

def bboxProg : Prog := prog ++ #[bboxMinFunc, bboxMaxFunc]
def fid_bbox_min : Nat := prog.size
def fid_bbox_max : Nat := prog.size + 1

def bboxTripleBody : List Instr :=
  [.call (some 2) fid_bbox_min #[17, 2],
   .call (some 3) fid_bbox_max #[17, 3],
   .call (some 4) fid_bbox_min #[18, 4],
   .call (some 5) fid_bbox_max #[18, 5],
   .call (some 6) fid_bbox_min #[19, 6],
   .call (some 7) fid_bbox_max #[19, 7],
   .ret none]

def bboxUpdateTriple : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7]
  entry := 0
  blocks := #[
    bboxTripleInit.toArray,
    bboxTripleBody.toArray
  ]

def bboxTripleInitNoJumpK12 : List Instr := [
  .const 23 (.int IntTy.u32 3),
  .bin 22 .mul (some IntTy.u32) 12 23,
  .index 20 0 22 4,
  .load 21 .f32 20, .fcast 17 .f64 21,
  .field 21 20 4,
  .load 21 .f32 21, .fcast 18 .f64 21,
  .field 21 20 8,
  .load 21 .f32 21, .fcast 19 .f64 21]

def bboxTripleCallsNoRet : List Instr := [
  .call (some 2) fid_bbox_min #[17, 2],
  .call (some 3) fid_bbox_max #[17, 3],
  .call (some 4) fid_bbox_min #[18, 4],
  .call (some 5) fid_bbox_max #[18, 5],
  .call (some 6) fid_bbox_min #[19, 6],
  .call (some 7) fid_bbox_max #[19, 7]]

theorem bboxUpdateTriple_eq0 : bboxUpdateTriple.block 0 = bboxTripleInit := rfl
theorem bboxUpdateTriple_eq1 : bboxUpdateTriple.block 1 = bboxTripleBody := rfl

theorem bbox_min_call_summary
    (s : State) (dst vreg mnreg : Reg) (v mn : Nat)
    (hv : s.locals vreg = some (.f64 v))
    (hmn : s.locals mnreg = some (.f64 mn)) :
    StepCall bboxProg s (.call (some dst) fid_bbox_min #[vreg, mnreg]) .normal
      { s with locals := s.locals.upd dst (.f64 (bboxMin v mn)) } := by
  let vs : Array Val := #[.f64 v, .f64 mn]
  let frame : State := ⟨frameLocals bboxMinFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 v) := by
    simp [frame, vs, bboxMinFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 mn) := by
    simp [frame, vs, bboxMinFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases h : Float.lt (Memory.f64Of v) (Memory.f64Of mn) = true
  · have hbin : StepF bboxProg frame (.fbin 2 .lt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.fbin (va := .f64 v) (vb := .f64 mn) (v := .int IntTy.i32 1)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hbr : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
        (.branch 2 1 2) (.jump 1) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
        (.ret (some 0)) (.ret (some (.f64 v))) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.retSome
      simp [Locals.upd, h0]
    have hrun : BlockRuns bboxProg frame bboxMinFunc 0 (.ret (some (.f64 v)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      unfold bboxMinFunc
      exact BlockRuns.jump (RunsF.step hbin (RunsF.stop hbr (by simp)))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_bbox_min) (args := #[vreg, mnreg])
      (vs := vs) (fn := bboxMinFunc) (v := .f64 v) (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) })
      (readArgs_pair hv hmn) (by simp [bboxProg, fid_bbox_min, Prog.getFunc]) rfl (BlockRuns.toCall hrun)
    simpa [frame, vs, h, bboxMin] using hstep
  · have hbin : StepF bboxProg frame (.fbin 2 .lt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.fbin (va := .f64 v) (vb := .f64 mn) (v := .int IntTy.i32 0)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hbr : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
        (.branch 2 1 2) (.jump 2) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
        (.ret (some 1)) (.ret (some (.f64 mn))) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.retSome
      simp [Locals.upd, h1]
    have hrun : BlockRuns bboxProg frame bboxMinFunc 0 (.ret (some (.f64 mn)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      unfold bboxMinFunc
      exact BlockRuns.jump (RunsF.step hbin (RunsF.stop hbr (by simp)))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_bbox_min) (args := #[vreg, mnreg])
      (vs := vs) (fn := bboxMinFunc) (v := .f64 mn) (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) })
      (readArgs_pair hv hmn) (by simp [bboxProg, fid_bbox_min, Prog.getFunc]) rfl (BlockRuns.toCall hrun)
    simpa [frame, vs, h, bboxMin] using hstep

theorem bbox_max_call_summary
    (s : State) (dst vreg mxreg : Reg) (v mx : Nat)
    (hv : s.locals vreg = some (.f64 v))
    (hmx : s.locals mxreg = some (.f64 mx)) :
    StepCall bboxProg s (.call (some dst) fid_bbox_max #[vreg, mxreg]) .normal
      { s with locals := s.locals.upd dst (.f64 (bboxMax v mx)) } := by
  let vs : Array Val := #[.f64 v, .f64 mx]
  let frame : State := ⟨frameLocals bboxMaxFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 v) := by
    simp [frame, vs, bboxMaxFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 mx) := by
    simp [frame, vs, bboxMaxFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases h : Float.lt (Memory.f64Of mx) (Memory.f64Of v) = true
  · have hbin : StepF bboxProg frame (.fbin 2 .gt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 1)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hbr : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
        (.branch 2 1 2) (.jump 1) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
        (.ret (some 0)) (.ret (some (.f64 v))) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.retSome
      simp [Locals.upd, h0]
    have hrun : BlockRuns bboxProg frame bboxMaxFunc 0 (.ret (some (.f64 v)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      unfold bboxMaxFunc
      exact BlockRuns.jump (RunsF.step hbin (RunsF.stop hbr (by simp)))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_bbox_max) (args := #[vreg, mxreg])
      (vs := vs) (fn := bboxMaxFunc) (v := .f64 v) (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) })
      (readArgs_pair hv hmx) (by simp [bboxProg, fid_bbox_max, Prog.getFunc]) rfl (BlockRuns.toCall hrun)
    simpa [frame, vs, h, bboxMax] using hstep
  · have hbin : StepF bboxProg frame (.fbin 2 .gt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 0)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hbr : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
        (.branch 2 1 2) (.jump 2) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
        (.ret (some 1)) (.ret (some (.f64 mx))) { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.retSome
      simp [Locals.upd, h1]
    have hrun : BlockRuns bboxProg frame bboxMaxFunc 0 (.ret (some (.f64 mx)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      unfold bboxMaxFunc
      exact BlockRuns.jump (RunsF.step hbin (RunsF.stop hbr (by simp)))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_bbox_max) (args := #[vreg, mxreg])
      (vs := vs) (fn := bboxMaxFunc) (v := .f64 mx) (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) })
      (readArgs_pair hv hmx) (by simp [bboxProg, fid_bbox_max, Prog.getFunc]) rfl (BlockRuns.toCall hrun)
    simpa [frame, vs, h, bboxMax] using hstep

theorem bbox_triple_noret_refines
    (s : State) (pb po k mn0 mx0 mn1 mx1 mn2 mx2 : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h12in : s.locals 12 = some (.int IntTy.u32 k))
    (h2 : s.locals 2 = some (.f64 mn0))
    (h3 : s.locals 3 = some (.f64 mx0))
    (h4 : s.locals 4 = some (.f64 mn1))
    (h5 : s.locals 5 = some (.f64 mx1))
    (h6 : s.locals 6 = some (.f64 mn2))
    (h7 : s.locals 7 = some (.f64 mx2))
    (hP : s.mem pb = some P)
    (hlen : po + 3 * k * 4 + 12 ≤ P.length)
    (hk32 : 3 * k < 2 ^ 32)
    (hro : s.ro = false) :
    let v0 := pf64 P po (3 * k * 4)
    let v1 := pf64 P po (3 * k * 4 + 4)
    let v2 := pf64 P po (3 * k * 4 + 8)
    ∃ sF, RunsCall bboxProg s (bboxTripleInitNoJumpK12 ++ bboxTripleCallsNoRet) .normal sF ∧
      sF.locals 2 = some (.f64 (bboxMin v0 mn0)) ∧
      sF.locals 3 = some (.f64 (bboxMax v0 mx0)) ∧
      sF.locals 4 = some (.f64 (bboxMin v1 mn1)) ∧
      sF.locals 5 = some (.f64 (bboxMax v1 mx1)) ∧
      sF.locals 6 = some (.f64 (bboxMin v2 mn2)) ∧
      sF.locals 7 = some (.f64 (bboxMax v2 mx2)) ∧
      sF.ro = s.ro ∧
      sF.locals 0 = s.locals 0 ∧
      sF.locals 1 = s.locals 1 ∧
      sF.locals 12 = s.locals 12 ∧
      sF.mem = s.mem := by
  dsimp only
  have hi3 : (↑k * 3 % (4294967296 : Int)).toNat = 3 * k := by
    simpa [projI3, IntTy.wrap, IntTy.modulus, IntTy.u32] using projI3_eq k hk32
  let u1 : State := { s with locals := s.locals.upd 23 (.int IntTy.u32 3) }
  let u2 : State := { u1 with locals := u1.locals.upd 22 (.int IntTy.u32 (3 * k)) }
  have hc23 : StepCall bboxProg s (.const 23 (.int IntTy.u32 3)) .normal u1 := StepCall.lift StepF.const
  have hmul : StepCall bboxProg u1 (.bin 22 .mul (some IntTy.u32) 12 23) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (3 * k))
    · simpa [u1, Locals.upd] using h12in
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
      rw [hi3]
  let u3 : State := { u2 with locals := u2.locals.upd 20 (.ptr pb (po + 3 * k * 4)) }
  let u4 : State := { u3 with locals := u3.locals.upd 21 (.f32 (pf32 P po (3 * k * 4))) }
  let u5 : State := { u4 with locals := u4.locals.upd 17 (.f64 (pf64 P po (3 * k * 4))) }
  let u6 : State := { u5 with locals := u5.locals.upd 21 (.ptr pb (po + 3 * k * 4 + 4)) }
  let u7 : State := { u6 with locals := u6.locals.upd 21 (.f32 (pf32 P po (3 * k * 4 + 4))) }
  let u8 : State := { u7 with locals := u7.locals.upd 18 (.f64 (pf64 P po (3 * k * 4 + 4))) }
  let u9 : State := { u8 with locals := u8.locals.upd 21 (.ptr pb (po + 3 * k * 4 + 8)) }
  let u10 : State := { u9 with locals := u9.locals.upd 21 (.f32 (pf32 P po (3 * k * 4 + 8))) }
  let u11 : State := { u10 with locals := u10.locals.upd 19 (.f64 (pf64 P po (3 * k * 4 + 8))) }
  have hi20 : StepCall bboxProg u2 (.index 20 0 22 4) .normal u3 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := 3 * k)
      (p' := .ptr pb (po + 3 * k * 4))
    · simpa [u2, Locals.upd] using (by simp [u2, u1, Locals.upd, h0] : u2.locals 0 = some (.ptr pb po))
    · simp [u2, Locals.upd]
    · simp [Memory.ptrAddN, u2, u1, hP]
      omega
  have hl20 : StepCall bboxProg u3 (.load 21 .f32 20) .normal u4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4))
      (v := .f32 (pf32 P po (3 * k * 4)))
    · simp [u4, u3, Locals.upd]
    · have hb : po + 3 * k * 4 + 4 ≤ P.length := Nat.le_trans (by omega : po + 3 * k * 4 + 4 ≤ po + 3 * k * 4 + 12) hlen
      simp [Memory.load, readBytes, pf32, u3, u2, u1, hP, hb]
  have hc17 : StepCall bboxProg u4 (.fcast 17 .f64 21) .normal u5 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4))) (v := .f64 (pf64 P po (3 * k * 4)))
    · simp [u5, u4, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf21a : StepCall bboxProg u5 (.field 21 20 4) .normal u6 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb (po + 3 * k * 4))
      (p' := .ptr pb (po + 3 * k * 4 + 4))
    · simp [u6, u5, u4, u3, Locals.upd]
    · have hb : po + 3 * k * 4 + 4 ≤ P.length := Nat.le_trans (by omega : po + 3 * k * 4 + 4 ≤ po + 3 * k * 4 + 12) hlen
      have hm : u5.mem pb = some P := by simp [u5, u4, u3, u2, u1, hP]
      simp [Memory.ptrAddN, hm, hb]
  have hl21a : StepCall bboxProg u6 (.load 21 .f32 21) .normal u7 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4 + 4))
      (v := .f32 (pf32 P po (3 * k * 4 + 4)))
    · simp [u7, u6, Locals.upd]
    · have hb : po + 3 * k * 4 + 4 + 4 ≤ P.length := by omega
      have hm : u6.mem pb = some P := by simp [u6, u5, u4, u3, u2, u1, hP]
      simp [Memory.load, readBytes, hm]
      rw [if_pos hb]
      simp [pf32, Nat.add_assoc]
  have hc18 : StepCall bboxProg u7 (.fcast 18 .f64 21) .normal u8 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4 + 4))) (v := .f64 (pf64 P po (3 * k * 4 + 4)))
    · simp [u8, u7, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf21b : StepCall bboxProg u8 (.field 21 20 8) .normal u9 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb (po + 3 * k * 4))
      (p' := .ptr pb (po + 3 * k * 4 + 8))
    · simp [u9, u8, u7, u6, u5, u4, u3, Locals.upd]
    · have hb : po + 3 * k * 4 + 8 ≤ P.length := by omega
      have hm : u8.mem pb = some P := by simp [u8, u7, u6, u5, u4, u3, u2, u1, hP]
      simp [Memory.ptrAddN, hm, hb]
  have hl21b : StepCall bboxProg u9 (.load 21 .f32 21) .normal u10 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4 + 8))
      (v := .f32 (pf32 P po (3 * k * 4 + 8)))
    · simp [u10, u9, Locals.upd]
    · have hb : po + 3 * k * 4 + 8 + 4 ≤ P.length := by omega
      have hm : u9.mem pb = some P := by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, hP]
      simp [Memory.load, readBytes, hm]
      rw [if_pos hb]
      simp [pf32, Nat.add_assoc]
  have hc19 : StepCall bboxProg u10 (.fcast 19 .f64 21) .normal u11 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4 + 8))) (v := .f64 (pf64 P po (3 * k * 4 + 8)))
    · simp [u11, u10, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hrunLoad' : RunsCall bboxProg u2
      [.index 20 0 22 4, .load 21 .f32 20, .fcast 17 .f64 21,
       .field 21 20 4, .load 21 .f32 21, .fcast 18 .f64 21,
       .field 21 20 8, .load 21 .f32 21, .fcast 19 .f64 21] .normal u11 := by
    exact RunsCall.step hi20 (RunsCall.step hl20 (RunsCall.step hc17
      (RunsCall.step hf21a (RunsCall.step hl21a (RunsCall.step hc18
      (RunsCall.step hf21b (RunsCall.step hl21b (RunsCall.step hc19 RunsCall.nil))))))))
  have hv0 : u11.locals 17 = some (.f64 (pf64 P po (3 * k * 4))) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd]
  have hv1 : u11.locals 18 = some (.f64 (pf64 P po (3 * k * 4 + 4))) := by simp [u11, u10, u9, u8, Locals.upd]
  have hv2 : u11.locals 19 = some (.f64 (pf64 P po (3 * k * 4 + 8))) := by simp [u11, u10, Locals.upd]
  have hmemLoad : u11.mem = s.mem := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
  have hmn0 : u11.locals 2 = some (.f64 mn0) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h2]
  have hmx0 : u11.locals 3 = some (.f64 mx0) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h3]
  have hmn1 : u11.locals 4 = some (.f64 mn1) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h4]
  have hmx1 : u11.locals 5 = some (.f64 mx1) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h5]
  have hmn2 : u11.locals 6 = some (.f64 mn2) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h6]
  have hmx2 : u11.locals 7 = some (.f64 mx2) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h7]
  have hm0 := bbox_min_call_summary u11 2 17 2 (pf64 P po (3 * k * 4)) mn0 hv0 hmn0
  let s1 : State := { u11 with locals := u11.locals.upd 2 (.f64 (bboxMin (pf64 P po (3 * k * 4)) mn0)) }
  have hm0' : StepCall bboxProg u11 (.call (some 2) fid_bbox_min #[17, 2]) .normal s1 := by simpa [s1] using hm0
  have hx0 := bbox_max_call_summary s1 3 17 3 (pf64 P po (3 * k * 4)) mx0
    (by simpa [s1, Locals.upd] using hv0) (by simp [s1, Locals.upd, hmx0])
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.f64 (bboxMax (pf64 P po (3 * k * 4)) mx0)) }
  have hx0' : StepCall bboxProg s1 (.call (some 3) fid_bbox_max #[17, 3]) .normal s2 := by simpa [s2] using hx0
  have hm1 := bbox_min_call_summary s2 4 18 4 (pf64 P po (3 * k * 4 + 4)) mn1
    (by simpa [s2, s1, Locals.upd] using hv1) (by simp [s2, s1, Locals.upd, hmn1])
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.f64 (bboxMin (pf64 P po (3 * k * 4 + 4)) mn1)) }
  have hm1' : StepCall bboxProg s2 (.call (some 4) fid_bbox_min #[18, 4]) .normal s3 := by simpa [s3] using hm1
  have hx1 := bbox_max_call_summary s3 5 18 5 (pf64 P po (3 * k * 4 + 4)) mx1
    (by simpa [s3, s2, s1, Locals.upd] using hv1) (by simp [s3, s2, s1, Locals.upd, hmx1])
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.f64 (bboxMax (pf64 P po (3 * k * 4 + 4)) mx1)) }
  have hx1' : StepCall bboxProg s3 (.call (some 5) fid_bbox_max #[18, 5]) .normal s4 := by simpa [s4] using hx1
  have hm2 := bbox_min_call_summary s4 6 19 6 (pf64 P po (3 * k * 4 + 8)) mn2
    (by simpa [s4, s3, s2, s1, Locals.upd] using hv2) (by simp [s4, s3, s2, s1, Locals.upd, hmn2])
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.f64 (bboxMin (pf64 P po (3 * k * 4 + 8)) mn2)) }
  have hm2' : StepCall bboxProg s4 (.call (some 6) fid_bbox_min #[19, 6]) .normal s5 := by simpa [s5] using hm2
  have hx2 := bbox_max_call_summary s5 7 19 7 (pf64 P po (3 * k * 4 + 8)) mx2
    (by simpa [s5, s4, s3, s2, s1, Locals.upd] using hv2) (by simp [s5, s4, s3, s2, s1, Locals.upd, hmx2])
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.f64 (bboxMax (pf64 P po (3 * k * 4 + 8)) mx2)) }
  have hx2' : StepCall bboxProg s5 (.call (some 7) fid_bbox_max #[19, 7]) .normal s6 := by simpa [s6] using hx2
  have hrun : RunsCall bboxProg s (bboxTripleInitNoJumpK12 ++ bboxTripleCallsNoRet) .normal s6 := by
    unfold bboxTripleInitNoJumpK12 bboxTripleCallsNoRet
    exact RunsCall.step hc23 (RunsCall.step hmul (RunsCall.append_normal hrunLoad'
      (RunsCall.step hm0' (RunsCall.step hx0' (RunsCall.step hm1'
      (RunsCall.step hx1' (RunsCall.step hm2' (RunsCall.step hx2' RunsCall.nil))))))))
  refine ⟨s6, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · rfl
  · simp [s6, s5, s4, s3, s2, s1, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
  · simpa [s6, s5, s4, s3, s2, s1] using hmemLoad


theorem bbox_update_triple_refines
    (s : State) (pb po k mn0 mx0 mn1 mx1 mn2 mx2 : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 k))
    (h2 : s.locals 2 = some (.f64 mn0))
    (h3 : s.locals 3 = some (.f64 mx0))
    (h4 : s.locals 4 = some (.f64 mn1))
    (h5 : s.locals 5 = some (.f64 mx1))
    (h6 : s.locals 6 = some (.f64 mn2))
    (h7 : s.locals 7 = some (.f64 mx2))
    (hP : s.mem pb = some P)
    (hlen : po + 3 * k * 4 + 12 ≤ P.length)
    (hk32 : 3 * k < 2 ^ 32)
    (hro : s.ro = false) :
    let v0 := pf64 P po (3 * k * 4)
    let v1 := pf64 P po (3 * k * 4 + 4)
    let v2 := pf64 P po (3 * k * 4 + 8)
    ∃ sF, BlockRunsCall bboxProg s bboxUpdateTriple 0 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (bboxMin v0 mn0)) ∧
      sF.locals 3 = some (.f64 (bboxMax v0 mx0)) ∧
      sF.locals 4 = some (.f64 (bboxMin v1 mn1)) ∧
      sF.locals 5 = some (.f64 (bboxMax v1 mx1)) ∧
      sF.locals 6 = some (.f64 (bboxMin v2 mn2)) ∧
      sF.locals 7 = some (.f64 (bboxMax v2 mx2)) ∧
      sF.mem = s.mem := by
  dsimp only
  have hi3 : (↑k * 3 % (4294967296 : Int)).toNat = 3 * k := by
    simpa [projI3, IntTy.wrap, IntTy.modulus, IntTy.u32] using projI3_eq k hk32
  let u1 : State := { s with locals := s.locals.upd 23 (.int IntTy.u32 3) }
  let u2 : State := { u1 with locals := u1.locals.upd 22 (.int IntTy.u32 (3 * k)) }
  have hc23 : StepCall bboxProg s (.const 23 (.int IntTy.u32 3)) .normal u1 := StepCall.lift StepF.const
  have hmul : StepCall bboxProg u1 (.bin 22 .mul (some IntTy.u32) 1 23) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (3 * k))
    · simpa [u1, Locals.upd] using h1
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
      rw [hi3]
  let u3 : State := { u2 with locals := u2.locals.upd 20 (.ptr pb (po + 3 * k * 4)) }
  let u4 : State := { u3 with locals := u3.locals.upd 21 (.f32 (pf32 P po (3 * k * 4))) }
  let u5 : State := { u4 with locals := u4.locals.upd 17 (.f64 (pf64 P po (3 * k * 4))) }
  let u6 : State := { u5 with locals := u5.locals.upd 21 (.ptr pb (po + 3 * k * 4 + 4)) }
  let u7 : State := { u6 with locals := u6.locals.upd 21 (.f32 (pf32 P po (3 * k * 4 + 4))) }
  let u8 : State := { u7 with locals := u7.locals.upd 18 (.f64 (pf64 P po (3 * k * 4 + 4))) }
  let u9 : State := { u8 with locals := u8.locals.upd 21 (.ptr pb (po + 3 * k * 4 + 8)) }
  let u10 : State := { u9 with locals := u9.locals.upd 21 (.f32 (pf32 P po (3 * k * 4 + 8))) }
  let u11 : State := { u10 with locals := u10.locals.upd 19 (.f64 (pf64 P po (3 * k * 4 + 8))) }
  have hi20 : StepCall bboxProg u2 (.index 20 0 22 4) .normal u3 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := 3 * k)
      (p' := .ptr pb (po + 3 * k * 4))
    · simpa [u2, Locals.upd] using (by simp [u2, u1, Locals.upd, h0] : u2.locals 0 = some (.ptr pb po))
    · simp [u2, Locals.upd]
    · simp [Memory.ptrAddN, u2, u1, hP]
      omega
  have hl20 : StepCall bboxProg u3 (.load 21 .f32 20) .normal u4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4))
      (v := .f32 (pf32 P po (3 * k * 4)))
    · simp [u4, u3, Locals.upd]
    · have hb : po + 3 * k * 4 + 4 ≤ P.length := Nat.le_trans (by omega : po + 3 * k * 4 + 4 ≤ po + 3 * k * 4 + 12) hlen
      simp [Memory.load, readBytes, pf32, u3, u2, u1, hP, hb]
  have hc17 : StepCall bboxProg u4 (.fcast 17 .f64 21) .normal u5 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4))) (v := .f64 (pf64 P po (3 * k * 4)))
    · simp [u5, u4, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf21a : StepCall bboxProg u5 (.field 21 20 4) .normal u6 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb (po + 3 * k * 4))
      (p' := .ptr pb (po + 3 * k * 4 + 4))
    · simp [u6, u5, u4, u3, Locals.upd]
    · have hb : po + 3 * k * 4 + 4 ≤ P.length := Nat.le_trans (by omega : po + 3 * k * 4 + 4 ≤ po + 3 * k * 4 + 12) hlen
      have hm : u5.mem pb = some P := by simp [u5, u4, u3, u2, u1, hP]
      simp [Memory.ptrAddN, hm, hb]
  have hl21a : StepCall bboxProg u6 (.load 21 .f32 21) .normal u7 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4 + 4))
      (v := .f32 (pf32 P po (3 * k * 4 + 4)))
    · simp [u7, u6, Locals.upd]
    · have hb : po + 3 * k * 4 + 4 + 4 ≤ P.length := by omega
      have hm : u6.mem pb = some P := by simp [u6, u5, u4, u3, u2, u1, hP]
      simp [Memory.load, readBytes, hm]
      rw [if_pos hb]
      simp [pf32, Nat.add_assoc]
  have hc18 : StepCall bboxProg u7 (.fcast 18 .f64 21) .normal u8 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4 + 4))) (v := .f64 (pf64 P po (3 * k * 4 + 4)))
    · simp [u8, u7, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf21b : StepCall bboxProg u8 (.field 21 20 8) .normal u9 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb (po + 3 * k * 4))
      (p' := .ptr pb (po + 3 * k * 4 + 8))
    · simp [u9, u8, u7, u6, u5, u4, u3, Locals.upd]
    · have hb : po + 3 * k * 4 + 8 ≤ P.length := by omega
      have hm : u8.mem pb = some P := by simp [u8, u7, u6, u5, u4, u3, u2, u1, hP]
      simp [Memory.ptrAddN, hm, hb]
  have hl21b : StepCall bboxProg u9 (.load 21 .f32 21) .normal u10 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4 + 8))
      (v := .f32 (pf32 P po (3 * k * 4 + 8)))
    · simp [u10, u9, Locals.upd]
    · have hb : po + 3 * k * 4 + 8 + 4 ≤ P.length := by omega
      have hm : u9.mem pb = some P := by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, hP]
      simp [Memory.load, readBytes, hm]
      rw [if_pos hb]
      simp [pf32, Nat.add_assoc]
  have hc19 : StepCall bboxProg u10 (.fcast 19 .f64 21) .normal u11 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4 + 8))) (v := .f64 (pf64 P po (3 * k * 4 + 8)))
    · simp [u11, u10, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hjump1 : StepCall bboxProg u11 (.jump 1) (.jump 1) u11 := StepCall.lift (StepF.jump (target := 1))
  have hrunLoad' : RunsCall bboxProg u2
      [.index 20 0 22 4, .load 21 .f32 20, .fcast 17 .f64 21,
       .field 21 20 4, .load 21 .f32 21, .fcast 18 .f64 21,
       .field 21 20 8, .load 21 .f32 21, .fcast 19 .f64 21] .normal u11 := by
    exact RunsCall.step hi20 (RunsCall.step hl20 (RunsCall.step hc17
      (RunsCall.step hf21a (RunsCall.step hl21a (RunsCall.step hc18
      (RunsCall.step hf21b (RunsCall.step hl21b (RunsCall.step hc19 RunsCall.nil))))))))
  have hv0 : u11.locals 17 = some (.f64 (pf64 P po (3 * k * 4))) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd]
  have hv1 : u11.locals 18 = some (.f64 (pf64 P po (3 * k * 4 + 4))) := by simp [u11, u10, u9, u8, Locals.upd]
  have hv2 : u11.locals 19 = some (.f64 (pf64 P po (3 * k * 4 + 8))) := by simp [u11, u10, Locals.upd]
  have hmemLoad : u11.mem = s.mem := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
  have hmn0 : u11.locals 2 = some (.f64 mn0) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h2]
  have hmx0 : u11.locals 3 = some (.f64 mx0) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h3]
  have hmn1 : u11.locals 4 = some (.f64 mn1) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h4]
  have hmx1 : u11.locals 5 = some (.f64 mx1) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h5]
  have hmn2 : u11.locals 6 = some (.f64 mn2) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h6]
  have hmx2 : u11.locals 7 = some (.f64 mx2) := by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h7]
  have hm0 := bbox_min_call_summary u11 2 17 2 (pf64 P po (3 * k * 4)) mn0 hv0 hmn0
  let s1 : State := { u11 with locals := u11.locals.upd 2 (.f64 (bboxMin (pf64 P po (3 * k * 4)) mn0)) }
  have hm0' : StepCall bboxProg u11 (.call (some 2) fid_bbox_min #[17, 2]) .normal s1 := by simpa [s1] using hm0
  have hx0 := bbox_max_call_summary s1 3 17 3 (pf64 P po (3 * k * 4)) mx0
    (by simpa [s1, Locals.upd] using hv0) (by simp [s1, Locals.upd, hmx0])
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.f64 (bboxMax (pf64 P po (3 * k * 4)) mx0)) }
  have hx0' : StepCall bboxProg s1 (.call (some 3) fid_bbox_max #[17, 3]) .normal s2 := by simpa [s2] using hx0
  have hm1 := bbox_min_call_summary s2 4 18 4 (pf64 P po (3 * k * 4 + 4)) mn1
    (by simpa [s2, s1, Locals.upd] using hv1) (by simp [s2, s1, Locals.upd, hmn1])
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.f64 (bboxMin (pf64 P po (3 * k * 4 + 4)) mn1)) }
  have hm1' : StepCall bboxProg s2 (.call (some 4) fid_bbox_min #[18, 4]) .normal s3 := by simpa [s3] using hm1
  have hx1 := bbox_max_call_summary s3 5 18 5 (pf64 P po (3 * k * 4 + 4)) mx1
    (by simpa [s3, s2, s1, Locals.upd] using hv1) (by simp [s3, s2, s1, Locals.upd, hmx1])
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.f64 (bboxMax (pf64 P po (3 * k * 4 + 4)) mx1)) }
  have hx1' : StepCall bboxProg s3 (.call (some 5) fid_bbox_max #[18, 5]) .normal s4 := by simpa [s4] using hx1
  have hm2 := bbox_min_call_summary s4 6 19 6 (pf64 P po (3 * k * 4 + 8)) mn2
    (by simpa [s4, s3, s2, s1, Locals.upd] using hv2) (by simp [s4, s3, s2, s1, Locals.upd, hmn2])
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.f64 (bboxMin (pf64 P po (3 * k * 4 + 8)) mn2)) }
  have hm2' : StepCall bboxProg s4 (.call (some 6) fid_bbox_min #[19, 6]) .normal s5 := by simpa [s5] using hm2
  have hx2 := bbox_max_call_summary s5 7 19 7 (pf64 P po (3 * k * 4 + 8)) mx2
    (by simpa [s5, s4, s3, s2, s1, Locals.upd] using hv2) (by simp [s5, s4, s3, s2, s1, Locals.upd, hmx2])
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.f64 (bboxMax (pf64 P po (3 * k * 4 + 8)) mx2)) }
  have hx2' : StepCall bboxProg s5 (.call (some 7) fid_bbox_max #[19, 7]) .normal s6 := by simpa [s6] using hx2
  have hret : StepCall bboxProg s6 (.ret none) (.ret none) s6 := StepCall.lift StepF.retNone
  have hrunInit : RunsCall bboxProg s (bboxUpdateTriple.block 0) (.jump 1) u11 := by
    rw [bboxUpdateTriple_eq0]
    unfold bboxTripleInit
    exact RunsCall.step hc23 (RunsCall.step hmul (RunsCall.append_normal hrunLoad'
      (RunsCall.stop hjump1 (by simp))))
  have hrunBody : RunsCall bboxProg u11 (bboxUpdateTriple.block 1) (.ret none) s6 := by
    rw [bboxUpdateTriple_eq1]
    unfold bboxTripleBody
    exact RunsCall.step hm0' (RunsCall.step hx0' (RunsCall.step hm1'
      (RunsCall.step hx1' (RunsCall.step hm2' (RunsCall.step hx2'
      (RunsCall.stop hret (by simp)))))))
  have hrun : BlockRunsCall bboxProg s bboxUpdateTriple 0 (.ret none) s6 :=
    BlockRunsCall.jump hrunInit (BlockRunsCall.ret hrunBody)
  refine ⟨s6, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simpa [s6, s5, s4, s3, s2, s1] using hmemLoad



/-! Full bbox min/max loop. -/

def bboxFoldMin (P : Block) (po coord : Nat) : Nat → Nat → Nat
  | 0, mn => mn
  | k + 1, mn => bboxMin (pf64 P po (3 * k * 4 + coord * 4))
      (bboxFoldMin P po coord k mn)

def bboxFoldMax (P : Block) (po coord : Nat) : Nat → Nat → Nat
  | 0, mx => mx
  | k + 1, mx => bboxMax (pf64 P po (3 * k * 4 + coord * 4))
      (bboxFoldMax P po coord k mx)

def bboxLoopInit : List Instr := [
  .field 8 0 0, .load 9 .f32 8, .fcast 2 .f64 9, .fcast 3 .f64 9,
  .field 8 0 4, .load 9 .f32 8, .fcast 4 .f64 9, .fcast 5 .f64 9,
  .field 8 0 8, .load 9 .f32 8, .fcast 6 .f64 9, .fcast 7 .f64 9,
  .const 12 (.int IntTy.u32 0), .jump 1]

def bboxLoopTest : List Instr := [
  .bin 41 .lt (some IntTy.u32) 12 1, .branch 41 2 3]

def bboxLoopTail : List Instr := [
  .const 42 (.int IntTy.u32 1),
  .bin 12 .add (some IntTy.u32) 12 42,
  .jump 1]

def bboxLoopBody : List Instr :=
  bboxTripleInitNoJumpK12 ++ bboxTripleCallsNoRet ++ bboxLoopTail

def bboxLoop : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    bboxLoopInit.toArray,
    bboxLoopTest.toArray,
    bboxLoopBody.toArray,
    [.ret none].toArray
  ]

theorem bboxLoop_eq0 : bboxLoop.block 0 = bboxLoopInit := rfl
theorem bboxLoop_eq1 : bboxLoop.block 1 = bboxLoopTest := rfl
theorem bboxLoop_eq2 : bboxLoop.block 2 = bboxLoopBody := rfl
theorem bboxLoop_eq3 : bboxLoop.block 3 = [.ret none] := rfl

theorem bbox_loop_build
    (m n k : Nat) (s : State) (pb po : Nat) (P : Block)
    (hk : k + m = n)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hmn0 : s.locals 2 = some (.f64 (bboxFoldMin P po 0 k (pf64 P po 0))))
    (hmx0 : s.locals 3 = some (.f64 (bboxFoldMax P po 0 k (pf64 P po 0))))
    (hmn1 : s.locals 4 = some (.f64 (bboxFoldMin P po 1 k (pf64 P po 4))))
    (hmx1 : s.locals 5 = some (.f64 (bboxFoldMax P po 1 k (pf64 P po 4))))
    (hmn2 : s.locals 6 = some (.f64 (bboxFoldMin P po 2 k (pf64 P po 8))))
    (hmx2 : s.locals 7 = some (.f64 (bboxFoldMax P po 2 k (pf64 P po 8))))
    (hP : s.mem pb = some P)
    (hlenP : po + 12 * n ≤ P.length)
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall bboxProg s bboxLoop 1 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (bboxFoldMin P po 0 n (pf64 P po 0))) ∧
      sF.locals 3 = some (.f64 (bboxFoldMax P po 0 n (pf64 P po 0))) ∧
      sF.locals 4 = some (.f64 (bboxFoldMin P po 1 n (pf64 P po 4))) ∧
      sF.locals 5 = some (.f64 (bboxFoldMax P po 1 n (pf64 P po 4))) ∧
      sF.locals 6 = some (.f64 (bboxFoldMin P po 2 n (pf64 P po 8))) ∧
      sF.locals 7 = some (.f64 (bboxFoldMax P po 2 n (pf64 P po 8))) ∧
      sF.mem = s.mem := by
  induction m generalizing s k with
  | zero =>
      have hk0 : k = n := by omega
      let u1 : State := { s with locals := s.locals.upd 41 (.int IntTy.i32 0) }
      have hlt : StepCall bboxProg s (.bin 41 .lt (some IntTy.u32) 12 1) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 0)
        · exact h12
        · simpa [u1, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hk0]
      have hbr : StepCall bboxProg u1 (.branch 41 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall bboxProg s (bboxLoop.block 1) (.jump 3) u1 := by
        rw [bboxLoop_eq1]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hret : StepCall bboxProg u1 (.ret none) (.ret none) u1 := StepCall.lift StepF.retNone
      have hrunRet : RunsCall bboxProg u1 (bboxLoop.block 3) (.ret none) u1 := by
        rw [bboxLoop_eq3]
        exact RunsCall.stop hret (by simp)
      refine ⟨u1, BlockRunsCall.jump htest (BlockRunsCall.ret hrunRet), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hk0]
        simpa [u1, Locals.upd] using hmn0
      · rw [← hk0]
        simpa [u1, Locals.upd] using hmx0
      · rw [← hk0]
        simpa [u1, Locals.upd] using hmn1
      · rw [← hk0]
        simpa [u1, Locals.upd] using hmx1
      · rw [← hk0]
        simpa [u1, Locals.upd] using hmn2
      · rw [← hk0]
        simpa [u1, Locals.upd] using hmx2
      · simp [u1]
  | succ m ih =>
      have hklt : k < n := by omega
      let u1 : State := { s with locals := s.locals.upd 41 (.int IntTy.i32 1) }
      have hlt : StepCall bboxProg s (.bin 41 .lt (some IntTy.u32) 12 1) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 1)
        · exact h12
        · simpa [u1, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hklt]
      have hbr : StepCall bboxProg u1 (.branch 41 2 3) (.jump 2) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall bboxProg s (bboxLoop.block 1) (.jump 2) u1 := by
        rw [bboxLoop_eq1]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hlenPk : po + 3 * k * 4 + 12 ≤ P.length := by omega
      obtain ⟨sB, hrunB, hm0v, hx0v, hm1v, hx1v, hm2v, hx2v, hroBrel,
        hl0, hl1, hl12, hmemB⟩ :=
        bbox_triple_noret_refines u1 pb po k
          (bboxFoldMin P po 0 k (pf64 P po 0))
          (bboxFoldMax P po 0 k (pf64 P po 0))
          (bboxFoldMin P po 1 k (pf64 P po 4))
          (bboxFoldMax P po 1 k (pf64 P po 4))
          (bboxFoldMin P po 2 k (pf64 P po 8))
          (bboxFoldMax P po 2 k (pf64 P po 8)) P
          (by simpa [u1, Locals.upd] using h0)
          (by simpa [u1, Locals.upd] using h12)
          (by simpa [u1, Locals.upd] using hmn0)
          (by simpa [u1, Locals.upd] using hmx0)
          (by simpa [u1, Locals.upd] using hmn1)
          (by simpa [u1, Locals.upd] using hmx1)
          (by simpa [u1, Locals.upd] using hmn2)
          (by simpa [u1, Locals.upd] using hmx2)
          (by simpa [u1] using hP)
          hlenPk (by omega) (by simp [u1, hro])
      let t1 : State := { sB with locals := sB.locals.upd 42 (.int IntTy.u32 1) }
      let t2 : State := { t1 with locals := t1.locals.upd 12 (.int IntTy.u32 (k + 1)) }
      have hc42 : StepCall bboxProg sB (.const 42 (.int IntTy.u32 1)) .normal t1 := StepCall.lift StepF.const
      have hadd : StepCall bboxProg t1 (.bin 12 .add (some IntTy.u32) 12 42) .normal t2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (k + 1))
        · have h12u1 : u1.locals 12 = some (.int IntTy.u32 k) := by simpa [u1, Locals.upd] using h12
          have h12B : sB.locals 12 = some (.int IntTy.u32 k) := by rw [hl12]; exact h12u1
          simpa [t1, Locals.upd] using h12B
        · simp [t1, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
          simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using wrap_u32_succ k (by omega : k + 1 < 2 ^ 32)
      have hj : StepCall bboxProg t2 (.jump 1) (.jump 1) t2 := StepCall.lift (StepF.jump (target := 1))
      have htail : RunsCall bboxProg sB bboxLoopTail (.jump 1) t2 := by
        unfold bboxLoopTail
        exact RunsCall.step hc42 (RunsCall.step hadd (RunsCall.stop hj (by simp)))
      have hrunBody : RunsCall bboxProg u1 (bboxLoop.block 2) (.jump 1) t2 := by
        rw [bboxLoop_eq2]
        unfold bboxLoopBody
        exact RunsCall.append_normal hrunB htail
      have h0B : sB.locals 0 = some (.ptr pb po) := by rw [hl0]; simpa [u1, Locals.upd] using h0
      have h1B : sB.locals 1 = some (.int IntTy.u32 n) := by rw [hl1]; simpa [u1, Locals.upd] using h1
      have h0t : t2.locals 0 = some (.ptr pb po) := by simpa [t2, t1, Locals.upd] using h0B
      have h1t : t2.locals 1 = some (.int IntTy.u32 n) := by simpa [t2, t1, Locals.upd] using h1B
      have h12t : t2.locals 12 = some (.int IntTy.u32 (k + 1)) := by simp [t2, Locals.upd]
      have hm0t : t2.locals 2 = some (.f64 (bboxFoldMin P po 0 (k + 1) (pf64 P po 0))) := by
        simpa [bboxFoldMin, t2, t1, Locals.upd] using hm0v
      have hx0t : t2.locals 3 = some (.f64 (bboxFoldMax P po 0 (k + 1) (pf64 P po 0))) := by
        simpa [bboxFoldMax, t2, t1, Locals.upd] using hx0v
      have hm1t : t2.locals 4 = some (.f64 (bboxFoldMin P po 1 (k + 1) (pf64 P po 4))) := by
        simpa [bboxFoldMin, t2, t1, Locals.upd] using hm1v
      have hx1t : t2.locals 5 = some (.f64 (bboxFoldMax P po 1 (k + 1) (pf64 P po 4))) := by
        simpa [bboxFoldMax, t2, t1, Locals.upd] using hx1v
      have hm2t : t2.locals 6 = some (.f64 (bboxFoldMin P po 2 (k + 1) (pf64 P po 8))) := by
        simpa [bboxFoldMin, t2, t1, Locals.upd] using hm2v
      have hx2t : t2.locals 7 = some (.f64 (bboxFoldMax P po 2 (k + 1) (pf64 P po 8))) := by
        simpa [bboxFoldMax, t2, t1, Locals.upd] using hx2v
      have hPB : sB.mem pb = some P := by rw [hmemB]; simpa [u1] using hP
      have hPt : t2.mem pb = some P := by simpa [t2, t1] using hPB
      have hroU : u1.ro = false := by simp [u1, hro]
      have hroB : sB.ro = false := by rw [hroBrel]; exact hroU
      have hrot : t2.ro = false := by simpa [t2, t1] using hroB
      have hk' : (k + 1) + m = n := by omega
      obtain ⟨sF, hrunRest, hm0F, hx0F, hm1F, hx1F, hm2F, hx2F, hmemF⟩ :=
        ih (k + 1) t2 hk' h0t h1t h12t hm0t hx0t hm1t hx1t hm2t hx2t
          hPt hrot
      refine ⟨sF, BlockRunsCall.jump htest (BlockRunsCall.jump hrunBody hrunRest),
        hm0F, hx0F, hm1F, hx1F, hm2F, hx2F, ?_⟩
      rw [hmemF]
      have ht : t2.mem = sB.mem := by simp [t2, t1]
      rw [ht]
      exact hmemB

theorem bbox_loop_refines
    (s : State) (pb po n : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hP : s.mem pb = some P)
    (hlenP : po + 12 * n ≤ P.length)
    (hn3 : 3 ≤ n)
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall bboxProg s bboxLoop 0 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (bboxFoldMin P po 0 n (pf64 P po 0))) ∧
      sF.locals 3 = some (.f64 (bboxFoldMax P po 0 n (pf64 P po 0))) ∧
      sF.locals 4 = some (.f64 (bboxFoldMin P po 1 n (pf64 P po 4))) ∧
      sF.locals 5 = some (.f64 (bboxFoldMax P po 1 n (pf64 P po 4))) ∧
      sF.locals 6 = some (.f64 (bboxFoldMin P po 2 n (pf64 P po 8))) ∧
      sF.locals 7 = some (.f64 (bboxFoldMax P po 2 n (pf64 P po 8))) ∧
      sF.mem = s.mem := by
  have hlen0 : po + 12 ≤ P.length := by omega
  let u1 : State := { s with locals := s.locals.upd 8 (.ptr pb po) }
  let u2 : State := { u1 with locals := u1.locals.upd 9 (.f32 (pf32 P po 0)) }
  let u3 : State := { u2 with locals := u2.locals.upd 2 (.f64 (pf64 P po 0)) }
  let u4 : State := { u3 with locals := u3.locals.upd 3 (.f64 (pf64 P po 0)) }
  let u5 : State := { u4 with locals := u4.locals.upd 8 (.ptr pb (po + 4)) }
  let u6 : State := { u5 with locals := u5.locals.upd 9 (.f32 (pf32 P po 4)) }
  let u7 : State := { u6 with locals := u6.locals.upd 4 (.f64 (pf64 P po 4)) }
  let u8u : State := { u7 with locals := u7.locals.upd 5 (.f64 (pf64 P po 4)) }
  let u9 : State := { u8u with locals := u8u.locals.upd 8 (.ptr pb (po + 8)) }
  let u10 : State := { u9 with locals := u9.locals.upd 9 (.f32 (pf32 P po 8)) }
  let u11 : State := { u10 with locals := u10.locals.upd 6 (.f64 (pf64 P po 8)) }
  let u12 : State := { u11 with locals := u11.locals.upd 7 (.f64 (pf64 P po 8)) }
  let u13 : State := { u12 with locals := u12.locals.upd 12 (.int IntTy.u32 0) }
  have hf0 : StepCall bboxProg s (.field 8 0 0) .normal u1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb po)
    · exact h0
    · simp [Memory.ptrAddN, hP, hlen0]
      omega
  have hl0 : StepCall bboxProg u1 (.load 9 .f32 8) .normal u2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb po) (v := .f32 (pf32 P po 0))
    · simp [u2, u1, Locals.upd]
    · have hb : po + 4 ≤ P.length := by omega
      simp [Memory.load, readBytes, pf32, u1, hP, hb]
  have hc2 : StepCall bboxProg u2 (.fcast 2 .f64 9) .normal u3 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 0)) (v := .f64 (pf64 P po 0))
    · simp [u3, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hc3 : StepCall bboxProg u3 (.fcast 3 .f64 9) .normal u4 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 0)) (v := .f64 (pf64 P po 0))
    · simp [u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf4 : StepCall bboxProg u4 (.field 8 0 4) .normal u5 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 4))
    · simpa [u4, u3, u2, u1, Locals.upd] using h0
    · simp [u5, u4, u3, u2, u1, Memory.ptrAddN, hP, hlen0]
      omega
  have hl4 : StepCall bboxProg u5 (.load 9 .f32 8) .normal u6 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 4)) (v := .f32 (pf32 P po 4))
    · simp [u6, u5, Locals.upd]
    · have hb : po + 4 + 4 ≤ P.length := by omega
      simp [Memory.load, readBytes, pf32, u5, u4, u3, u2, u1, hP, hb]
  have hc4 : StepCall bboxProg u6 (.fcast 4 .f64 9) .normal u7 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 4)) (v := .f64 (pf64 P po 4))
    · simp [u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hc5 : StepCall bboxProg u7 (.fcast 5 .f64 9) .normal u8u := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 4)) (v := .f64 (pf64 P po 4))
    · simp [u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf8 : StepCall bboxProg u8u (.field 8 0 8) .normal u9 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 8))
    · simpa [u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h0
    · simp [u9, u8u, u7, u6, u5, u4, u3, u2, u1, Memory.ptrAddN, hP, hlen0]
      omega
  have hl8 : StepCall bboxProg u9 (.load 9 .f32 8) .normal u10 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 8)) (v := .f32 (pf32 P po 8))
    · simp [u10, u9, Locals.upd]
    · have hb : po + 8 + 4 ≤ P.length := by omega
      simp [Memory.load, readBytes, pf32, u9, u8u, u7, u6, u5, u4, u3, u2, u1, hP, hb]
  have hc6 : StepCall bboxProg u10 (.fcast 6 .f64 9) .normal u11 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 8)) (v := .f64 (pf64 P po 8))
    · simp [u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hc7 : StepCall bboxProg u11 (.fcast 7 .f64 9) .normal u12 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 8)) (v := .f64 (pf64 P po 8))
    · simp [u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hc12 : StepCall bboxProg u12 (.const 12 (.int IntTy.u32 0)) .normal u13 := StepCall.lift StepF.const
  have hj : StepCall bboxProg u13 (.jump 1) (.jump 1) u13 := StepCall.lift (StepF.jump (target := 1))
  have hinit : RunsCall bboxProg s (bboxLoop.block 0) (.jump 1) u13 := by
    rw [bboxLoop_eq0]
    unfold bboxLoopInit
    exact RunsCall.step hf0 (RunsCall.step hl0 (RunsCall.step hc2 (RunsCall.step hc3
      (RunsCall.step hf4 (RunsCall.step hl4 (RunsCall.step hc4 (RunsCall.step hc5
      (RunsCall.step hf8 (RunsCall.step hl8 (RunsCall.step hc6 (RunsCall.step hc7
      (RunsCall.step hc12 (RunsCall.stop hj (by simp))))))))))))))
  obtain ⟨sF, hrun, hm0, hx0, hm1, hx1, hm2, hx2, hmem⟩ :=
    bbox_loop_build n n 0 u13 pb po P (by omega)
      (by simp [u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h0])
      (by simpa [u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h1)
      (by simp [u13, Locals.upd])
      (by simp [bboxFoldMin, bboxFoldMax, u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd])
      (by simp [bboxFoldMin, bboxFoldMax, u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd])
      (by simp [bboxFoldMin, bboxFoldMax, u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd])
      (by simp [bboxFoldMin, bboxFoldMax, u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd])
      (by simp [bboxFoldMin, bboxFoldMax, u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd])
      (by simp [bboxFoldMin, bboxFoldMax, u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, Locals.upd])
      (by simpa [u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1] using hP)
      hlenP hn32 hprod (by simp [u13, u12, u11, u10, u9, u8u, u7, u6, u5, u4, u3, u2, u1, hro])
  refine ⟨sF, BlockRunsCall.jump hinit hrun, hm0, hx0, hm1, hx1, hm2, hx2, ?_⟩
  rw [hmem]

end Obj.C0
