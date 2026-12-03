import Obj.C0.BBoxFallback2
import Obj.C0.ProjectionLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Fallback p2d write slice

One iteration of the fallback loop that writes the two 2D coordinates
according to the selected drop axis. Registers mirror the projection loop so
the existing store refinement can be reused: reg 12 = k, reg 23 = x,
reg 27 = y, reg 2 = p2d pointer.
-/

def fbX (P : Block) (po k cx cy cz drop : Nat) : Nat :=
  match drop with
  | 0 => nwSub (pf64 P po (3 * k * 4 + 4)) cy
  | 1 => nwSub (pf64 P po (3 * k * 4)) cx
  | _ => nwSub (pf64 P po (3 * k * 4)) cx

def fbY (P : Block) (po k cx cy cz drop : Nat) : Nat :=
  match drop with
  | 0 => nwSub (pf64 P po (3 * k * 4 + 8)) cz
  | 1 => nwSub (pf64 P po (3 * k * 4 + 8)) cz
  | _ => nwSub (pf64 P po (3 * k * 4 + 4)) cy

def fbLoadTriple : List Instr :=
  [.index 13 0 33 4,
   .load 40 .f32 13, .fcast 14 .f64 40,
   .field 40 13 4,
   .load 40 .f32 40, .fcast 15 .f64 40,
   .field 40 13 8,
   .load 40 .f32 40, .fcast 16 .f64 40]

def fbInit : List Instr :=
  [.const 34 (.int IntTy.u32 3), .bin 33 .mul (some IntTy.u32) 12 34] ++
  fbLoadTriple ++
  [.const 41 (.int IntTy.u32 0), .bin 42 .eq (some IntTy.u32) 6 41,
   .branch 42 1 2]

def fbDrop0 : List Instr :=
  [.fbin 23 .sub .f64 15 4,
   .fbin 27 .sub .f64 16 5,
   .jump 5]

def fbTest2 : List Instr :=
  [.const 43 (.int IntTy.u32 2),
   .bin 44 .eq (some IntTy.u32) 6 43,
   .branch 44 3 4]

def fbDrop2 : List Instr :=
  [.fbin 23 .sub .f64 14 3,
   .fbin 27 .sub .f64 15 4,
   .jump 5]

def fbDrop1 : List Instr :=
  [.fbin 23 .sub .f64 14 3,
   .fbin 27 .sub .f64 16 5,
   .jump 5]

def fbStore : List Instr := projectIterStoreNoRet ++ [.ret none]

def fallbackIter : Func where
  params := #[0, 2, 3, 4, 5, 6, 12]
  entry := 0
  blocks := #[
    fbInit.toArray,
    fbDrop0.toArray,
    fbTest2.toArray,
    fbDrop2.toArray,
    fbDrop1.toArray,
    fbStore.toArray
  ]

theorem fallbackIter_eq0 : fallbackIter.block 0 = fbInit := rfl
theorem fallbackIter_eq1 : fallbackIter.block 1 = fbDrop0 := rfl
theorem fallbackIter_eq2 : fallbackIter.block 2 = fbTest2 := rfl
theorem fallbackIter_eq3 : fallbackIter.block 3 = fbDrop2 := rfl
theorem fallbackIter_eq4 : fallbackIter.block 4 = fbDrop1 := rfl
theorem fallbackIter_eq5 : fallbackIter.block 5 = fbStore := rfl

/-! Finish: store x/y from regs 23/27 via the projection store refinement. -/
theorem fb_store_finish (s : State) (wb wo k x y : Nat) (W : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (h23 : s.locals 23 = some (.f64 x))
    (h27 : s.locals 27 = some (.f64 y))
    (hW : s.mem wb = some W)
    (hlen0 : wo + 2 * k * 8 + 8 ≤ W.length)
    (hlen1 : wo + (2 * k + 1) * 8 + 8 ≤ W.length)
    (hk2 : 2 * k < 2 ^ 32)
    (hk2p : 2 * k + 1 < 2 ^ 32)
    (hro : s.ro = false) :
    let W1 := splice W (wo + 2 * k * 8) (encodeLE 8 x)
    let W2 := splice W1 (wo + (2 * k + 1) * 8) (encodeLE 8 y)
    ∃ sF, RunsCall prog s fbStore (.ret none) sF ∧
      sF.mem wb = some W2 ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  dsimp only
  have hW0' : wo + projTwoK k * 8 + 8 ≤ W.length := by
    simpa [projTwoK_eq k hk2] using hlen0
  have hW1' : wo + projTwoK1 k * 8 + 8 ≤ W.length := by
    simpa [projTwoK1_eq k hk2p] using hlen1
  obtain ⟨sF, hstore, hmemW, _, _, _, hmemOther, _⟩ :=
    project_store_refines s wb wo k x y W h2 h12 hW h23 h27
      hW0' hW1' hk2 hk2p hro
  have hret : StepCall prog sF (.ret none) (.ret none) sF := StepCall.lift StepF.retNone
  refine ⟨sF, RunsCall.append_normal hstore (RunsCall.stop hret (by simp)), ?_, ?_⟩
  · simpa [projTwoK_eq k hk2, projTwoK1_eq k hk2p] using hmemW
  · intro b hb
    exact hmemOther b hb

theorem fb_iter_refines
    (s : State) (pb po wb wo k cx cy cz drop : Nat) (P W : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.int IntTy.u32 drop))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hW : s.mem wb = some W)
    (hlenP : po + 3 * k * 4 + 12 ≤ P.length)
    (hlenW0 : wo + 2 * k * 8 + 8 ≤ W.length)
    (hlenW1 : wo + (2 * k + 1) * 8 + 8 ≤ W.length)
    (hk3 : 3 * k < 2 ^ 32)
    (hk2 : 2 * k < 2 ^ 32)
    (hk2p : 2 * k + 1 < 2 ^ 32)
    (hd : drop < 3)
    (hro : s.ro = false) :
    let x := fbX P po k cx cy cz drop
    let y := fbY P po k cx cy cz drop
    let W1 := splice W (wo + 2 * k * 8) (encodeLE 8 x)
    let W2 := splice W1 (wo + (2 * k + 1) * 8) (encodeLE 8 y)
    ∃ sF, BlockRunsCall prog s fallbackIter 0 (.ret none) sF ∧
      sF.mem wb = some W2 ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  dsimp only
  have hi3 : projI3 k = 3 * k := projI3_eq k hk3
  let u1 : State := { s with locals := s.locals.upd 34 (.int IntTy.u32 3) }
  let u2 : State := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 (projI3 k)) }
  have hc34 : StepCall prog s (.const 34 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog u1 (.bin 33 .mul (some IntTy.u32) 12 34) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (projI3 k))
    · simpa [u1, Locals.upd] using h12
    · simp [u1, Locals.upd]
    · simp [projI3, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus]
  have hbase2 : u2.locals 0 = some (.ptr pb po) := by
    simp [u2, u1, Locals.upd, h0]
  have hidx2 : u2.locals 33 = some (.int IntTy.u32 (projI3 k)) := by
    simp [u2, Locals.upd]
  obtain ⟨u3, hrunLoad, h14, h15, h16, hmemLoad, hroLoad, hframeLoad⟩ :=
    newell_load_triple u2 0 33 13 40 14 15 16 pb po (projI3 k) P
      hbase2 hidx2 hP (by simpa [hi3] using hlenP)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hu3_3 : u3.locals 3 = some (.f64 cx) := by
    rw [hframeLoad 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h3
  have hu3_4 : u3.locals 4 = some (.f64 cy) := by
    rw [hframeLoad 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h4
  have hu3_5 : u3.locals 5 = some (.f64 cz) := by
    rw [hframeLoad 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h5
  have hu3_6 : u3.locals 6 = some (.int IntTy.u32 drop) := by
    rw [hframeLoad 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h6
  have hu3_12 : u3.locals 12 = some (.int IntTy.u32 k) := by
    rw [hframeLoad 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  have hu3_2 : u3.locals 2 = some (.ptr wb wo) := by
    rw [hframeLoad 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h2
  have hu3_W : u3.mem wb = some W := by rw [hmemLoad]; exact hW
  have hu3_ro : u3.ro = false := by rw [hroLoad]; exact hro
  -- test drop == 0
  let u4 : State := { u3 with locals := u3.locals.upd 41 (.int IntTy.u32 0) }
  have hc41 : StepCall prog u3 (.const 41 (.int IntTy.u32 0)) .normal u4 :=
    StepCall.lift StepF.const
  by_cases hd0 : drop = 0
  · let u5 : State := { u4 with locals := u4.locals.upd 42 (.int IntTy.i32 1) }
    have heq : StepCall prog u4 (.bin 42 .eq (some IntTy.u32) 6 41) .normal u5 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 drop) (vb := .int IntTy.u32 0)
        (v := .int IntTy.i32 1)
      · simpa [u5, u4, Locals.upd, hd0] using hu3_6
      · simp [u5, u4, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd0]
    have hbr : StepCall prog u5 (.branch 42 1 2) (.jump 1) u5 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [u5, Locals.upd]
      · simp [Memory.truthy]
    have hrest : RunsCall prog u3
        ([.const 41 (.int IntTy.u32 0), .bin 42 .eq (some IntTy.u32) 6 41,
          .branch 42 1 2]) (.jump 1) u5 := by
      exact RunsCall.step hc41 (RunsCall.step heq (RunsCall.stop hbr (by simp)))
    have hb0 : RunsCall prog s (fallbackIter.block 0) (.jump 1) u5 := by
      rw [fallbackIter_eq0]
      unfold fbInit
      exact RunsCall.step hc34 (RunsCall.step hmul
        (RunsCall.append_normal hrunLoad hrest))
    -- block 1: x = p1 - cy, y = p2 - cz
    let x := nwSub (pf64 P po (3 * k * 4 + 4)) cy
    let y := nwSub (pf64 P po (3 * k * 4 + 8)) cz
    let v1 : State := { u5 with locals := u5.locals.upd 23 (.f64 x) }
    let v2 : State := { v1 with locals := v1.locals.upd 27 (.f64 y) }
    have hx : StepCall prog u5 (.fbin 23 .sub .f64 15 4) .normal v1 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 (pf64 P po (3 * k * 4 + 4))) (vb := .f64 cy)
        (v := .f64 x)
      · simpa [v1, u5, u4, Locals.upd, hi3] using h15
      · simpa [v1, u5, u4, Locals.upd] using hu3_4
      · simp [x, Memory.evalFBin, nwSub]
    have hy : StepCall prog v1 (.fbin 27 .sub .f64 16 5) .normal v2 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 (pf64 P po (3 * k * 4 + 8))) (vb := .f64 cz)
        (v := .f64 y)
      · simpa [v2, v1, u5, u4, Locals.upd, hi3] using h16
      · simpa [v2, v1, u5, u4, Locals.upd] using hu3_5
      · simp [y, Memory.evalFBin, nwSub]
    have hj5 : StepCall prog v2 (.jump 5) (.jump 5) v2 :=
      StepCall.lift (StepF.jump (target := 5))
    have hb1 : RunsCall prog u5 (fallbackIter.block 1) (.jump 5) v2 := by
      rw [fallbackIter_eq1]
      unfold fbDrop0
      exact RunsCall.step hx (RunsCall.step hy (RunsCall.stop hj5 (by simp)))
    obtain ⟨sF, hstore, hmemW, hmemOther⟩ :=
      fb_store_finish v2 wb wo k x y W
        (by simpa [v2, v1, u5, u4, Locals.upd] using hu3_2)
        (by simpa [v2, v1, u5, u4, Locals.upd] using hu3_12)
        (by simp [v2, v1, Locals.upd]) (by simp [v2, Locals.upd])
        (by simpa [v2, v1, u5, u4] using hu3_W)
        hlenW0 hlenW1 hk2 hk2p (by simpa [v2, v1, u5, u4] using hu3_ro)
    refine ⟨sF, BlockRunsCall.jump hb0 (BlockRunsCall.jump hb1
      (BlockRunsCall.ret hstore)), ?_, ?_⟩
    · simpa [x, y, fbX, fbY, hd0] using hmemW
    · have hv2mem : v2.mem = s.mem := by
        calc v2.mem = u3.mem := by simp [v2, v1, u5, u4]
             _ = u2.mem := hmemLoad
             _ = s.mem := by simp [u2, u1]
      intro b hb
      rw [hmemOther b hb, hv2mem]
  · -- drop != 0: test drop == 2
    let u5 : State := { u4 with locals := u4.locals.upd 42 (.int IntTy.i32 0) }
    have heq : StepCall prog u4 (.bin 42 .eq (some IntTy.u32) 6 41) .normal u5 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 drop) (vb := .int IntTy.u32 0)
        (v := .int IntTy.i32 0)
      · simpa [u5, u4, Locals.upd, hd0] using hu3_6
      · simp [u5, u4, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd0]
    have hbr : StepCall prog u5 (.branch 42 1 2) (.jump 2) u5 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [u5, Locals.upd]
      · simp [Memory.truthy]
    have hrest : RunsCall prog u3
        ([.const 41 (.int IntTy.u32 0), .bin 42 .eq (some IntTy.u32) 6 41,
          .branch 42 1 2]) (.jump 2) u5 := by
      exact RunsCall.step hc41 (RunsCall.step heq (RunsCall.stop hbr (by simp)))
    have hb0 : RunsCall prog s (fallbackIter.block 0) (.jump 2) u5 := by
      rw [fallbackIter_eq0]
      unfold fbInit
      exact RunsCall.step hc34 (RunsCall.step hmul
        (RunsCall.append_normal hrunLoad hrest))
    -- block 2: test drop == 2
    let u6 : State := { u5 with locals := u5.locals.upd 43 (.int IntTy.u32 2) }
    have hc43 : StepCall prog u5 (.const 43 (.int IntTy.u32 2)) .normal u6 :=
      StepCall.lift StepF.const
    by_cases hd2 : drop = 2
    · let u7 : State := { u6 with locals := u6.locals.upd 44 (.int IntTy.i32 1) }
      have heq2 : StepCall prog u6 (.bin 44 .eq (some IntTy.u32) 6 43) .normal u7 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 drop) (vb := .int IntTy.u32 2)
          (v := .int IntTy.i32 1)
        · simpa [u7, u6, u5, u4, Locals.upd, hd2] using hu3_6
        · simp [u7, u6, Locals.upd]
        · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd2]
      have hbr2 : StepCall prog u7 (.branch 44 3 4) (.jump 3) u7 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u7, Locals.upd]
        · simp [Memory.truthy]
      have hb2 : RunsCall prog u5 (fallbackIter.block 2) (.jump 3) u7 := by
        rw [fallbackIter_eq2]
        unfold fbTest2
        exact RunsCall.step hc43 (RunsCall.step heq2 (RunsCall.stop hbr2 (by simp)))
      let x := nwSub (pf64 P po (3 * k * 4)) cx
      let y := nwSub (pf64 P po (3 * k * 4 + 4)) cy
      let v1 : State := { u7 with locals := u7.locals.upd 23 (.f64 x) }
      let v2 : State := { v1 with locals := v1.locals.upd 27 (.f64 y) }
      have hx : StepCall prog u7 (.fbin 23 .sub .f64 14 3) .normal v1 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 (pf64 P po (3 * k * 4))) (vb := .f64 cx)
          (v := .f64 x)
        · simpa [v1, u7, u6, u5, u4, Locals.upd, hi3] using h14
        · simpa [v1, u7, u6, u5, u4, Locals.upd] using hu3_3
        · simp [x, Memory.evalFBin, nwSub]
      have hy : StepCall prog v1 (.fbin 27 .sub .f64 15 4) .normal v2 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 (pf64 P po (3 * k * 4 + 4))) (vb := .f64 cy)
          (v := .f64 y)
        · simpa [v2, v1, u7, u6, u5, u4, Locals.upd, hi3] using h15
        · simpa [v2, v1, u7, u6, u5, u4, Locals.upd] using hu3_4
        · simp [y, Memory.evalFBin, nwSub]
      have hj5 : StepCall prog v2 (.jump 5) (.jump 5) v2 :=
        StepCall.lift (StepF.jump (target := 5))
      have hb3 : RunsCall prog u7 (fallbackIter.block 3) (.jump 5) v2 := by
        rw [fallbackIter_eq3]
        unfold fbDrop2
        exact RunsCall.step hx (RunsCall.step hy (RunsCall.stop hj5 (by simp)))
      obtain ⟨sF, hstore, hmemW, hmemOther⟩ :=
        fb_store_finish v2 wb wo k x y W
          (by simpa [v2, v1, u7, u6, u5, u4, Locals.upd] using hu3_2)
          (by simpa [v2, v1, u7, u6, u5, u4, Locals.upd] using hu3_12)
          (by simp [v2, v1, Locals.upd]) (by simp [v2, Locals.upd])
          (by simpa [v2, v1, u7, u6, u5, u4] using hu3_W)
          hlenW0 hlenW1 hk2 hk2p (by simpa [v2, v1, u7, u6, u5, u4] using hu3_ro)
      refine ⟨sF, BlockRunsCall.jump hb0 (BlockRunsCall.jump hb2
        (BlockRunsCall.jump hb3 (BlockRunsCall.ret hstore))), ?_, ?_⟩
      · have hd_not0 : drop ≠ 0 := hd0
        have hdrop2 : drop = 2 := hd2
        simp [x, y, fbX, fbY, hd_not0, hdrop2] at hmemW ⊢
        exact hmemW
      · have hv2mem : v2.mem = s.mem := by
          calc v2.mem = u3.mem := by simp [v2, v1, u7, u6, u5, u4]
               _ = u2.mem := hmemLoad
               _ = s.mem := by simp [u2, u1]
        intro b hb
        rw [hmemOther b hb, hv2mem]
    · -- drop must be 1
      have hd1 : drop = 1 := by omega
      let u7 : State := { u6 with locals := u6.locals.upd 44 (.int IntTy.i32 0) }
      have heq2 : StepCall prog u6 (.bin 44 .eq (some IntTy.u32) 6 43) .normal u7 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 drop) (vb := .int IntTy.u32 2)
          (v := .int IntTy.i32 0)
        · simpa [u7, u6, u5, u4, Locals.upd, hd2] using hu3_6
        · simp [u7, u6, Locals.upd]
        · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd2]
      have hbr2 : StepCall prog u7 (.branch 44 3 4) (.jump 4) u7 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u7, Locals.upd]
        · simp [Memory.truthy]
      have hb2 : RunsCall prog u5 (fallbackIter.block 2) (.jump 4) u7 := by
        rw [fallbackIter_eq2]
        unfold fbTest2
        exact RunsCall.step hc43 (RunsCall.step heq2 (RunsCall.stop hbr2 (by simp)))
      let x := nwSub (pf64 P po (3 * k * 4)) cx
      let y := nwSub (pf64 P po (3 * k * 4 + 8)) cz
      let v1 : State := { u7 with locals := u7.locals.upd 23 (.f64 x) }
      let v2 : State := { v1 with locals := v1.locals.upd 27 (.f64 y) }
      have hx : StepCall prog u7 (.fbin 23 .sub .f64 14 3) .normal v1 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 (pf64 P po (3 * k * 4))) (vb := .f64 cx)
          (v := .f64 x)
        · simpa [v1, u7, u6, u5, u4, Locals.upd, hi3] using h14
        · simpa [v1, u7, u6, u5, u4, Locals.upd] using hu3_3
        · simp [x, Memory.evalFBin, nwSub]
      have hy : StepCall prog v1 (.fbin 27 .sub .f64 16 5) .normal v2 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 (pf64 P po (3 * k * 4 + 8))) (vb := .f64 cz)
          (v := .f64 y)
        · simpa [v2, v1, u7, u6, u5, u4, Locals.upd, hi3] using h16
        · simpa [v2, v1, u7, u6, u5, u4, Locals.upd] using hu3_5
        · simp [y, Memory.evalFBin, nwSub]
      have hj5 : StepCall prog v2 (.jump 5) (.jump 5) v2 :=
        StepCall.lift (StepF.jump (target := 5))
      have hb4 : RunsCall prog u7 (fallbackIter.block 4) (.jump 5) v2 := by
        rw [fallbackIter_eq4]
        unfold fbDrop1
        exact RunsCall.step hx (RunsCall.step hy (RunsCall.stop hj5 (by simp)))
      obtain ⟨sF, hstore, hmemW, hmemOther⟩ :=
        fb_store_finish v2 wb wo k x y W
          (by simpa [v2, v1, u7, u6, u5, u4, Locals.upd] using hu3_2)
          (by simpa [v2, v1, u7, u6, u5, u4, Locals.upd] using hu3_12)
          (by simp [v2, v1, Locals.upd]) (by simp [v2, Locals.upd])
          (by simpa [v2, v1, u7, u6, u5, u4] using hu3_W)
          hlenW0 hlenW1 hk2 hk2p (by simpa [v2, v1, u7, u6, u5, u4] using hu3_ro)
      refine ⟨sF, BlockRunsCall.jump hb0 (BlockRunsCall.jump hb2
        (BlockRunsCall.jump hb4 (BlockRunsCall.ret hstore))), ?_, ?_⟩
      · have hd_not0 : drop ≠ 0 := hd0
        have hd_not2 : drop ≠ 2 := hd2
        simp [x, y, fbX, fbY, hd_not0, hd1, hd_not2] at hmemW ⊢
        exact hmemW
      · have hv2mem : v2.mem = s.mem := by
          calc v2.mem = u3.mem := by simp [v2, v1, u7, u6, u5, u4]
               _ = u2.mem := hmemLoad
               _ = s.mem := by simp [u2, u1]
        intro b hb
        rw [hmemOther b hb, hv2mem]

end Obj.C0
