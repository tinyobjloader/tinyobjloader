import Obj.C0.WorkBind

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Raw validation slice of `tobj_tess_polygon_f`

This is the first control-flow slice of the polygon entry point:

* `desc == NULL`
* `desc->points == NULL`
* `desc->n < 3`

All three return `TOBJ_TESS_INVALID` (2).  The descriptor is the `_f`
specialisation, whose probed layout is `points @ 0`, `n @ 8`.
-/
namespace Obj.C0

open Obj.C0.Gen

def selTri (n : Nat) : Nat := IntTy.wrap IntTy.u32 ((n : Int) - 2)
def selNeedOut (n : Nat) : Nat := IntTy.wrap IntTy.u32 ((selTri n : Int) * 3)

def polygonValidate : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .branch 0 1 3
    ],
    #[
      .field 2 0 0,
      .load 3 (.ptr) 2,
      .branch 3 2 3
    ],
    #[
      .field 4 0 8,
      .load 5 (.int IntTy.u32) 4,
      .const 6 (.int IntTy.u32 3),
      .bin 7 .lt (some IntTy.u32) 5 6,
      .branch 7 3 4
    ],
    #[
      .const 8 (.int IntTy.i32 2),
      .ret (some 8)
    ],
    #[
      .const 9 (.int IntTy.u32 2),
      .bin 10 .sub (some IntTy.u32) 5 9,
      .const 11 (.int IntTy.u32 3),
      .bin 12 .mul (some IntTy.u32) 10 11,
      .call (some 13) 5 #[5],
      .field 14 0 32,
      .load 15 (.ptr) 14,
      .branch 15 5 9
    ],
    #[
      .field 16 0 40,
      .load 17 (.int IntTy.u32) 16,
      .bin 18 .ge (some IntTy.u32) 17 12,
      .branch 18 6 9
    ],
    #[
      .field 19 0 48,
      .load 20 (.ptr) 19,
      .branch 20 7 9
    ],
    #[
      .field 21 0 56,
      .load 22 (.int IntTy.u64) 21,
      .bin 23 .ge (some IntTy.u64) 22 13,
      .branch 23 8 9
    ],
    #[
      .ret none
    ],
    #[
      .ret none
    ]
  ]

theorem invalidRun (s : State) :
    RunsCall prog s [.const 8 (.int IntTy.i32 2), .ret (some 8)]
      (.ret (some (.int IntTy.i32 2)))
      { s with locals := s.locals.upd 8 (.int IntTy.i32 2) } := by
  refine RunsCall.step (StepCall.lift StepF.const) ?_
  apply RunsCall.stop (StepCall.lift (StepF.retSome ?_)) (by simp)
  simp [Locals.upd]

theorem polygon_validate_desc_null_refines
    (s : State) (h0 : s.locals 0 = some .null) :
    BlockRunsCall prog s polygonValidate 0
      (.ret (some (.int IntTy.i32 2)))
      { s with locals := s.locals.upd 8 (.int IntTy.i32 2) } := by
  have hbr : StepCall prog s (.branch 0 1 3) (.jump 3) s := by
    apply StepCall.lift
    apply StepF.branch (v := .null) (b := false)
    · exact h0
    · simp [Memory.truthy]
  have hrun : RunsCall prog s [.branch 0 1 3] (.jump 3) s :=
    RunsCall.stop hbr (by simp)
  exact BlockRunsCall.jump hrun (BlockRunsCall.ret (invalidRun s))

theorem polygon_validate_points_null_refines
    (s : State) (db dbo : Nat) (D : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 8 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok .null) :
    ∃ sF, BlockRunsCall prog s polygonValidate 0
      (.ret (some (.int IntTy.i32 2))) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 .null }
  have hbr0 : StepCall prog s (.branch 0 1 3) (.jump 1) s := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr db dbo) (b := true)
    · exact h0
    · simp [Memory.truthy]
  have hf : StepCall prog s (.field 2 0 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db dbo)
    · exact h0
    · simp [Memory.ptrAddN, hD, hlen]
      omega
  have hl : StepCall prog s1 (.load 3 .ptr 2) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db dbo) (v := .null)
    · simp [s1, Locals.upd]
    · simpa [s1] using hpoints
  have hbr1 : StepCall prog s2 (.branch 3 2 3) (.jump 3) s2 := by
    apply StepCall.lift
    apply StepF.branch (v := .null) (b := false)
    · simp [s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun : RunsCall prog s [.branch 0 1 3] (.jump 1) s :=
    RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonValidate.blocks[1].toList (.jump 3) s2 := by
    simp only [polygonValidate]
    exact RunsCall.step hf (RunsCall.step hl (RunsCall.stop hbr1 (by simp)))
  refine ⟨_, BlockRunsCall.jump hrun (BlockRunsCall.jump hrun1
    (BlockRunsCall.ret (invalidRun s2)))⟩

theorem polygon_validate_n_lt_refines
    (s : State) (db dbo pb po n : Nat) (D : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 16 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn : n < 3) :
    ∃ sF, BlockRunsCall prog s polygonValidate 0
      (.ret (some (.int IntTy.i32 2))) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 1) }
  have hbr0 : StepCall prog s (.branch 0 1 3) (.jump 1) s := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr db dbo) (b := true)
    · exact h0
    · simp [Memory.truthy]
  have hf1 : StepCall prog s (.field 2 0 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db dbo)
    · exact h0
    · simp [Memory.ptrAddN, hD, hlen]
      omega
  have hl1 : StepCall prog s1 (.load 3 .ptr 2) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db dbo) (v := .ptr pb po)
    · simp [s1, Locals.upd]
    · simpa [s1] using hpoints
  have hbr1 : StepCall prog s2 (.branch 3 2 3) (.jump 2) s2 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr pb po) (b := true)
    · simp [s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hf2 : StepCall prog s2 (.field 4 0 8) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 8))
    · simpa [s2, s1, Locals.upd] using h0
    · simp [s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl2 : StepCall prog s3 (.load 5 (.int IntTy.u32) 4) .normal s4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 8)) (v := .int IntTy.u32 n)
    · simp [s3, s2, s1, Locals.upd]
    · simpa [s3, s2, s1] using hnload
  have hc3 : StepCall prog s4 (.const 6 (.int IntTy.u32 3)) .normal s5 :=
    StepCall.lift StepF.const
  have hlt : StepCall prog s5 (.bin 7 .lt (some IntTy.u32) 5 6) .normal s6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3)
      (v := .int IntTy.i32 1)
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hn]
      omega
  have hbr2 : StepCall prog s6 (.branch 7 3 4) (.jump 3) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun0 : RunsCall prog s [.branch 0 1 3] (.jump 1) s :=
    RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonValidate.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonValidate]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonValidate.blocks[2].toList (.jump 3) s6 := by
    simp only [polygonValidate]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  refine ⟨_, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
    (BlockRunsCall.jump hrun2 (BlockRunsCall.ret (invalidRun s6))))⟩


/-- The caller-buffer selection chain reaches the core-entry block when the
    output and scratch buffers are both large enough. The core call itself is
    the next refinement step; block 8 is the core-entry placeholder. -/
theorem polygon_select_core_entry_refines
    (s : State) (db dbo pb po n cap ss ob oo sb so : Nat) (D : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 64 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32) (hn3 : 3 ≤ n)
    (houtload : Memory.load s.mem .ptr (.ptr db (dbo + 32)) = .ok (.ptr ob oo))
    (hcapload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 40)) =
      .ok (.int IntTy.u32 cap))
    (hscratchload : Memory.load s.mem .ptr (.ptr db (dbo + 48)) = .ok (.ptr sb so))
    (hsizeload : Memory.load s.mem (.int IntTy.u64) (.ptr db (dbo + 56)) =
      .ok (.int IntTy.u64 ss))
    (hcap : selNeedOut n ≤ cap) (hss : scratchM n ≤ ss)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s polygonValidate 0 (.ret none) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 0) }
  let t1 : State := { s6 with locals := s6.locals.upd 9 (.int IntTy.u32 2) }
  let t2 : State := { t1 with locals := t1.locals.upd 10 (.int IntTy.u32 (selTri n)) }
  let t3 : State := { t2 with locals := t2.locals.upd 11 (.int IntTy.u32 3) }
  let t4 : State := { t3 with locals := t3.locals.upd 12 (.int IntTy.u32 (selNeedOut n)) }
  let t5 : State := { t4 with locals := t4.locals.upd 13 (.int IntTy.u64 (scratchM n)) }
  let t6 : State := { t5 with locals := t5.locals.upd 14 (.ptr db (dbo + 32)) }
  let t7 : State := { t6 with locals := t6.locals.upd 15 (.ptr ob oo) }
  let u1 : State := { t7 with locals := t7.locals.upd 16 (.ptr db (dbo + 40)) }
  let u2 : State := { u1 with locals := u1.locals.upd 17 (.int IntTy.u32 cap) }
  let u3 : State := { u2 with locals := u2.locals.upd 18 (.int IntTy.i32 1) }
  let v1 : State := { u3 with locals := u3.locals.upd 19 (.ptr db (dbo + 48)) }
  let v2 : State := { v1 with locals := v1.locals.upd 20 (.ptr sb so) }
  let w1 : State := { v2 with locals := v2.locals.upd 21 (.ptr db (dbo + 56)) }
  let w2 : State := { w1 with locals := w1.locals.upd 22 (.int IntTy.u64 ss) }
  let w3 : State := { w2 with locals := w2.locals.upd 23 (.int IntTy.i32 1) }
  have hro6 : s6.ro = false := by
    simp [s6, s5, s4, s3, s2, s1, hro]
  have hro4 : t4.ro = false := by
    simp [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]
  have hbr0 : StepCall prog s (.branch 0 1 3) (.jump 1) s := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr db dbo) (b := true)
    · exact h0
    · simp [Memory.truthy]
  have hf1 : StepCall prog s (.field 2 0 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db dbo)
    · exact h0
    · simp [Memory.ptrAddN, hD, hlen]
      omega
  have hl1 : StepCall prog s1 (.load 3 .ptr 2) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db dbo) (v := .ptr pb po)
    · simp [s1, Locals.upd]
    · simpa [s1] using hpoints
  have hbr1 : StepCall prog s2 (.branch 3 2 3) (.jump 2) s2 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr pb po) (b := true)
    · simp [s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hf2 : StepCall prog s2 (.field 4 0 8) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 8))
    · simpa [s2, s1, Locals.upd] using h0
    · simp [s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl2 : StepCall prog s3 (.load 5 (.int IntTy.u32) 4) .normal s4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 8)) (v := .int IntTy.u32 n)
    · simp [s3, s2, s1, Locals.upd]
    · simpa [s3, s2, s1] using hnload
  have hc3 : StepCall prog s4 (.const 6 (.int IntTy.u32 3)) .normal s5 :=
    StepCall.lift StepF.const
  have hlt : StepCall prog s5 (.bin 7 .lt (some IntTy.u32) 5 6) .normal s6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3)
      (v := .int IntTy.i32 0)
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
      omega
  have hbr2 : StepCall prog s6 (.branch 7 3 4) (.jump 4) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun0 : RunsCall prog s [.branch 0 1 3] (.jump 1) s :=
    RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonValidate.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonValidate]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonValidate.blocks[2].toList (.jump 4) s6 := by
    simp only [polygonValidate]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  have hc9 : StepCall prog s6 (.const 9 (.int IntTy.u32 2)) .normal t1 :=
    StepCall.lift StepF.const
  have hsub : StepCall prog t1 (.bin 10 .sub (some IntTy.u32) 5 9) .normal t2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (selTri n))
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, selTri]
  have hc11 : StepCall prog t2 (.const 11 (.int IntTy.u32 3)) .normal t3 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog t3 (.bin 12 .mul (some IntTy.u32) 10 11) .normal t4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (selTri n)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (selNeedOut n))
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, selNeedOut]
  have hcall : StepCall prog t4 (.call (some 13) 5 #[5]) .normal t5 := by
    simpa [t5] using tobj_tess_scratch_size_call_summary t4 13 5 n
      (by simp [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]) hn32 hro4
  have hf3 : StepCall prog t5 (.field 14 0 32) .normal t6 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 32))
    · simpa [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl3 : StepCall prog t6 (.load 15 .ptr 14) .normal t7 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 32)) (v := .ptr ob oo)
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using houtload
  have hbr3 : StepCall prog t7 (.branch 15 5 9) (.jump 5) t7 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr ob oo) (b := true)
    · simp [t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun4 : RunsCall prog s6 polygonValidate.blocks[4].toList (.jump 5) t7 := by
    simp only [polygonValidate]
    exact RunsCall.step hc9 (RunsCall.step hsub (RunsCall.step hc11
      (RunsCall.step hmul (RunsCall.step hcall (RunsCall.step hf3
      (RunsCall.step hl3 (RunsCall.stop hbr3 (by simp))))))))
  have hf4 : StepCall prog t7 (.field 16 0 40) .normal u1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 40))
    · simpa [t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hD, hlen]
      omega
  have hl4 : StepCall prog u1 (.load 17 (.int IntTy.u32) 16) .normal u2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 40)) (v := .int IntTy.u32 cap)
    · simp [u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hcapload
  have hge1 : StepCall prog u2 (.bin 18 .ge (some IntTy.u32) 17 12) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 cap) (vb := .int IntTy.u32 (selNeedOut n))
      (v := .int IntTy.i32 1)
    · simp [u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hcap]
  have hbr4 : StepCall prog u3 (.branch 18 6 9) (.jump 6) u3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun5 : RunsCall prog t7 polygonValidate.blocks[5].toList (.jump 6) u3 := by
    simp only [polygonValidate]
    exact RunsCall.step hf4 (RunsCall.step hl4
      (RunsCall.step hge1 (RunsCall.stop hbr4 (by simp))))
  have hf5 : StepCall prog u3 (.field 19 0 48) .normal v1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 48))
    · simpa [u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hD, hlen]
      omega
  have hl5 : StepCall prog v1 (.load 20 .ptr 19) .normal v2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 48)) (v := .ptr sb so)
    · simp [v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1]
        using hscratchload
  have hbr5 : StepCall prog v2 (.branch 20 7 9) (.jump 7) v2 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr sb so) (b := true)
    · simp [v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun6 : RunsCall prog u3 polygonValidate.blocks[6].toList (.jump 7) v2 := by
    simp only [polygonValidate]
    exact RunsCall.step hf5 (RunsCall.step hl5 (RunsCall.stop hbr5 (by simp)))
  have hf6 : StepCall prog v2 (.field 21 0 56) .normal w1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 56))
    · simpa [v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hD, hlen]
      omega
  have hl6 : StepCall prog w1 (.load 22 (.int IntTy.u64) 21) .normal w2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 56)) (v := .int IntTy.u64 ss)
    · simp [w1, v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [w1, v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1]
        using hsizeload
  have hge2 : StepCall prog w2 (.bin 23 .ge (some IntTy.u64) 22 13) .normal w3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 ss) (vb := .int IntTy.u64 (scratchM n))
      (v := .int IntTy.i32 1)
    · simp [w2, w1, v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [w2, w1, v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u64, IntTy.i32, hss]
  have hbr6 : StepCall prog w3 (.branch 23 8 9) (.jump 8) w3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [w3, w2, w1, v2, v1, u3, u2, u1, t7, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun7 : RunsCall prog v2 polygonValidate.blocks[7].toList (.jump 8) w3 := by
    simp only [polygonValidate]
    exact RunsCall.step hf6 (RunsCall.step hl6
      (RunsCall.step hge2 (RunsCall.stop hbr6 (by simp))))
  have hret : StepCall prog w3 (.ret none) (.ret none) w3 :=
    StepCall.lift StepF.retNone
  have hrun8 : RunsCall prog w3 polygonValidate.blocks[8].toList (.ret none) w3 :=
    RunsCall.stop hret (by simp)
  refine ⟨w3, ?_⟩
  exact BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
    (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun4
    (BlockRunsCall.jump hrun5 (BlockRunsCall.jump hrun6
    (BlockRunsCall.jump hrun7 (BlockRunsCall.ret hrun8)))))))

end Obj.C0
