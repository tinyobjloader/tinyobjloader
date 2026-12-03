import Obj.C0.WorkBind
import Obj.C0.FiniteScanLoop
import Obj.C0.FiniteScanFail

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Raw early-return slice of `tobj_tess_polygon_core`

This fragment covers the core's initialisation checks and its caller-buffer
rejections.  The finite-coordinate scan that precedes the output check is
omitted: this slice assumes all coordinates are finite, so that loop does not
return.  The successful projection / n==3 / n==4 / run2d continuation is the
placeholder block `8`.
-/
namespace Obj.C0

open Obj.C0.Gen

@[simp] theorem alignM_32_16 : alignM 32 16 = 32 := by decide

def coreTri (n : Nat) : Nat := IntTy.wrap IntTy.u32 ((n : Int) - 2)
def coreNeedOut (n : Nat) : Nat := IntTy.wrap IntTy.u32 ((coreTri n : Int) * 3)

/-- Early-return fragment of `tobj_tess_polygon_core` (`_f` descriptor). -/
def polygonCorePrefix : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .branch 0 1 7
    ],
    #[
      .field 2 0 0,
      .load 3 (.ptr) 2,
      .branch 3 2 7
    ],
    #[
      .field 4 0 8,
      .load 5 (.int IntTy.u32) 4,
      .const 6 (.int IntTy.u32 3),
      .bin 7 .lt (some IntTy.u32) 5 6,
      .branch 7 7 3
    ],
    #[
      .const 8 (.int IntTy.u32 2),
      .bin 9 .sub (some IntTy.u32) 5 8,
      .const 10 (.int IntTy.u32 3),
      .bin 11 .mul (some IntTy.u32) 9 10,
      .field 12 0 32,
      .load 13 (.ptr) 12,
      .branch 13 4 9
    ],
    #[
      .field 14 0 40,
      .load 15 (.int IntTy.u32) 14,
      .bin 16 .lt (some IntTy.u32) 15 11,
      .branch 16 9 5
    ],
    #[
      .call (some 17) 5 #[5],
      .field 18 0 48,
      .load 19 (.ptr) 18,
      .branch 19 6 9
    ],
    #[
      .field 20 0 56,
      .load 21 (.int IntTy.u64) 20,
      .bin 22 .lt (some IntTy.u64) 21 17,
      .branch 22 9 8
    ],
    #[
      .const 23 (.int IntTy.i32 2),
      .ret (some 23)
    ],
    #[
      .const 27 (.int IntTy.u64 32),
      .const 28 (.int IntTy.u64 16),
      .call (some 29) 4 #[27, 28],
      .index 30 19 29 1,
      .call none 7 #[19, 30, 17, 5],
      .ret none
    ],
    #[
      .field 24 1 16,
      .const 25 (.int IntTy.i32 3),
      .store (.int IntTy.i32) 24 25,
      .const 26 (.int IntTy.i32 3),
      .ret (some 26)
    ]
  ]

theorem store_i32 (m : Mem) (b o v : Nat) (R : Block)
    (hr : m b = some R) (h : o + 4 ≤ R.length) :
    Memory.store m (.int IntTy.i32) (.ptr b o) (.int IntTy.i32 v) =
      .ok (m.upd b (splice R o (encodeLE 4 v))) := by
  simp [Memory.store, writeBytes_eq, hr, h, IntTy.i32, IntTy.bytes]

theorem coreInvalidRun (s : State) :
    RunsCall prog s polygonCorePrefix.blocks[7].toList
      (.ret (some (.int IntTy.i32 2)))
      { s with locals := s.locals.upd 23 (.int IntTy.i32 2) } := by
  simp only [polygonCorePrefix]
  refine RunsCall.step (StepCall.lift StepF.const) ?_
  apply RunsCall.stop (StepCall.lift (StepF.retSome ?_)) (by simp)
  simp [Locals.upd]

theorem coreOOMRun (s : State) (rb ro : Nat) (R : Block)
    (hres : s.locals 1 = some (.ptr rb ro))
    (hR : s.mem rb = some R) (hlen : ro + 20 ≤ R.length) (hro : s.ro = false) :
    let R1 := splice R (ro + 16) (encodeLE 4 3)
    ∃ sF, RunsCall prog s polygonCorePrefix.blocks[9].toList
      (.ret (some (.int IntTy.i32 3))) sF ∧
      sF.mem rb = some R1 := by
  dsimp only
  let R1 := splice R (ro + 16) (encodeLE 4 3)
  let s1 : State := { s with locals := s.locals.upd 24 (.ptr rb (ro + 16)) }
  let s2 : State := { s1 with locals := s1.locals.upd 25 (.int IntTy.i32 3) }
  let s3 : State := { s2 with mem := s.mem.upd rb R1 }
  let s4 : State := { s3 with locals := s3.locals.upd 26 (.int IntTy.i32 3) }
  have hf : StepCall prog s (.field 24 1 16) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr rb ro) (p' := .ptr rb (ro + 16))
    · exact hres
    · simp [Memory.ptrAddN, hR, hlen]
      omega
  have hc : StepCall prog s1 (.const 25 (.int IntTy.i32 3)) .normal s2 :=
    StepCall.lift StepF.const
  have hst : StepCall prog s2 (.store (.int IntTy.i32) 24 25) .normal s3 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr rb (ro + 16)) (v := .int IntTy.i32 3)
      (m' := s.mem.upd rb R1)
    · simp [s2, s1, Locals.upd]
    · simp [s2, s1, Locals.upd]
    · simp [s2, s1, hro]
    · simpa [s2, s1, R1] using store_i32 s.mem rb (ro + 16) 3 R hR (by omega)
  have hc2 : StepCall prog s3 (.const 26 (.int IntTy.i32 3)) .normal s4 :=
    StepCall.lift StepF.const
  have hret : StepCall prog s4 (.ret (some 26)) (.ret (some (.int IntTy.i32 3))) s4 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [s4, s3, s2, s1, Locals.upd]
  have hrun : RunsCall prog s polygonCorePrefix.blocks[9].toList
      (.ret (some (.int IntTy.i32 3))) s4 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf (RunsCall.step hc (RunsCall.step hst
      (RunsCall.step hc2 (RunsCall.stop hret (by simp)))))
  refine ⟨s4, hrun, ?_⟩
  simp [s4, s3, s2, s1, R1, Mem.upd]

theorem polygon_core_prefix_n_lt_refines
    (s : State) (db dbo pb po n : Nat) (D : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 16 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn : n < 3) :
    ∃ sF, BlockRunsCall prog s polygonCorePrefix 0
      (.ret (some (.int IntTy.i32 2))) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 1) }
  have hbr0 : StepCall prog s (.branch 0 1 7) (.jump 1) s := by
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
  have hbr1 : StepCall prog s2 (.branch 3 2 7) (.jump 2) s2 := by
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
  have hbr2 : StepCall prog s6 (.branch 7 7 3) (.jump 7) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun0 : RunsCall prog s polygonCorePrefix.blocks[0].toList (.jump 1) s := by
    simp only [polygonCorePrefix]
    exact RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonCorePrefix.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonCorePrefix.blocks[2].toList (.jump 7) s6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  refine ⟨_, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
    (BlockRunsCall.jump hrun2 (BlockRunsCall.ret (coreInvalidRun s6))))⟩


theorem polygon_core_prefix_out_missing_refines
    (s : State) (db dbo pb po n rb ro : Nat) (D R : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 64 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn3 : 3 ≤ n)
    (hres : s.locals 1 = some (.ptr rb ro))
    (hR : s.mem rb = some R) (hrlen : ro + 20 ≤ R.length)
    (hout : Memory.load s.mem .ptr (.ptr db (dbo + 32)) = .ok .null)
    (hro : s.ro = false) :
    let R1 := splice R (ro + 16) (encodeLE 4 3)
    ∃ sF, BlockRunsCall prog s polygonCorePrefix 0
      (.ret (some (.int IntTy.i32 3))) sF ∧ sF.mem rb = some R1 := by
  dsimp only
  let R1 := splice R (ro + 16) (encodeLE 4 3)
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 0) }
  let t1 : State := { s6 with locals := s6.locals.upd 8 (.int IntTy.u32 2) }
  let t2 : State := { t1 with locals := t1.locals.upd 9 (.int IntTy.u32 (coreTri n)) }
  let t3 : State := { t2 with locals := t2.locals.upd 10 (.int IntTy.u32 3) }
  let t4 : State := { t3 with locals := t3.locals.upd 11 (.int IntTy.u32 (coreNeedOut n)) }
  let t5 : State := { t4 with locals := t4.locals.upd 12 (.ptr db (dbo + 32)) }
  let t6 : State := { t5 with locals := t5.locals.upd 13 .null }
  have hbr0 : StepCall prog s (.branch 0 1 7) (.jump 1) s := by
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
  have hbr1 : StepCall prog s2 (.branch 3 2 7) (.jump 2) s2 := by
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
  have hbr2 : StepCall prog s6 (.branch 7 7 3) (.jump 3) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hc8 : StepCall prog s6 (.const 8 (.int IntTy.u32 2)) .normal t1 :=
    StepCall.lift StepF.const
  have hsub : StepCall prog t1 (.bin 9 .sub (some IntTy.u32) 5 8) .normal t2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (coreTri n))
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreTri]
  have hc10 : StepCall prog t2 (.const 10 (.int IntTy.u32 3)) .normal t3 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog t3 (.bin 11 .mul (some IntTy.u32) 9 10) .normal t4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (coreTri n)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (coreNeedOut n))
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreNeedOut]
  have hf3 : StepCall prog t4 (.field 12 0 32) .normal t5 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 32))
    · simpa [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl3 : StepCall prog t5 (.load 13 .ptr 12) .normal t6 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 32)) (v := .null)
    · simp [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hout
  have hbr3 : StepCall prog t6 (.branch 13 4 9) (.jump 9) t6 := by
    apply StepCall.lift
    apply StepF.branch (v := .null) (b := false)
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hro6 : t6.ro = false := by
    simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]
  have hrun0 : RunsCall prog s polygonCorePrefix.blocks[0].toList (.jump 1) s := by
    simp only [polygonCorePrefix]
    exact RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonCorePrefix.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonCorePrefix.blocks[2].toList (.jump 3) s6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  have hrun3 : RunsCall prog s6 polygonCorePrefix.blocks[3].toList (.jump 9) t6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hc8 (RunsCall.step hsub (RunsCall.step hc10
      (RunsCall.step hmul (RunsCall.step hf3 (RunsCall.step hl3
      (RunsCall.stop hbr3 (by simp)))))))
  obtain ⟨sF, hrun9, hmem⟩ := coreOOMRun t6 rb ro R
    (by simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd, hres])
    hR hrlen hro6
  refine ⟨sF, ?_, ?_⟩
  · exact BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
      (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3
      (BlockRunsCall.ret hrun9))))
  · exact hmem


theorem polygon_core_prefix_scratch_missing_refines
    (s : State) (db dbo pb po n cap ob oo rb ro : Nat) (D R : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 64 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32) (hn3 : 3 ≤ n)
    (hres : s.locals 1 = some (.ptr rb ro))
    (hR : s.mem rb = some R) (hrlen : ro + 20 ≤ R.length)
    (hout : Memory.load s.mem .ptr (.ptr db (dbo + 32)) = .ok (.ptr ob oo))
    (hcap : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 40)) =
      .ok (.int IntTy.u32 cap))
    (hcapOK : coreNeedOut n ≤ cap)
    (hscratch : Memory.load s.mem .ptr (.ptr db (dbo + 48)) = .ok .null)
    (hro : s.ro = false) :
    let R1 := splice R (ro + 16) (encodeLE 4 3)
    ∃ sF, BlockRunsCall prog s polygonCorePrefix 0
      (.ret (some (.int IntTy.i32 3))) sF ∧ sF.mem rb = some R1 := by
  dsimp only
  let R1 := splice R (ro + 16) (encodeLE 4 3)
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 0) }
  let t1 : State := { s6 with locals := s6.locals.upd 8 (.int IntTy.u32 2) }
  let t2 : State := { t1 with locals := t1.locals.upd 9 (.int IntTy.u32 (coreTri n)) }
  let t3 : State := { t2 with locals := t2.locals.upd 10 (.int IntTy.u32 3) }
  let t4 : State := { t3 with locals := t3.locals.upd 11 (.int IntTy.u32 (coreNeedOut n)) }
  let t5 : State := { t4 with locals := t4.locals.upd 12 (.ptr db (dbo + 32)) }
  let t6 : State := { t5 with locals := t5.locals.upd 13 (.ptr ob oo) }
  let u1 : State := { t6 with locals := t6.locals.upd 14 (.ptr db (dbo + 40)) }
  let u2 : State := { u1 with locals := u1.locals.upd 15 (.int IntTy.u32 cap) }
  let u3 : State := { u2 with locals := u2.locals.upd 16 (.int IntTy.i32 0) }
  let v1 : State := { u3 with locals := u3.locals.upd 17 (.int IntTy.u64 (scratchM n)) }
  let v2 : State := { v1 with locals := v1.locals.upd 18 (.ptr db (dbo + 48)) }
  let v3 : State := { v2 with locals := v2.locals.upd 19 .null }
  have hbr0 : StepCall prog s (.branch 0 1 7) (.jump 1) s := by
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
  have hbr1 : StepCall prog s2 (.branch 3 2 7) (.jump 2) s2 := by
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
  have hbr2 : StepCall prog s6 (.branch 7 7 3) (.jump 3) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hc8 : StepCall prog s6 (.const 8 (.int IntTy.u32 2)) .normal t1 :=
    StepCall.lift StepF.const
  have hsub : StepCall prog t1 (.bin 9 .sub (some IntTy.u32) 5 8) .normal t2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (coreTri n))
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreTri]
  have hc10 : StepCall prog t2 (.const 10 (.int IntTy.u32 3)) .normal t3 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog t3 (.bin 11 .mul (some IntTy.u32) 9 10) .normal t4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (coreTri n)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (coreNeedOut n))
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreNeedOut]
  have hf3 : StepCall prog t4 (.field 12 0 32) .normal t5 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 32))
    · simpa [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl3 : StepCall prog t5 (.load 13 .ptr 12) .normal t6 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 32)) (v := .ptr ob oo)
    · simp [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hout
  have hbr3 : StepCall prog t6 (.branch 13 4 9) (.jump 4) t6 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr ob oo) (b := true)
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hf4 : StepCall prog t6 (.field 14 0 40) .normal u1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 40))
    · simpa [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl4 : StepCall prog u1 (.load 15 (.int IntTy.u32) 14) .normal u2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 40)) (v := .int IntTy.u32 cap)
    · simp [u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hcap
  have hge : StepCall prog u2 (.bin 16 .lt (some IntTy.u32) 15 11) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 cap) (vb := .int IntTy.u32 (coreNeedOut n))
      (v := .int IntTy.i32 0)
    · simp [u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hcapOK]
  have hbr4 : StepCall prog u3 (.branch 16 9 5) (.jump 5) u3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hro3 : u3.ro = false := by
    simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]
  have hcall : StepCall prog u3 (.call (some 17) 5 #[5]) .normal v1 := by
    simpa [v1] using tobj_tess_scratch_size_call_summary u3 17 5 n
      (by simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd])
      hn32 hro3
  have hf5 : StepCall prog v1 (.field 18 0 48) .normal v2 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 48))
    · simpa [v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
        using h0
    · simp [v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hD, hlen]
      omega
  have hl5 : StepCall prog v2 (.load 19 .ptr 18) .normal v3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 48)) (v := .null)
    · simp [v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1]
        using hscratch
  have hbr5 : StepCall prog v3 (.branch 19 6 9) (.jump 9) v3 := by
    apply StepCall.lift
    apply StepF.branch (v := .null) (b := false)
    · simp [v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hro5 : v3.ro = false := by
    simp [v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]
  have hrun0 : RunsCall prog s polygonCorePrefix.blocks[0].toList (.jump 1) s := by
    simp only [polygonCorePrefix]
    exact RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonCorePrefix.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonCorePrefix.blocks[2].toList (.jump 3) s6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  have hrun3 : RunsCall prog s6 polygonCorePrefix.blocks[3].toList (.jump 4) t6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hc8 (RunsCall.step hsub (RunsCall.step hc10
      (RunsCall.step hmul (RunsCall.step hf3 (RunsCall.step hl3
      (RunsCall.stop hbr3 (by simp)))))))
  have hrun4 : RunsCall prog t6 polygonCorePrefix.blocks[4].toList (.jump 5) u3 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf4 (RunsCall.step hl4
      (RunsCall.step hge (RunsCall.stop hbr4 (by simp))))
  have hrun5 : RunsCall prog u3 polygonCorePrefix.blocks[5].toList (.jump 9) v3 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hcall (RunsCall.step hf5 (RunsCall.step hl5
      (RunsCall.stop hbr5 (by simp))))
  obtain ⟨sF, hrun9, hmem⟩ := coreOOMRun v3 rb ro R
    (by simp [v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd, hres])
    hR hrlen hro5
  refine ⟨sF, ?_, ?_⟩
  · exact BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
      (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3
      (BlockRunsCall.jump hrun4 (BlockRunsCall.jump hrun5
      (BlockRunsCall.ret hrun9))))))
  · exact hmem


theorem polygon_core_prefix_out_cap_refines
    (s : State) (db dbo pb po n cap ob oo rb ro : Nat) (D R : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 64 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn3 : 3 ≤ n)
    (hres : s.locals 1 = some (.ptr rb ro))
    (hR : s.mem rb = some R) (hrlen : ro + 20 ≤ R.length)
    (hout : Memory.load s.mem .ptr (.ptr db (dbo + 32)) = .ok (.ptr ob oo))
    (hcap : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 40)) =
      .ok (.int IntTy.u32 cap))
    (hcapLT : cap < coreNeedOut n)
    (hro : s.ro = false) :
    let R1 := splice R (ro + 16) (encodeLE 4 3)
    ∃ sF, BlockRunsCall prog s polygonCorePrefix 0
      (.ret (some (.int IntTy.i32 3))) sF ∧ sF.mem rb = some R1 := by
  dsimp only
  let R1 := splice R (ro + 16) (encodeLE 4 3)
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 0) }
  let t1 : State := { s6 with locals := s6.locals.upd 8 (.int IntTy.u32 2) }
  let t2 : State := { t1 with locals := t1.locals.upd 9 (.int IntTy.u32 (coreTri n)) }
  let t3 : State := { t2 with locals := t2.locals.upd 10 (.int IntTy.u32 3) }
  let t4 : State := { t3 with locals := t3.locals.upd 11 (.int IntTy.u32 (coreNeedOut n)) }
  let t5 : State := { t4 with locals := t4.locals.upd 12 (.ptr db (dbo + 32)) }
  let t6 : State := { t5 with locals := t5.locals.upd 13 (.ptr ob oo) }
  let u1 : State := { t6 with locals := t6.locals.upd 14 (.ptr db (dbo + 40)) }
  let u2 : State := { u1 with locals := u1.locals.upd 15 (.int IntTy.u32 cap) }
  let u3 : State := { u2 with locals := u2.locals.upd 16 (.int IntTy.i32 1) }
  have hbr0 : StepCall prog s (.branch 0 1 7) (.jump 1) s := by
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
  have hbr1 : StepCall prog s2 (.branch 3 2 7) (.jump 2) s2 := by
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
  have hbr2 : StepCall prog s6 (.branch 7 7 3) (.jump 3) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hc8 : StepCall prog s6 (.const 8 (.int IntTy.u32 2)) .normal t1 :=
    StepCall.lift StepF.const
  have hsub : StepCall prog t1 (.bin 9 .sub (some IntTy.u32) 5 8) .normal t2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (coreTri n))
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreTri]
  have hc10 : StepCall prog t2 (.const 10 (.int IntTy.u32 3)) .normal t3 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog t3 (.bin 11 .mul (some IntTy.u32) 9 10) .normal t4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (coreTri n)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (coreNeedOut n))
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreNeedOut]
  have hf3 : StepCall prog t4 (.field 12 0 32) .normal t5 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 32))
    · simpa [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl3 : StepCall prog t5 (.load 13 .ptr 12) .normal t6 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 32)) (v := .ptr ob oo)
    · simp [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hout
  have hbr3 : StepCall prog t6 (.branch 13 4 9) (.jump 4) t6 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr ob oo) (b := true)
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hf4 : StepCall prog t6 (.field 14 0 40) .normal u1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 40))
    · simpa [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl4 : StepCall prog u1 (.load 15 (.int IntTy.u32) 14) .normal u2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 40)) (v := .int IntTy.u32 cap)
    · simp [u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hcap
  have hlt2 : StepCall prog u2 (.bin 16 .lt (some IntTy.u32) 15 11) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 cap) (vb := .int IntTy.u32 (coreNeedOut n))
      (v := .int IntTy.i32 1)
    · simp [u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hcapLT]
  have hbr4 : StepCall prog u3 (.branch 16 9 5) (.jump 9) u3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hro3 : u3.ro = false := by
    simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]
  have hrun0 : RunsCall prog s polygonCorePrefix.blocks[0].toList (.jump 1) s := by
    simp only [polygonCorePrefix]
    exact RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonCorePrefix.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonCorePrefix.blocks[2].toList (.jump 3) s6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  have hrun3 : RunsCall prog s6 polygonCorePrefix.blocks[3].toList (.jump 4) t6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hc8 (RunsCall.step hsub (RunsCall.step hc10
      (RunsCall.step hmul (RunsCall.step hf3 (RunsCall.step hl3
      (RunsCall.stop hbr3 (by simp)))))))
  have hrun4 : RunsCall prog t6 polygonCorePrefix.blocks[4].toList (.jump 9) u3 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf4 (RunsCall.step hl4
      (RunsCall.step hlt2 (RunsCall.stop hbr4 (by simp))))
  obtain ⟨sF, hrun9, hmem⟩ := coreOOMRun u3 rb ro R
    (by simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd, hres])
    hR hrlen hro3
  refine ⟨sF, ?_, ?_⟩
  · exact BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
      (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3
      (BlockRunsCall.jump hrun4 (BlockRunsCall.ret hrun9)))))
  · exact hmem

theorem polygon_core_prefix_scratch_setup_refines
    (s : State) (db dbo pb po n cap ss ob oo rb ro : Nat) (D R S : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 64 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32) (hn3 : 3 ≤ n)
    (hres : s.locals 1 = some (.ptr rb ro))
    (hR : s.mem rb = some R) (hrlen : ro + 20 ≤ R.length)
    (hout : Memory.load s.mem .ptr (.ptr db (dbo + 32)) = .ok (.ptr ob oo))
    (hcap : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 40)) =
      .ok (.int IntTy.u32 cap))
    (hcapOK : coreNeedOut n ≤ cap)
    (hscratch : Memory.load s.mem .ptr (.ptr db (dbo + 48)) = .ok (.ptr ob oo))
    (hsize : Memory.load s.mem (.int IntTy.u64) (.ptr db (dbo + 56)) =
      .ok (.int IntTy.u64 ss))
    (hss : scratchM n ≤ ss)
    (hS : s.mem ob = some S)
    (hbound : oo + alignM 32 16 ≤ S.length)
    (hwb1 : oo + alignM 32 16 + wbO1 n ≤ S.length)
    (hwb2 : oo + alignM 32 16 + wbO2 n ≤ S.length)
    (hwb3 : oo + alignM 32 16 + wbO3 n ≤ S.length)
    (hro : s.ro = false) :
    let S4 :=
      wbS4 (wbS3 (wbS2 (wbS1 S ob oo ob (oo + alignM 32 16)) ob oo ob
        (oo + alignM 32 16) n) ob oo ob (oo + alignM 32 16) n)
        ob oo ob (oo + alignM 32 16) n
    ∃ sF, BlockRunsCall prog s polygonCorePrefix 0 (.ret none) sF ∧
      sF.mem ob = some S4 := by
  dsimp only
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 0) }
  let t1 : State := { s6 with locals := s6.locals.upd 8 (.int IntTy.u32 2) }
  let t2 : State := { t1 with locals := t1.locals.upd 9 (.int IntTy.u32 (coreTri n)) }
  let t3 : State := { t2 with locals := t2.locals.upd 10 (.int IntTy.u32 3) }
  let t4 : State := { t3 with locals := t3.locals.upd 11 (.int IntTy.u32 (coreNeedOut n)) }
  let t5 : State := { t4 with locals := t4.locals.upd 12 (.ptr db (dbo + 32)) }
  let t6 : State := { t5 with locals := t5.locals.upd 13 (.ptr ob oo) }
  let u1 : State := { t6 with locals := t6.locals.upd 14 (.ptr db (dbo + 40)) }
  let u2 : State := { u1 with locals := u1.locals.upd 15 (.int IntTy.u32 cap) }
  let u3 : State := { u2 with locals := u2.locals.upd 16 (.int IntTy.i32 0) }
  let v1 : State := { u3 with locals := u3.locals.upd 17 (.int IntTy.u64 (scratchM n)) }
  let v2 : State := { v1 with locals := v1.locals.upd 18 (.ptr db (dbo + 48)) }
  let v3 : State := { v2 with locals := v2.locals.upd 19 (.ptr ob oo) }
  let w1 : State := { v3 with locals := v3.locals.upd 20 (.ptr db (dbo + 56)) }
  let w2 : State := { w1 with locals := w1.locals.upd 21 (.int IntTy.u64 ss) }
  let w3 : State := { w2 with locals := w2.locals.upd 22 (.int IntTy.i32 0) }
  have hbr0 : StepCall prog s (.branch 0 1 7) (.jump 1) s := by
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
  have hbr1 : StepCall prog s2 (.branch 3 2 7) (.jump 2) s2 := by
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
  have hbr2 : StepCall prog s6 (.branch 7 7 3) (.jump 3) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hc8 : StepCall prog s6 (.const 8 (.int IntTy.u32 2)) .normal t1 :=
    StepCall.lift StepF.const
  have hsub : StepCall prog t1 (.bin 9 .sub (some IntTy.u32) 5 8) .normal t2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (coreTri n))
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreTri]
  have hc10 : StepCall prog t2 (.const 10 (.int IntTy.u32 3)) .normal t3 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog t3 (.bin 11 .mul (some IntTy.u32) 9 10) .normal t4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (coreTri n)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (coreNeedOut n))
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, coreNeedOut]
  have hf3 : StepCall prog t4 (.field 12 0 32) .normal t5 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 32))
    · simpa [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl3 : StepCall prog t5 (.load 13 .ptr 12) .normal t6 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 32)) (v := .ptr ob oo)
    · simp [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hout
  have hbr3 : StepCall prog t6 (.branch 13 4 9) (.jump 4) t6 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr ob oo) (b := true)
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hf4 : StepCall prog t6 (.field 14 0 40) .normal u1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 40))
    · simpa [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl4 : StepCall prog u1 (.load 15 (.int IntTy.u32) 14) .normal u2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 40)) (v := .int IntTy.u32 cap)
    · simp [u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1] using hcap
  have hge : StepCall prog u2 (.bin 16 .lt (some IntTy.u32) 15 11) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 cap) (vb := .int IntTy.u32 (coreNeedOut n))
      (v := .int IntTy.i32 0)
    · simp [u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hcapOK]
  have hbr4 : StepCall prog u3 (.branch 16 9 5) (.jump 5) u3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hro3 : u3.ro = false := by
    simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]
  have hcall : StepCall prog u3 (.call (some 17) 5 #[5]) .normal v1 := by
    simpa [v1] using tobj_tess_scratch_size_call_summary u3 17 5 n
      (by simp [u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd])
      hn32 hro3
  have hf5 : StepCall prog v1 (.field 18 0 48) .normal v2 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 48))
    · simpa [v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
        using h0
    · simp [v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hD, hlen]
      omega
  have hl5 : StepCall prog v2 (.load 19 .ptr 18) .normal v3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 48)) (v := .ptr ob oo)
    · simp [v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1]
        using hscratch
  have hbr5 : StepCall prog v3 (.branch 19 6 9) (.jump 6) v3 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr ob oo) (b := true)
    · simp [v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hf6 : StepCall prog v3 (.field 20 0 56) .normal w1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 56))
    · simpa [v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
        using h0
    · simp [v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hD, hlen]
      omega
  have hl6 : StepCall prog w1 (.load 21 (.int IntTy.u64) 20) .normal w2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 56)) (v := .int IntTy.u64 ss)
    · simp [w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1]
        using hsize
  have hlt6 : StepCall prog w2 (.bin 22 .lt (some IntTy.u64) 21 17) .normal w3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 ss) (vb := .int IntTy.u64 (scratchM n))
      (v := .int IntTy.i32 0)
    · simp [w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u64, IntTy.i32, hss]
  have hbr6 : StepCall prog w3 (.branch 22 9 8) (.jump 8) w3 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hro6 : w3.ro = false := by
    simp [w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]

  have hro5 : v3.ro = false := by
    simp [v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1, s6, s5, s4, s3, s2, s1, hro]
  have hrun0 : RunsCall prog s polygonCorePrefix.blocks[0].toList (.jump 1) s := by
    simp only [polygonCorePrefix]
    exact RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonCorePrefix.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonCorePrefix.blocks[2].toList (.jump 3) s6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  have hrun3 : RunsCall prog s6 polygonCorePrefix.blocks[3].toList (.jump 4) t6 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hc8 (RunsCall.step hsub (RunsCall.step hc10
      (RunsCall.step hmul (RunsCall.step hf3 (RunsCall.step hl3
      (RunsCall.stop hbr3 (by simp)))))))
  have hrun4 : RunsCall prog t6 polygonCorePrefix.blocks[4].toList (.jump 5) u3 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf4 (RunsCall.step hl4
      (RunsCall.step hge (RunsCall.stop hbr4 (by simp))))
  have hrun5 : RunsCall prog u3 polygonCorePrefix.blocks[5].toList (.jump 6) v3 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hcall (RunsCall.step hf5 (RunsCall.step hl5
      (RunsCall.stop hbr5 (by simp))))
  have hrun6 : RunsCall prog v3 polygonCorePrefix.blocks[6].toList (.jump 8) w3 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hf6 (RunsCall.step hl6
      (RunsCall.step hlt6 (RunsCall.stop hbr6 (by simp))))
  let x1 : State := { w3 with locals := w3.locals.upd 27 (.int IntTy.u64 32) }
  let x2 : State := { x1 with locals := x1.locals.upd 28 (.int IntTy.u64 16) }
  let x3 : State := { x2 with locals := x2.locals.upd 29 (.int IntTy.u64 (alignM 32 16)) }
  let x4 : State := { x3 with locals := x3.locals.upd 30 (.ptr ob (oo + alignM 32 16)) }
  have hc27 : StepCall prog w3 (.const 27 (.int IntTy.u64 32)) .normal x1 :=
    StepCall.lift StepF.const
  have hc28 : StepCall prog x1 (.const 28 (.int IntTy.u64 16)) .normal x2 :=
    StepCall.lift StepF.const
  have hcallA : StepCall prog x2 (.call (some 29) 4 #[27, 28]) .normal x3 := by
    simpa [x3] using tobj_tess_align_call_summary x2 29 27 28 32 16
      (by simp [x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1,
        s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1,
        s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1,
        s6, s5, s4, s3, s2, s1, hro])
  have hidx : StepCall prog x3 (.index 30 19 29 1) .normal x4 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr ob oo) (t := IntTy.u64) (n := alignM 32 16)
      (p' := .ptr ob (oo + alignM 32 16))
    · simp [x3, x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1,
        s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [x3, x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1,
        s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [x3, x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2, t1,
        s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hS, hbound]
      exact hbound
  let S4 :=
    wbS4 (wbS3 (wbS2 (wbS1 S ob oo ob (oo + alignM 32 16)) ob oo ob
      (oo + alignM 32 16) n) ob oo ob (oo + alignM 32 16) n)
      ob oo ob (oo + alignM 32 16) n
  obtain ⟨sC, hbind, hmem, _⟩ := tobj_tess_work_bind_call_summary x4 19 30 17 5
    ob oo ob (oo + alignM 32 16) n S S
    (by simp [x4, x3, x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2,
      t1, s6, s5, s4, s3, s2, s1, readArgs, Locals.upd])
    hn32
    (by simp [x4, x3, x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2,
      t1, s6, s5, s4, s3, s2, s1, hS])
    (by simpa [alignM_32_16] using hbound)
    (by simp [x4, x3, x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2,
      t1, s6, s5, s4, s3, s2, s1, hS])
    hwb1 hwb2 hwb3
    (by simp [x4, x3, x2, x1, w3, w2, w1, v3, v2, v1, u3, u2, u1, t6, t5, t4, t3, t2,
      t1, s6, s5, s4, s3, s2, s1, hro])
  let x5 : State := { x4 with mem := sC.mem }
  have hbind' : StepCall prog x4 (.call none 7 #[19, 30, 17, 5]) .normal x5 := by
    simpa [x5] using hbind
  have hret8 : StepCall prog x5 (.ret none) (.ret none) x5 :=
    StepCall.lift StepF.retNone
  have hrun8 : RunsCall prog w3 polygonCorePrefix.blocks[8].toList (.ret none) x5 := by
    simp only [polygonCorePrefix]
    exact RunsCall.step hc27 (RunsCall.step hc28 (RunsCall.step hcallA
      (RunsCall.step hidx (RunsCall.step hbind'
      (RunsCall.stop hret8 (by simp))))))
  refine ⟨x5, ?_, ?_⟩
  · exact BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
      (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3
      (BlockRunsCall.jump hrun4 (BlockRunsCall.jump hrun5
      (BlockRunsCall.jump hrun6 (BlockRunsCall.ret hrun8)))))))
  · simpa [x5, S4] using hmem



def coreArgsB : List Instr :=
  [.field 31 0 0,
   .load 32 (.ptr) 31,
   .field 33 0 16,
   .load 34 (.ptr) 33,
   .field 35 0 24,
   .load 36 (.int IntTy.u32) 35]

/-- Marshalling of `desc->points`, `desc->normal`, and `desc->flags` for the
    projection call that follows `tobj_tess_work_bind`. -/
theorem polygon_core_project_args_refines
    (s : State) (db dbo pb po nb no flags : Nat) (D : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 32 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnormal : Memory.load s.mem .ptr (.ptr db (dbo + 16)) = .ok (.ptr nb no))
    (hflags : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 24)) =
      .ok (.int IntTy.u32 flags)) :
    ∃ sF, RunsCall prog s coreArgsB .normal sF ∧
      sF.locals 32 = some (.ptr pb po) ∧
      sF.locals 34 = some (.ptr nb no) ∧
      sF.locals 36 = some (.int IntTy.u32 flags) ∧
      sF.mem = s.mem := by
  let s1 : State := { s with locals := s.locals.upd 31 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 32 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 33 (.ptr db (dbo + 16)) }
  let s4 : State := { s3 with locals := s3.locals.upd 34 (.ptr nb no) }
  let s5 : State := { s4 with locals := s4.locals.upd 35 (.ptr db (dbo + 24)) }
  let s6 : State := { s5 with locals := s5.locals.upd 36 (.int IntTy.u32 flags) }
  have hf1 : StepCall prog s (.field 31 0 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db dbo)
    · exact h0
    · simp [Memory.ptrAddN, hD, hlen]
      omega
  have hl1 : StepCall prog s1 (.load 32 .ptr 31) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db dbo) (v := .ptr pb po)
    · simp [s1, Locals.upd]
    · simpa [s1] using hpoints
  have hf2 : StepCall prog s2 (.field 33 0 16) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 16))
    · simpa [s2, s1, Locals.upd] using h0
    · simp [s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl2 : StepCall prog s3 (.load 34 .ptr 33) .normal s4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 16)) (v := .ptr nb no)
    · simp [s3, s2, s1, Locals.upd]
    · simpa [s3, s2, s1] using hnormal
  have hf3 : StepCall prog s4 (.field 35 0 24) .normal s5 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 24))
    · simpa [s4, s3, s2, s1, Locals.upd] using h0
    · simp [s4, s3, s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl3 : StepCall prog s5 (.load 36 (.int IntTy.u32) 35) .normal s6 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 24)) (v := .int IntTy.u32 flags)
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simpa [s5, s4, s3, s2, s1] using hflags
  have hrun : RunsCall prog s coreArgsB .normal s6 := by
    unfold coreArgsB
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.step hf2
      (RunsCall.step hl2 (RunsCall.step hf3 (RunsCall.step hl3 RunsCall.nil)))))
  refine ⟨s6, hrun, ?_, ?_, ?_, ?_⟩
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s6, s5, s4, s3, s2, s1]


theorem polygon_core_finite_scan_call
    (s : State) (pb po n : Nat) (P : Block) (dst : Reg)
    (h3 : s.locals 3 = some (.ptr pb po))
    (h5 : s.locals 5 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hall : ∀ j, j < scanLimit n → pointFinite P po j = true)
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 11 #[3, 5]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 1) } := by
  exact tobj_tess_finite_scan_call_summary s dst 3 5 pb po n P
    (readArgs_pair h3 h5) hn32 hP hlen hall hro


def polygonCoreStepBlock2 : Array Instr :=
  #[.field 4 0 8,
    .load 5 (.int IntTy.u32) 4,
    .const 6 (.int IntTy.u32 3),
    .bin 7 .lt (some IntTy.u32) 5 6,
    .branch 7 7 11]

def polygonCoreScanDispatch : Array Instr :=
  #[.call (some 37) 11 #[3, 5],
    .branch 37 3 7]

/-- A core variant with the finite scan inserted between the `n < 3` test and
    the output/scratch checks. -/
def polygonCoreScanPrefix : Func :=
  { polygonCorePrefix with
    blocks := (polygonCorePrefix.blocks.set! 2 polygonCoreStepBlock2).push
      polygonCoreScanDispatch }

theorem polygon_core_scan_dispatch_success
    (s sCall : State)
    (hcall : StepCall prog s (.call (some 37) 11 #[3, 5]) .normal sCall)
    (h37 : sCall.locals 37 = some (.int IntTy.i32 1)) :
    RunsCall prog s polygonCoreScanDispatch.toList (.jump 3) sCall := by
  have hbr : StepCall prog sCall (.branch 37 3 7) (.jump 3) sCall := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · exact h37
    · simp [Memory.truthy]
  simp [polygonCoreScanDispatch]
  exact RunsCall.step hcall (RunsCall.stop hbr (by simp))

theorem polygon_core_scan_dispatch_failure
    (s sCall : State)
    (hcall : StepCall prog s (.call (some 37) 11 #[3, 5]) .normal sCall)
    (h37 : sCall.locals 37 = some (.int IntTy.i32 0)) :
    RunsCall prog s polygonCoreScanDispatch.toList (.jump 7) sCall := by
  have hbr : StepCall prog sCall (.branch 37 3 7) (.jump 7) sCall := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · exact h37
    · simp [Memory.truthy]
  simp [polygonCoreScanDispatch]
  exact RunsCall.step hcall (RunsCall.stop hbr (by simp))


theorem polygon_core_scan_failure_dispatch_refines
    (s : State) (pb po n : Nat) (P : Block) (j : Nat)
    (h3 : s.locals 3 = some (.ptr pb po))
    (h5 : s.locals 5 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hj : j < scanLimit n)
    (hfinj : pointFinite P po j = false)
    (hall : ∀ i, i < j → pointFinite P po i = true)
    (hro : s.ro = false) :
    let sCall := { s with locals := s.locals.upd 37 (.int IntTy.i32 0) }
    RunsCall prog s polygonCoreScanDispatch.toList (.jump 7) sCall := by
  dsimp only
  let sCall : State := { s with locals := s.locals.upd 37 (.int IntTy.i32 0) }
  have hcall : StepCall prog s (.call (some 37) 11 #[3, 5]) .normal sCall := by
    simpa [sCall] using
      tobj_tess_finite_scan_fail_call_summary s 37 3 5 pb po n P j
        (readArgs_pair h3 h5) hn32 hP hlen hj hfinj hall hro
  exact polygon_core_scan_dispatch_failure s sCall hcall
    (by simp [sCall, Locals.upd])

end Obj.C0
