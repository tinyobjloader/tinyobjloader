import Obj.C0.FallbackWrite
import Obj.C0.Emit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Polygon core: n == 3 path

Models the `n == 3` branch of `tobj_tess_polygon_core`: emit (0,1,2), compare
`ar <= thresh`, then write the status field. The arithmetic prefix that
produces `ar` and `thresh` is supplied as explicit assumptions.
-/

def polyStatusOK : Nat := 0      -- TOBJ_TESS_OK
def polyStatusDeg : Nat := 1     -- TOBJ_TESS_DEGENERATE_BESTEFFORT

/-- Status value for `ar <= thresh`. -/
def n3Status (ar thresh : Nat) : Nat :=
  if Float.lt (Memory.f64Of thresh) (Memory.f64Of ar) = true then polyStatusOK
  else polyStatusDeg

/-- Call-shaped refinement of `tobj_tess_emit` (no return value). -/
theorem emit_call_summary (s : State) (ob oo kb ko a b c k : Nat) (O K : Block)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 a))
    (h3 : s.locals 3 = some (.int IntTy.u32 b))
    (h4 : s.locals 4 = some (.int IntTy.u32 c))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hne : ob ≠ kb)
    (hro : s.ro = false) :
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 c)
    let K1 := splice K ko (encodeLE 4 (emitKN k))
    ∃ sM, StepCall prog s (.call none 8 #[0, 1, 2, 3, 4]) .normal sM ∧
      sM.mem ob = some O3 ∧
      sM.mem kb = some K1 ∧
      sM.locals = s.locals ∧
      sM.ro = s.ro ∧
      (∀ x, x ≠ ob → x ≠ kb → sM.mem x = s.mem x) := by
  dsimp only
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 a,
    .int IntTy.u32 b, .int IntTy.u32 c]
  let frame : State := ⟨frameLocals tobj_tess_emit.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by
    simp [frame, vs, frameLocals, tobj_tess_emit, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by
    simp [frame, vs, frameLocals, tobj_tess_emit, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.int IntTy.u32 a) := by
    simp [frame, vs, frameLocals, tobj_tess_emit, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.int IntTy.u32 b) := by
    simp [frame, vs, frameLocals, tobj_tess_emit, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.int IntTy.u32 c) := by
    simp [frame, vs, frameLocals, tobj_tess_emit, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have hfO : frame.mem ob = some O := by simp [frame, hO]
  have hfK : frame.mem kb = some K := by simp [frame, hK]
  have hfload : Memory.load frame.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k) := by simpa [frame] using hload
  have hfro : frame.ro = false := by simp [frame, hro]
  obtain ⟨sF, hF, hO3, hK1, hmemOther⟩ :=
    tobj_tess_emit_refines frame ob oo kb ko a b c k O K
      hf0 hf1 hf2 hf3 hf4 hfO hfK hfload hb0 hb1 hb2 hbk hne hfro
  have hargs : readArgs s.locals #[0, 1, 2, 3, 4] =
      some #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 a, .int IntTy.u32 b,
        .int IntTy.u32 c] := by
    simp [readArgs, h0, h1, h2, h3, h4]
  have hstep := StepCall.callNone (p := prog) (f := 8) (args := #[0, 1, 2, 3, 4])
    (vs := vs) (fn := tobj_tess_emit) (v := none) (s' := sF)
    hargs rfl rfl hF
  refine ⟨{ s with mem := sF.mem }, hstep, ?_, ?_, rfl, rfl, ?_⟩
  · simpa using hO3
  · simpa using hK1
  · intro x hxob hxkb
    rw [hmemOther x hxob hxkb]

theorem store_i32 (m : Mem) (b o v : Nat) (R : Block)
    (hr : m b = some R) (h : o + 4 ≤ R.length) :
    Memory.store m (.int IntTy.i32) (.ptr b o) (.int IntTy.i32 v) =
      .ok (m.upd b (splice R o (encodeLE 4 v))) := by
  simp [Memory.store, writeBytes_eq, hr, h, IntTy.i32, IntTy.bytes]

theorem write_status_refines (s : State) (rb rof st : Nat) (R : Block)
    (h5 : s.locals 5 = some (.ptr rb rof))
    (h9 : s.locals 9 = some (.int IntTy.i32 st))
    (hR : s.mem rb = some R)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hro : s.ro = false) :
    let R1 := splice R (rof + 12) (encodeLE 4 st)
    ∃ sF, RunsCall prog s
      [.field 10 5 12, .store (.int IntTy.i32) 10 9] .normal sF ∧
      sF.mem rb = some R1 ∧
      (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 10 (.ptr rb (rof + 12)) }
  let u2 : State := { u1 with mem := u1.mem.upd rb (splice R (rof + 12) (encodeLE 4 st)) }
  have hf : StepF prog s (.field 10 5 12) .normal u1 := by
    apply StepF.field (pv := .ptr rb rof) (p' := .ptr rb (rof + 12))
    · exact h5
    · have h12 : rof + 12 ≤ R.length := by omega
      simp [Memory.ptrAddN, hR, h12]
  have hst : StepF prog u1 (.store (.int IntTy.i32) 10 9) .normal u2 := by
    apply StepF.store (pv := .ptr rb (rof + 12)) (v := .int IntTy.i32 st)
      (m' := u1.mem.upd rb (splice R (rof + 12) (encodeLE 4 st)))
    · simp [u1, Locals.upd]
    · simpa [u1, Locals.upd] using h9
    · simp [u1, hro]
    · have hu1R : u1.mem rb = some R := by simp [u1, hR]
      simpa [u2] using store_i32 u1.mem rb (rof + 12) st R hu1R hRoff
  have hrun : RunsF prog s
      [.field 10 5 12, .store (.int IntTy.i32) 10 9] .normal u2 :=
    RunsF.step hf (RunsF.step hst RunsF.nil)
  refine ⟨u2, RunsF.toRunsCall hrun, ?_, ?_⟩
  · simp [u2, u1, hR]
  · intro x hx
    simp [u2, u1, hx]

def n3WriteBlock : List Instr := [
  .field 10 5 12,
  .store (.int IntTy.i32) 10 9,
  .ret none]

def n3Func : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7]
  entry := 0
  blocks := #[
    [.call none 8 #[0, 1, 2, 3, 4], .fbin 8 .lt .f64 7 6,
     .branch 8 1 2].toArray,
    [.const 9 (.int IntTy.i32 polyStatusOK), .jump 3].toArray,
    [.const 9 (.int IntTy.i32 polyStatusDeg), .jump 3].toArray,
    n3WriteBlock.toArray
  ]

theorem n3Func_eq0 : n3Func.block 0 =
    [.call none 8 #[0, 1, 2, 3, 4], .fbin 8 .lt .f64 7 6, .branch 8 1 2] := rfl
theorem n3Func_eq1 : n3Func.block 1 =
    [.const 9 (.int IntTy.i32 polyStatusOK), .jump 3] := rfl
theorem n3Func_eq2 : n3Func.block 2 =
    [.const 9 (.int IntTy.i32 polyStatusDeg), .jump 3] := rfl
theorem n3Func_eq3 : n3Func.block 3 = n3WriteBlock := rfl

theorem n3_refines
    (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (a b c k ar thresh : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 a))
    (h3 : s.locals 3 = some (.int IntTy.u32 b))
    (h4 : s.locals 4 = some (.int IntTy.u32 c))
    (h5 : s.locals 5 = some (.ptr rb rof))
    (h6 : s.locals 6 = some (.f64 ar))
    (h7 : s.locals 7 = some (.f64 thresh))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 c)
    let K1 := splice K ko (encodeLE 4 (emitKN k))
    let st := n3Status ar thresh
    let R1 := splice R (rof + 12) (encodeLE 4 st)
    ∃ sF, BlockRunsCall prog s n3Func 0 (.ret none) sF ∧
      sF.mem ob = some O3 ∧
      sF.mem kb = some K1 ∧
      sF.mem rb = some R1 ∧
      (∀ x, x ≠ ob → x ≠ kb → x ≠ rb → sF.mem x = s.mem x) := by
  dsimp only
  obtain ⟨u1, hcall, hO3, hK1, hlocU, hroU, hmemOtherU⟩ :=
    emit_call_summary s ob oo kb ko a b c k O K
      h0 h1 h2 h3 h4 hO hK hload hb0 hb1 hb2 hbk hneOK hro
  have hu1_5 : u1.locals 5 = some (.ptr rb rof) := by rw [hlocU]; exact h5
  have hu1_6 : u1.locals 6 = some (.f64 ar) := by rw [hlocU]; exact h6
  have hu1_7 : u1.locals 7 = some (.f64 thresh) := by rw [hlocU]; exact h7
  have hu1_R : u1.mem rb = some R := by
    rw [hmemOtherU rb (by omega) (by omega)]
    exact hR
  have hu1_ro : u1.ro = false := by rw [hroU]; exact hro
  by_cases hle : Float.lt (Memory.f64Of thresh) (Memory.f64Of ar) = true
  · let v1 : State := { u1 with locals := u1.locals.upd 8 (.int IntTy.i32 1) }
    have hbin : StepCall prog u1 (.fbin 8 .lt .f64 7 6) .normal v1 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 thresh) (vb := .f64 ar) (v := .int IntTy.i32 1)
      · exact hu1_7
      · exact hu1_6
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hle]
    have hbr : StepCall prog v1 (.branch 8 1 2) (.jump 1) v1 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [v1, Locals.upd]
      · simp [Memory.truthy]
    have htest : RunsCall prog s (n3Func.block 0) (.jump 1) v1 := by
      rw [n3Func_eq0]
      exact RunsCall.step hcall (RunsCall.step hbin (RunsCall.stop hbr (by simp)))
    let v2 : State := { v1 with locals := v1.locals.upd 9 (.int IntTy.i32 polyStatusOK) }
    have hc9 : StepCall prog v1 (.const 9 (.int IntTy.i32 polyStatusOK)) .normal v2 :=
      StepCall.lift StepF.const
    have hj3 : StepCall prog v2 (.jump 3) (.jump 3) v2 :=
      StepCall.lift (StepF.jump (target := 3))
    have hdeg : RunsCall prog v1 (n3Func.block 1) (.jump 3) v2 := by
      rw [n3Func_eq1]
      exact RunsCall.step hc9 (RunsCall.stop hj3 (by simp))
    obtain ⟨sF, hwrite, hRF, hmemW⟩ :=
      write_status_refines v2 rb rof polyStatusOK R
        (by simpa [v2, v1, Locals.upd] using hu1_5)
        (by simp [v2, Locals.upd]) hu1_R hRoff hu1_ro
    have hrunWrite : RunsCall prog v2 (n3Func.block 3) (.ret none) sF := by
      rw [n3Func_eq3]
      exact RunsCall.append_normal hwrite (by
        have hret : StepCall prog sF (.ret none) (.ret none) sF := StepCall.lift StepF.retNone
        exact RunsCall.stop hret (by simp))
    refine ⟨sF, BlockRunsCall.jump htest
      (BlockRunsCall.jump hdeg (BlockRunsCall.ret hrunWrite)), ?_, ?_, ?_, ?_⟩
    · have hFob : sF.mem ob = u1.mem ob := by
        rw [hmemW ob hneOR]
      exact hFob.symm ▸ hO3
    · have hFkb : sF.mem kb = u1.mem kb := by
        rw [hmemW kb hneKR]
      exact hFkb.symm ▸ hK1
    · simpa [n3Status, hle] using hRF
    · intro x hxob hxkb hxrb
      rw [hmemW x hxrb]
      rw [hmemOtherU x hxob hxkb]
  · let v1 : State := { u1 with locals := u1.locals.upd 8 (.int IntTy.i32 0) }
    have hbin : StepCall prog u1 (.fbin 8 .lt .f64 7 6) .normal v1 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 thresh) (vb := .f64 ar) (v := .int IntTy.i32 0)
      · exact hu1_7
      · exact hu1_6
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hle]
    have hbr : StepCall prog v1 (.branch 8 1 2) (.jump 2) v1 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [v1, Locals.upd]
      · simp [Memory.truthy]
    have htest : RunsCall prog s (n3Func.block 0) (.jump 2) v1 := by
      rw [n3Func_eq0]
      exact RunsCall.step hcall (RunsCall.step hbin (RunsCall.stop hbr (by simp)))
    let v2 : State := { v1 with locals := v1.locals.upd 9 (.int IntTy.i32 polyStatusDeg) }
    have hc9 : StepCall prog v1 (.const 9 (.int IntTy.i32 polyStatusDeg)) .normal v2 :=
      StepCall.lift StepF.const
    have hj3 : StepCall prog v2 (.jump 3) (.jump 3) v2 :=
      StepCall.lift (StepF.jump (target := 3))
    have hok : RunsCall prog v1 (n3Func.block 2) (.jump 3) v2 := by
      rw [n3Func_eq2]
      exact RunsCall.step hc9 (RunsCall.stop hj3 (by simp))
    obtain ⟨sF, hwrite, hRF, hmemW⟩ :=
      write_status_refines v2 rb rof polyStatusDeg R
        (by simpa [v2, v1, Locals.upd] using hu1_5)
        (by simp [v2, Locals.upd]) hu1_R hRoff hu1_ro
    have hrunWrite : RunsCall prog v2 (n3Func.block 3) (.ret none) sF := by
      rw [n3Func_eq3]
      exact RunsCall.append_normal hwrite (by
        have hret : StepCall prog sF (.ret none) (.ret none) sF := StepCall.lift StepF.retNone
        exact RunsCall.stop hret (by simp))
    refine ⟨sF, BlockRunsCall.jump htest
      (BlockRunsCall.jump hok (BlockRunsCall.ret hrunWrite)), ?_, ?_, ?_, ?_⟩
    · have hFob : sF.mem ob = u1.mem ob := by
        rw [hmemW ob hneOR]
      exact hFob.symm ▸ hO3
    · have hFkb : sF.mem kb = u1.mem kb := by
        rw [hmemW kb hneKR]
      exact hFkb.symm ▸ hK1
    · simpa [n3Status, hle] using hRF
    · intro x hxob hxkb hxrb
      rw [hmemW x hxrb]
      rw [hmemOtherU x hxob hxkb]

end Obj.C0
