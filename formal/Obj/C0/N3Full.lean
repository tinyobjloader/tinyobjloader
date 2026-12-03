import Obj.C0.N3Prepare
import Obj.C0.Orient2d

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Full n==3 refinement

A single program holds `flatFmaxFunc`, `scale6Func`, `orient2dFunc` and
`n3Func`. This slice loads six `p2d` values, computes `ar` and `thresh` via
proved call summaries, and dispatches to the status write. No assumption
parameters for `ar`/`thresh`.
-/

def n3FullProg : Prog := flatScaleProg2 ++ #[orient2dFunc, n3Func]
def fid_orient2d_full : Nat := flatScaleProg2.size
def fid_n3_full : Nat := flatScaleProg2.size + 1
def fid_scale6_full : Nat := prog.size + 1

theorem orient2d_full_call_summary (s : State) (dst r0 r1 r2 r3 r4 r5 : Reg)
    (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals r0 = some (.f64 a0))
    (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0))
    (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0))
    (h5 : s.locals r5 = some (.f64 c1)) :
    StepCall n3FullProg s
      (.call (some dst) fid_orient2d_full #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)) } := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hf : n3FullProg.getFunc fid_orient2d_full = some orient2dFunc := by
    change (flatScaleProg2 ++ #[orient2dFunc, n3Func])[flatScaleProg2.size]? = some orient2dFunc
    simp
  have hrun2 : BlockRunsCall n3FullProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF :=
    blockRunsCall_weaken_append (p := flatScaleProg2) (q := #[orient2dFunc, n3Func])
      (blockRunsCall_weaken_append (p := flatScaleProg1) (q := #[scale6Func])
        (blockRunsCall_weaken_append (p := prog) (q := #[flatFmaxFunc]) hrun))
  have hstep := StepCall.callSome (p := n3FullProg) (dst := dst) (f := fid_orient2d_full)
    (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := orient2dFunc)
    (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) hf rfl hrun2
  simpa [frame, hmem] using hstep

/-- IEEE-754 bits of `1e-9` (`TOBJ_TESS_REL`). -/
def relBits : Nat := 0x3E112E0BE826D695

def n3ComputeNoRet : List Instr :=
  loadP2d6 ++
  [.call (some 16) fid_orient2d_full #[10, 11, 12, 13, 14, 15],
   .call (some 17) 9 #[16],
   .call (some 18) fid_scale6_full #[10, 11, 12, 13, 14, 15],
   .fbin 19 .mul .f64 18 18,
   .const 20 (.f64 relBits),
   .fbin 21 .mul .f64 19 20]

def n3ComputeFunc : Func where
  params := #[2]
  entry := 0
  blocks := #[((n3ComputeNoRet ++ [Instr.ret none]) : List Instr).toArray]

theorem n3_compute_refines (s : State) (wb wo : Nat) (W : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (hW : s.mem wb = some W)
    (hlen : wo + 48 ≤ W.length)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall n3FullProg s n3ComputeFunc 0 (.ret none) sF ∧
      sF.locals 17 = some (.f64
        (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))) ∧
      sF.locals 21 = some (.f64
        (nwMul (nwMul (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
          (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) relBits)) ∧
      (∀ r, r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
        r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 →
        sF.locals r = s.locals r) ∧
      sF.mem = s.mem := by
  obtain ⟨u1, hload, hl10, hl11, hl12, hl13, hl14, hl15, huW, huro, hlother, hmemLoad, hroLoad⟩ :=
    load_p2d6_refines s wb wo W h2 hW hlen hro
  have hload2 : RunsCall n3FullProg s loadP2d6 .normal u1 :=
    runsCall_weaken_append (p := flatScaleProg2) (q := #[orient2dFunc, n3Func])
      (runsCall_weaken_append (p := flatScaleProg1) (q := #[scale6Func])
        (runsCall_weaken_append (p := prog) (q := #[flatFmaxFunc]) hload))
  -- orient2d
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc2 := nwMul sc sc
  let th := nwMul sc2 relBits
  let u2 := { u1 with locals := u1.locals.upd 16 (.f64
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) }
  have hcallO := orient2d_full_call_summary u1 16 10 11 12 13 14 15
      (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
      hl10 hl11 hl12 hl13 hl14 hl15
  have hlocO : u2.locals 16 = some (.f64
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) := by simp [u2, Locals.upd]
  -- dabs
  have hcallD : StepCall n3FullProg u2 (.call (some 17) 9 #[16]) .normal
      { u2 with locals := u2.locals.upd 17 (.f64
          (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
            (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))) } := by
    have hbase := tobj_dabs_call_summary u2 17 16
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
      (by rw [hlocO]) (by rw [huro]; exact hro)
    exact stepCall_weaken_append (p := prog) (q := #[flatFmaxFunc, scale6Func,
      orient2dFunc, n3Func]) hbase
  let u3 := { u2 with locals := u2.locals.upd 17 (.f64 ar) }
  -- scale6
  have hcallS : StepCall n3FullProg u3 (.call (some 18) fid_scale6_full #[10,11,12,13,14,15])
      .normal { u3 with locals := u3.locals.upd 18 (.f64
        (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) } := by
    have hbase := scale6_call_summary u3 18 10 11 12 13 14 15
      (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
      (by
        change u1.locals 10 = some (.f64 (pf64d W wo 0))
        exact hl10)
      (by
        change u1.locals 11 = some (.f64 (pf64d W wo 8))
        exact hl11)
      (by
        change u1.locals 12 = some (.f64 (pf64d W wo 16))
        exact hl12)
      (by
        change u1.locals 13 = some (.f64 (pf64d W wo 24))
        exact hl13)
      (by
        change u1.locals 14 = some (.f64 (pf64d W wo 32))
        exact hl14)
      (by
        change u1.locals 15 = some (.f64 (pf64d W wo 40))
        exact hl15)
      (by rw [huro, hro])
    exact stepCall_weaken_append (p := flatScaleProg2) (q := #[orient2dFunc, n3Func]) hbase
  let u4 := { u3 with locals := u3.locals.upd 18 (.f64 sc) }
  let u5 := { u4 with locals := u4.locals.upd 19 (.f64 sc2) }
  have hmul1 : StepCall n3FullProg u4 (.fbin 19 .mul .f64 18 18) .normal u5 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 sc) (vb := .f64 sc) (v := .f64 sc2)
    · simp [u5, u4, Locals.upd]
    · simp [u5, u4, Locals.upd]
    · simp [sc2, nwMul, Memory.evalFBin]
  let u6 := { u5 with locals := u5.locals.upd 20 (.f64 relBits) }
  have hc20 : StepCall n3FullProg u5 (.const 20 (.f64 relBits)) .normal u6 :=
    StepCall.lift StepF.const
  let u7 := { u6 with locals := u6.locals.upd 21 (.f64 th) }
  have hmul2 : StepCall n3FullProg u6 (.fbin 21 .mul .f64 19 20) .normal u7 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 sc2) (vb := .f64 relBits) (v := .f64 th)
    · simp [u7, u6, u5, Locals.upd]
    · simp [u7, u6, Locals.upd]
    · simp [th, nwMul, Memory.evalFBin]
  have hret : StepCall n3FullProg u7 (.ret none) (.ret none) u7 := StepCall.lift StepF.retNone
  have hrun : BlockRunsCall n3FullProg s n3ComputeFunc 0 (.ret none) u7 := by
    unfold n3ComputeFunc n3ComputeNoRet
    exact BlockRunsCall.ret (RunsCall.append_normal hload2
      (RunsCall.step hcallO (RunsCall.step hcallD (RunsCall.step hcallS
      (RunsCall.step hmul1 (RunsCall.step hc20 (RunsCall.step hmul2
      (RunsCall.stop hret (by simp)))))))))
  refine ⟨u7, hrun, ?_, ?_, ?_, ?_⟩
  · change u7.locals 17 = some (.f64 ar)
    simp [u7, u6, u5, u4, u3, Locals.upd]
  · change u7.locals 21 = some (.f64 th)
    simp [u7, u6, Locals.upd]
  · intro r hr8 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21
    simp [u7, u6, u5, u4, u3, u2, Locals.upd, hr16, hr17, hr18, hr19, hr20, hr21]
    exact hlother r hr8 hr10 hr11 hr12 hr13 hr14 hr15
  · rw [show u7.mem = u1.mem by simp [u7, u6, u5, u4, u3, u2]]
    exact hmemLoad

theorem n3_compute_prefix_refines (s : State) (wb wo : Nat) (W : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (hW : s.mem wb = some W)
    (hlen : wo + 48 ≤ W.length)
    (hro : s.ro = false) :
    ∃ sF, RunsCall n3FullProg s n3ComputeNoRet .normal sF ∧
      sF.locals 17 = some (.f64
        (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))) ∧
      sF.locals 21 = some (.f64
        (nwMul (nwMul (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
          (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) relBits)) ∧
      (∀ r, r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
        r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 →
        sF.locals r = s.locals r) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro := by
  obtain ⟨u1, hload, hl10, hl11, hl12, hl13, hl14, hl15, huW, huro, hlother, hmemLoad, hroLoad⟩ :=
    load_p2d6_refines s wb wo W h2 hW hlen hro
  have hload2 : RunsCall n3FullProg s loadP2d6 .normal u1 :=
    runsCall_weaken_append (p := flatScaleProg2) (q := #[orient2dFunc, n3Func])
      (runsCall_weaken_append (p := flatScaleProg1) (q := #[scale6Func])
        (runsCall_weaken_append (p := prog) (q := #[flatFmaxFunc]) hload))
  -- orient2d
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc2 := nwMul sc sc
  let th := nwMul sc2 relBits
  let u2 := { u1 with locals := u1.locals.upd 16 (.f64
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) }
  have hcallO := orient2d_full_call_summary u1 16 10 11 12 13 14 15
      (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
      hl10 hl11 hl12 hl13 hl14 hl15
  have hlocO : u2.locals 16 = some (.f64
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) := by simp [u2, Locals.upd]
  -- dabs
  have hcallD : StepCall n3FullProg u2 (.call (some 17) 9 #[16]) .normal
      { u2 with locals := u2.locals.upd 17 (.f64
          (dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
            (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)))) } := by
    have hbase := tobj_dabs_call_summary u2 17 16
      (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
        (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
      (by rw [hlocO]) (by rw [huro]; exact hro)
    exact stepCall_weaken_append (p := prog) (q := #[flatFmaxFunc, scale6Func,
      orient2dFunc, n3Func]) hbase
  let u3 := { u2 with locals := u2.locals.upd 17 (.f64 ar) }
  -- scale6
  have hcallS : StepCall n3FullProg u3 (.call (some 18) fid_scale6_full #[10,11,12,13,14,15])
      .normal { u3 with locals := u3.locals.upd 18 (.f64
        (scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
          (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))) } := by
    have hbase := scale6_call_summary u3 18 10 11 12 13 14 15
      (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
      (by
        change u1.locals 10 = some (.f64 (pf64d W wo 0))
        exact hl10)
      (by
        change u1.locals 11 = some (.f64 (pf64d W wo 8))
        exact hl11)
      (by
        change u1.locals 12 = some (.f64 (pf64d W wo 16))
        exact hl12)
      (by
        change u1.locals 13 = some (.f64 (pf64d W wo 24))
        exact hl13)
      (by
        change u1.locals 14 = some (.f64 (pf64d W wo 32))
        exact hl14)
      (by
        change u1.locals 15 = some (.f64 (pf64d W wo 40))
        exact hl15)
      (by rw [huro, hro])
    exact stepCall_weaken_append (p := flatScaleProg2) (q := #[orient2dFunc, n3Func]) hbase
  let u4 := { u3 with locals := u3.locals.upd 18 (.f64 sc) }
  let u5 := { u4 with locals := u4.locals.upd 19 (.f64 sc2) }
  have hmul1 : StepCall n3FullProg u4 (.fbin 19 .mul .f64 18 18) .normal u5 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 sc) (vb := .f64 sc) (v := .f64 sc2)
    · simp [u5, u4, Locals.upd]
    · simp [u5, u4, Locals.upd]
    · simp [sc2, nwMul, Memory.evalFBin]
  let u6 := { u5 with locals := u5.locals.upd 20 (.f64 relBits) }
  have hc20 : StepCall n3FullProg u5 (.const 20 (.f64 relBits)) .normal u6 :=
    StepCall.lift StepF.const
  let u7 := { u6 with locals := u6.locals.upd 21 (.f64 th) }
  have hmul2 : StepCall n3FullProg u6 (.fbin 21 .mul .f64 19 20) .normal u7 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 sc2) (vb := .f64 relBits) (v := .f64 th)
    · simp [u7, u6, u5, Locals.upd]
    · simp [u7, u6, Locals.upd]
    · simp [th, nwMul, Memory.evalFBin]
  have hret : StepCall n3FullProg u7 (.ret none) (.ret none) u7 := StepCall.lift StepF.retNone
  have hrun : RunsCall n3FullProg s n3ComputeNoRet .normal u7 := by
    unfold n3ComputeNoRet
    exact RunsCall.append_normal hload2
      (RunsCall.step hcallO (RunsCall.step hcallD (RunsCall.step hcallS
      (RunsCall.step hmul1 (RunsCall.step hc20 (RunsCall.step hmul2 RunsCall.nil))))))
  refine ⟨u7, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · change u7.locals 17 = some (.f64 ar)
    simp [u7, u6, u5, u4, u3, Locals.upd]
  · change u7.locals 21 = some (.f64 th)
    simp [u7, u6, Locals.upd]
  · intro r hr8 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21
    simp [u7, u6, u5, u4, u3, u2, Locals.upd, hr16, hr17, hr18, hr19, hr20, hr21]
    exact hlother r hr8 hr10 hr11 hr12 hr13 hr14 hr15
  · rw [show u7.mem = u1.mem by simp [u7, u6, u5, u4, u3, u2]]
    exact hmemLoad
  · rw [show u7.ro = u1.ro by simp [u7, u6, u5, u4, u3, u2]]
    exact hroLoad

end Obj.C0
