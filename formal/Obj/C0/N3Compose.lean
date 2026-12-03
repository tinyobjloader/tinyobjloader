import Obj.C0.N3Full
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Full n==3 composition

Inlines the emit/status blocks after the proved compute prefix. Uses
`n3FullProg` directly to avoid program-identity mismatch.
-/

def n3FullFunc : Func where
  params := #[0, 1, 2, 30]
  entry := 0
  blocks := #[
    ((n3ComputeNoRet ++
      [.mov 6 17, .mov 7 21,
       .const 2 (.int IntTy.u32 0), .const 3 (.int IntTy.u32 1),
       .const 4 (.int IntTy.u32 2), .mov 5 30, .jump 1]) : List Instr).toArray,
    ([.call none 8 #[0, 1, 2, 3, 4], .jump 2] : List Instr).toArray,
    ([.fbin 31 .lt .f64 7 6, .branch 31 3 4] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusOK), .jump 5] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusDeg), .jump 5] : List Instr).toArray,
    ([.field 33 5 12, .store (.int IntTy.i32) 33 32, .ret none] : List Instr).toArray
  ]

theorem n3FullFunc_eq0 : n3FullFunc.block 0 =
    n3ComputeNoRet ++ [.mov 6 17, .mov 7 21, .const 2 (.int IntTy.u32 0),
      .const 3 (.int IntTy.u32 1), .const 4 (.int IntTy.u32 2), .mov 5 30, .jump 1] := rfl
theorem n3FullFunc_eq1 : n3FullFunc.block 1 = [.call none 8 #[0, 1, 2, 3, 4], .jump 2] := rfl
theorem n3FullFunc_eq2 : n3FullFunc.block 2 = [.fbin 31 .lt .f64 7 6, .branch 31 3 4] := rfl
theorem n3FullFunc_eq3 : n3FullFunc.block 3 = [.const 32 (.int IntTy.i32 polyStatusOK), .jump 5] := rfl
theorem n3FullFunc_eq4 : n3FullFunc.block 4 = [.const 32 (.int IntTy.i32 polyStatusDeg), .jump 5] := rfl
theorem n3FullFunc_eq5 : n3FullFunc.block 5 = [.field 33 5 12, .store (.int IntTy.i32) 33 32, .ret none] := rfl

theorem write_status32_refines (s : State) (rb rof st : Nat) (R : Block)
    (h5 : s.locals 5 = some (.ptr rb rof))
    (h32 : s.locals 32 = some (.int IntTy.i32 st))
    (hR : s.mem rb = some R)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hro : s.ro = false) :
    let R1 := splice R (rof + 12) (encodeLE 4 st)
    ∃ sF, RunsCall prog s
      [.field 33 5 12, .store (.int IntTy.i32) 33 32] .normal sF ∧
      sF.mem rb = some R1 ∧
      (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 33 (.ptr rb (rof + 12)) }
  let u2 : State := { u1 with mem := u1.mem.upd rb (splice R (rof + 12) (encodeLE 4 st)) }
  have hf : StepF prog s (.field 33 5 12) .normal u1 := by
    apply StepF.field (pv := .ptr rb rof) (p' := .ptr rb (rof + 12))
    · exact h5
    · have h12 : rof + 12 ≤ R.length := by omega
      simp [Memory.ptrAddN, hR, h12]
  have hst : StepF prog u1 (.store (.int IntTy.i32) 33 32) .normal u2 := by
    apply StepF.store (pv := .ptr rb (rof + 12)) (v := .int IntTy.i32 st)
      (m' := u1.mem.upd rb (splice R (rof + 12) (encodeLE 4 st)))
    · simp [u1, Locals.upd]
    · simpa [u1, Locals.upd] using h32
    · simp [u1, hro]
    · have hu1R : u1.mem rb = some R := by simp [u1, hR]
      simpa [u2] using store_i32 u1.mem rb (rof + 12) st R hu1R hRoff
  have hrun : RunsF prog s
      [.field 33 5 12, .store (.int IntTy.i32) 33 32] .normal u2 :=
    RunsF.step hf (RunsF.step hst RunsF.nil)
  refine ⟨u2, RunsF.toRunsCall hrun, ?_, ?_⟩
  · simp [u2, u1, hR]
  · intro x hx
    simp [u2, u1, hx]

theorem n3_setup_refines (s : State) (wb wo rb rof : Nat) (W R : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
    (hW : s.mem wb = some W)
    (hR : s.mem rb = some R)
    (hWlen : wo + 48 ≤ W.length)
    (hro : s.ro = false) :
    let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
    let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
    let th := nwMul (nwMul sc sc) relBits
    ∃ sF, RunsCall n3FullProg s (n3FullFunc.block 0) (.jump 1) sF ∧
      sF.locals 0 = s.locals 0 ∧
      sF.locals 1 = s.locals 1 ∧
      sF.locals 2 = some (.int IntTy.u32 0) ∧
      sF.locals 3 = some (.int IntTy.u32 1) ∧
      sF.locals 4 = some (.int IntTy.u32 2) ∧
      sF.locals 5 = some (.ptr rb rof) ∧
      sF.locals 6 = some (.f64 ar) ∧
      sF.locals 7 = some (.f64 th) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro := by
  dsimp only
  obtain ⟨u1, hrunC, h17, h21, hlother, hmemC, hroC⟩ :=
    n3_compute_prefix_refines s wb wo W h2 hW hWlen hro
  have hlreg (r : Nat) (hr8 : r ≠ 8) (hr10 : r ≠ 10) (hr11 : r ≠ 11)
      (hr12 : r ≠ 12) (hr13 : r ≠ 13) (hr14 : r ≠ 14) (hr15 : r ≠ 15)
      (hr16 : r ≠ 16) (hr17 : r ≠ 17) (hr18 : r ≠ 18) (hr19 : r ≠ 19)
      (hr20 : r ≠ 20) (hr21 : r ≠ 21) : u1.locals r = s.locals r :=
    hlother r hr8 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21
  have hl0 : u1.locals 0 = s.locals 0 := by apply hlreg <;> decide
  have hl1 : u1.locals 1 = s.locals 1 := by apply hlreg <;> decide
  have hl30 : u1.locals 30 = s.locals 30 := by apply hlreg <;> decide
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let th := nwMul (nwMul sc sc) relBits
  let u2 := { u1 with locals := (u1.locals.upd 6 (.f64 ar)).upd 7 (.f64 th) }
  have hmov6 : StepCall n3FullProg u1 (.mov 6 17) .normal
      { u1 with locals := u1.locals.upd 6 (.f64 ar) } := by
    apply StepCall.lift
    apply StepF.mov
    rw [h17]
  have hmov7 : StepCall n3FullProg { u1 with locals := u1.locals.upd 6 (.f64 ar) }
      (.mov 7 21) .normal u2 := by
    apply StepCall.lift
    apply StepF.mov
    simp [u2, Locals.upd]
    exact h21
  let u3 := { u2 with locals := (u2.locals.upd 2 (.int IntTy.u32 0)).upd 3 (.int IntTy.u32 1) }
  let u4 := { u3 with locals := u3.locals.upd 4 (.int IntTy.u32 2) }
  let u5 := { u4 with locals := u4.locals.upd 5 (.ptr rb rof) }
  have hc2 : StepCall n3FullProg u2 (.const 2 (.int IntTy.u32 0)) .normal
      { u2 with locals := u2.locals.upd 2 (.int IntTy.u32 0) } := StepCall.lift StepF.const
  have hc3 : StepCall n3FullProg { u2 with locals := u2.locals.upd 2 (.int IntTy.u32 0) }
      (.const 3 (.int IntTy.u32 1)) .normal u3 := StepCall.lift StepF.const
  have hc4 : StepCall n3FullProg u3 (.const 4 (.int IntTy.u32 2)) .normal u4 :=
    StepCall.lift StepF.const
  have hmov5 : StepCall n3FullProg u4 (.mov 5 30) .normal u5 := by
    apply StepCall.lift
    apply StepF.mov
    rw [show u4.locals 30 = u1.locals 30 by simp [u4, u3, u2, Locals.upd], hl30]
    exact h30
  have hj1 : StepCall n3FullProg u5 (.jump 1) (.jump 1) u5 :=
    StepCall.lift (StepF.jump (target := 1))
  have hrun : RunsCall n3FullProg s (n3FullFunc.block 0) (.jump 1) u5 := by
    rw [n3FullFunc_eq0]
    exact RunsCall.append_normal hrunC (RunsCall.step hmov6 (RunsCall.step hmov7
      (RunsCall.step hc2 (RunsCall.step hc3 (RunsCall.step hc4
      (RunsCall.step hmov5 (RunsCall.stop hj1 (by simp))))))))
  refine ⟨u5, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show u5.locals 0 = u1.locals 0 by simp [u5, u4, u3, u2, Locals.upd]]
    exact hl0
  · rw [show u5.locals 1 = u1.locals 1 by simp [u5, u4, u3, u2, Locals.upd]]
    exact hl1
  · simp [u5, u4, u3, Locals.upd]
  · rfl
  · rfl
  · simp [u5, Locals.upd, h30]
  · rfl
  · rfl
  · rw [show u5.mem = u1.mem by simp [u5, u4, u3, u2]]
    exact hmemC
  · rw [show u5.ro = u1.ro by simp [u5, u4, u3, u2]]
    exact hroC

theorem n3_full_refines
    (s : State) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block)
    (k : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
    let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
      (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
    let th := nwMul (nwMul sc sc) relBits
    ∃ sF, BlockRunsCall n3FullProg s n3FullFunc 0 (.ret none) sF ∧
      sF.mem ob = some (let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
        let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
        splice O2 (oo + emitI2 k * 4) (encodeLE 4 2)) ∧
      sF.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
      sF.mem rb = some (splice R (rof + 12) (encodeLE 4 (n3Status ar th))) := by
  dsimp only
  obtain ⟨u, hrunSetup, hloc0, hloc1, hloc2, hloc3, hloc4, hloc5, hloc6, hloc7, hmemU, hroU⟩ :=
    n3_setup_refines s wb wo rb rof W R h2 h30 hW hR hWlen hro
  have hOu : u.mem ob = some O := by rw [hmemU]; exact hO
  have hKu : u.mem kb = some K := by rw [hmemU]; exact hK
  have hloadU : Memory.load u.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k) := by rw [hmemU]; exact hload
  have h0u : u.locals 0 = some (.ptr ob oo) := by rw [hloc0]; exact h0
  have h1u : u.locals 1 = some (.ptr kb ko) := by rw [hloc1]; exact h1
  obtain ⟨e1, hemit, hO3, hK1, hlocE, hroE, hmemE⟩ :=
    emit_call_summary u ob oo kb ko 0 1 2 k O K
      h0u h1u hloc2 hloc3 hloc4 hOu hKu hloadU
      hb0 hb1 hb2 hbk hneOK (by rw [hroU]; exact hro)
  have hemit2 : StepCall n3FullProg u (.call none 8 #[0, 1, 2, 3, 4]) .normal e1 := by
    change StepCall (flatScaleProg2 ++ #[orient2dFunc, n3Func]) u
      (.call none 8 #[0, 1, 2, 3, 4]) .normal e1
    exact stepCall_weaken_append (p := flatScaleProg2) (q := #[orient2dFunc, n3Func])
      (stepCall_weaken_append (p := flatScaleProg1) (q := #[scale6Func])
        (stepCall_weaken_append (p := prog) (q := #[flatFmaxFunc]) hemit))
  have hj2 : StepCall n3FullProg e1 (.jump 2) (.jump 2) e1 :=
    StepCall.lift (StepF.jump (target := 2))
  have hb1run : RunsCall n3FullProg u (n3FullFunc.block 1) (.jump 2) e1 := by
    rw [n3FullFunc_eq1]
    exact RunsCall.step hemit2 (RunsCall.stop hj2 (by simp))
  -- test
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let th := nwMul (nwMul sc sc) relBits
  by_cases hlt : Float.lt (Memory.f64Of th) (Memory.f64Of ar) = true
  · let e2 := { e1 with locals := e1.locals.upd 31 (.int IntTy.i32 1) }
    have hbin : StepCall n3FullProg e1 (.fbin 31 .lt .f64 7 6) .normal e2 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 th) (vb := .f64 ar) (v := .int IntTy.i32 1)
      · rw [hlocE]; exact hloc7
      · rw [hlocE]; exact hloc6
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepCall n3FullProg e2 (.branch 31 3 4) (.jump 3) e2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [e2, Locals.upd]
      · simp [Memory.truthy]
    have hb2run : RunsCall n3FullProg e1 (n3FullFunc.block 2) (.jump 3) e2 := by
      rw [n3FullFunc_eq2]
      exact RunsCall.step hbin (RunsCall.stop hbr (by simp))
    let e3 := { e2 with locals := e2.locals.upd 32 (.int IntTy.i32 polyStatusOK) }
    have hc32 : StepCall n3FullProg e2 (.const 32 (.int IntTy.i32 polyStatusOK)) .normal e3 :=
      StepCall.lift StepF.const
    have hj5 : StepCall n3FullProg e3 (.jump 5) (.jump 5) e3 :=
      StepCall.lift (StepF.jump (target := 5))
    have hb3run : RunsCall n3FullProg e2 (n3FullFunc.block 3) (.jump 5) e3 := by
      rw [n3FullFunc_eq3]
      exact RunsCall.step hc32 (RunsCall.stop hj5 (by simp))
    have hRe : e3.mem rb = some R := by
      have hE1R : e1.mem rb = u.mem rb := hmemE rb (Ne.symm hneOR) (Ne.symm hneKR)
      rw [show e3.mem rb = e1.mem rb by simp [e3, e2], hE1R, hmemU]
      exact hR
    have hroE' : e3.ro = false := by
      rw [show e3.ro = e1.ro by rfl, hroE, hroU]
      exact hro
    obtain ⟨w, hwrite0, hRf, hmemW⟩ :=
      write_status32_refines e3 rb rof polyStatusOK R
        (by
          rw [show e3.locals 5 = e1.locals 5 by simp [e3, e2, Locals.upd]]
          rw [hlocE]
          exact hloc5)
        (by simp [e3, Locals.upd]) hRe hRoff hroE'
    have hwrite : RunsCall n3FullProg e3
        [.field 33 5 12, .store (.int IntTy.i32) 33 32] .normal w :=
      runsCall_weaken_append (p := prog) (q := #[flatFmaxFunc, scale6Func, orient2dFunc, n3Func]) hwrite0
    have hret0 : StepCall prog w (.ret none) (.ret none) w := StepCall.lift StepF.retNone
    have hret : StepCall n3FullProg w (.ret none) (.ret none) w :=
      stepCall_weaken_append (p := prog) (q := #[flatFmaxFunc, scale6Func, orient2dFunc, n3Func]) hret0
    have hb5run : RunsCall n3FullProg e3 (n3FullFunc.block 5) (.ret none) w := by
      rw [n3FullFunc_eq5]
      exact RunsCall.append_normal hwrite (RunsCall.stop hret (by simp))
    refine ⟨w, BlockRunsCall.jump hrunSetup (BlockRunsCall.jump hb1run
      (BlockRunsCall.jump hb2run (BlockRunsCall.jump hb3run
      (BlockRunsCall.ret hb5run)))), ?_, ?_, ?_⟩
    · have hw : w.mem ob = e3.mem ob := hmemW ob hneOR
      rw [hw]
      rw [show e3.mem ob = e1.mem ob by simp [e3, e2]]
      exact hO3
    · have hw : w.mem kb = e3.mem kb := hmemW kb hneKR
      rw [hw]
      rw [show e3.mem kb = e1.mem kb by simp [e3, e2]]
      exact hK1
    · have hs : n3Status ar th = polyStatusOK := by simp [n3Status, hlt]
      rw [hs]
      exact hRf
  · let e2 := { e1 with locals := e1.locals.upd 31 (.int IntTy.i32 0) }
    have hbin : StepCall n3FullProg e1 (.fbin 31 .lt .f64 7 6) .normal e2 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 th) (vb := .f64 ar) (v := .int IntTy.i32 0)
      · rw [hlocE]; exact hloc7
      · rw [hlocE]; exact hloc6
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepCall n3FullProg e2 (.branch 31 3 4) (.jump 4) e2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [e2, Locals.upd]
      · simp [Memory.truthy]
    have hb2run : RunsCall n3FullProg e1 (n3FullFunc.block 2) (.jump 4) e2 := by
      rw [n3FullFunc_eq2]
      exact RunsCall.step hbin (RunsCall.stop hbr (by simp))
    let e3 := { e2 with locals := e2.locals.upd 32 (.int IntTy.i32 polyStatusDeg) }
    have hc32 : StepCall n3FullProg e2 (.const 32 (.int IntTy.i32 polyStatusDeg)) .normal e3 :=
      StepCall.lift StepF.const
    have hj5 : StepCall n3FullProg e3 (.jump 5) (.jump 5) e3 :=
      StepCall.lift (StepF.jump (target := 5))
    have hb4run : RunsCall n3FullProg e2 (n3FullFunc.block 4) (.jump 5) e3 := by
      rw [n3FullFunc_eq4]
      exact RunsCall.step hc32 (RunsCall.stop hj5 (by simp))
    have hRe : e3.mem rb = some R := by
      have hE1R : e1.mem rb = u.mem rb := hmemE rb (Ne.symm hneOR) (Ne.symm hneKR)
      rw [show e3.mem rb = e1.mem rb by simp [e3, e2], hE1R, hmemU]
      exact hR
    have hroE' : e3.ro = false := by
      rw [show e3.ro = e1.ro by rfl, hroE, hroU]
      exact hro
    obtain ⟨w, hwrite0, hRf, hmemW⟩ :=
      write_status32_refines e3 rb rof polyStatusDeg R
        (by
          rw [show e3.locals 5 = e1.locals 5 by simp [e3, e2, Locals.upd]]
          rw [hlocE]
          exact hloc5)
        (by rfl) hRe hRoff hroE'
    have hwrite : RunsCall n3FullProg e3
        [.field 33 5 12, .store (.int IntTy.i32) 33 32] .normal w :=
      runsCall_weaken_append (p := prog) (q := #[flatFmaxFunc, scale6Func, orient2dFunc, n3Func]) hwrite0
    have hret0 : StepCall prog w (.ret none) (.ret none) w := StepCall.lift StepF.retNone
    have hret : StepCall n3FullProg w (.ret none) (.ret none) w :=
      stepCall_weaken_append (p := prog) (q := #[flatFmaxFunc, scale6Func, orient2dFunc, n3Func]) hret0
    have hb5run : RunsCall n3FullProg e3 (n3FullFunc.block 5) (.ret none) w := by
      rw [n3FullFunc_eq5]
      exact RunsCall.append_normal hwrite (RunsCall.stop hret (by simp))
    refine ⟨w, BlockRunsCall.jump hrunSetup (BlockRunsCall.jump hb1run
      (BlockRunsCall.jump hb2run (BlockRunsCall.jump hb4run
      (BlockRunsCall.ret hb5run)))), ?_, ?_, ?_⟩
    · have hw : w.mem ob = e3.mem ob := hmemW ob hneOR
      rw [hw]
      rw [show e3.mem ob = e1.mem ob by simp [e3, e2]]
      exact hO3
    · have hw : w.mem kb = e3.mem kb := hmemW kb hneKR
      rw [hw]
      rw [show e3.mem kb = e1.mem kb by simp [e3, e2]]
      exact hK1
    · have hs : n3Status ar th = polyStatusDeg := by simp [n3Status, hlt]
      rw [hs]
      exact hRf

end Obj.C0
