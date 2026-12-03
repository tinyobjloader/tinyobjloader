import Obj.C0.PolyCore4

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

def emitPairInstrs (a1 b1 c1 a2 b2 c2 : Nat) : List Instr :=
  [.const 20 (.int IntTy.u32 a1), .const 21 (.int IntTy.u32 b1),
   .const 22 (.int IntTy.u32 c1),
   .call none 8 #[0, 1, 20, 21, 22],
   .const 20 (.int IntTy.u32 a2), .const 21 (.int IntTy.u32 b2),
   .const 22 (.int IntTy.u32 c2),
   .call none 8 #[0, 1, 20, 21, 22]]

theorem load_after_store_u32 (m : Mem) (b o v : Nat) (R : Block)
    (hr : m b = some R) (h : o + 4 ≤ R.length) (hv : v < 2 ^ 32) :
    Memory.load (m.upd b (splice R o (encodeLE 4 v))) (.int IntTy.u32) (.ptr b o) =
      .ok (.int IntTy.u32 v) := by
  have hsl : (splice R o (encodeLE 4 v)).length = R.length :=
    splice_length R o (encodeLE 4 v) h
  have ho : o ≤ R.length := by omega
  simp [Memory.load, readBytes, IntTy.u32, IntTy.bytes, hr, hsl, h]
  have hdrop := splice_inside R o (encodeLE 4 v) h
  simp only [encodeLE_length] at hdrop
  rw [hdrop]
  rw [decodeLE_encodeLE]
  simp [Nat.mod_eq_of_lt hv]

theorem emit_call_summary_regs (s : State) (ob oo kb ko a b c k : Nat) (O K : Block)
    (ra rb rc : Reg)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (ha : s.locals ra = some (.int IntTy.u32 a))
    (hb : s.locals rb = some (.int IntTy.u32 b))
    (hc : s.locals rc = some (.int IntTy.u32 c))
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
    ∃ sM, StepCall prog s (.call none 8 #[0, 1, ra, rb, rc]) .normal sM ∧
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
  have hargs : readArgs s.locals #[0, 1, ra, rb, rc] =
      some #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 a, .int IntTy.u32 b,
        .int IntTy.u32 c] := by
    simp [readArgs, h0, h1, ha, hb, hc]
  have hstep := StepCall.callNone (p := prog) (f := 8) (args := #[0, 1, ra, rb, rc])
    (vs := vs) (fn := tobj_tess_emit) (v := none) (s' := sF)
    hargs rfl rfl hF
  refine ⟨{ s with mem := sF.mem }, hstep, ?_, ?_, rfl, rfl, ?_⟩
  · simpa using hO3
  · simpa using hK1
  · intro x hxob hxkb
    rw [hmemOther x hxob hxkb]

theorem emit_pair_refines
    (s : State) (ob oo kb ko a1 b1 c1 a2 b2 c2 k : Nat) (O K : Block)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hk1lt : emitKN k < 2 ^ 32)
    (hne : ob ≠ kb)
    (hro : s.ro = false) :
    let k1 := emitKN k
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a1)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b1)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 c1)
    let K1 := splice K ko (encodeLE 4 k1)
    let O4 := splice O3 (oo + emitI k1 * 4) (encodeLE 4 a2)
    let O5 := splice O4 (oo + emitI1 k1 * 4) (encodeLE 4 b2)
    let O6 := splice O5 (oo + emitI2 k1 * 4) (encodeLE 4 c2)
    let K2 := splice K1 ko (encodeLE 4 (emitKN k1))
    ∃ sF, RunsCall prog s (emitPairInstrs a1 b1 c1 a2 b2 c2) .normal sF ∧
      sF.mem ob = some O6 ∧
      sF.mem kb = some K2 ∧
      (∀ x, x ≠ ob → x ≠ kb → sF.mem x = s.mem x) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → sF.locals r = s.locals r) ∧
      sF.ro = s.ro := by
  dsimp only
  let k1 := emitKN k
  let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a1)
  let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b1)
  let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 c1)
  let K1 := splice K ko (encodeLE 4 k1)
  have hc2a : StepCall prog s (.const 20 (.int IntTy.u32 a1)) .normal
      { s with locals := s.locals.upd 20 (.int IntTy.u32 a1) } := StepCall.lift StepF.const
  let s1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 a1) }
  have hc3a : StepCall prog s1 (.const 21 (.int IntTy.u32 b1)) .normal
      { s1 with locals := s1.locals.upd 21 (.int IntTy.u32 b1) } := StepCall.lift StepF.const
  let s2 := { s1 with locals := s1.locals.upd 21 (.int IntTy.u32 b1) }
  have hc4a : StepCall prog s2 (.const 22 (.int IntTy.u32 c1)) .normal
      { s2 with locals := s2.locals.upd 22 (.int IntTy.u32 c1) } := StepCall.lift StepF.const
  let s3 := { s2 with locals := s2.locals.upd 22 (.int IntTy.u32 c1) }
  obtain ⟨e1, hemit1, hO3, hK1, hloc1, hro1, hother1⟩ :=
    emit_call_summary_regs s3 ob oo kb ko a1 b1 c1 k O K 20 21 22
      (by simp [s3, s2, s1, Locals.upd, h0])
      (by simp [s3, s2, s1, Locals.upd, h1])
      (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, hO])
      (by simp [s3, s2, s1, hK])
      (by simpa [s3, s2, s1] using hload)
      hb0 hb1 hb2 hbk hne (by simp [s3, s2, s1, hro])
  -- second emit
  have hc2b : StepCall prog e1 (.const 20 (.int IntTy.u32 a2)) .normal
      { e1 with locals := e1.locals.upd 20 (.int IntTy.u32 a2) } := StepCall.lift StepF.const
  let e2 := { e1 with locals := e1.locals.upd 20 (.int IntTy.u32 a2) }
  have hc3b : StepCall prog e2 (.const 21 (.int IntTy.u32 b2)) .normal
      { e2 with locals := e2.locals.upd 21 (.int IntTy.u32 b2) } := StepCall.lift StepF.const
  let e3 := { e2 with locals := e2.locals.upd 21 (.int IntTy.u32 b2) }
  have hc4b : StepCall prog e3 (.const 22 (.int IntTy.u32 c2)) .normal
      { e3 with locals := e3.locals.upd 22 (.int IntTy.u32 c2) } := StepCall.lift StepF.const
  let e4 := { e3 with locals := e3.locals.upd 22 (.int IntTy.u32 c2) }
  have hbk1 : ko + 4 ≤ K1.length := by
    rw [show K1.length = K.length by simp [K1, splice_length K ko (encodeLE 4 k1) hbk]]
    exact hbk
  have hkcond : ko + 4 ≤ (splice K ko (encodeLE 4 (emitKN k))).length := by
    rw [splice_length K ko (encodeLE 4 (emitKN k)) hbk]
    exact hbk
  have hO1len : O1.length = O.length := by
    simp [O1, splice_length O (oo + emitI k * 4) (encodeLE 4 a1) hb0]
  have hO2len : O2.length = O.length := by
    simp [O2, hO1len, splice_length O1 (oo + emitI1 k * 4) (encodeLE 4 b1)
      (by rw [hO1len]; exact hb1)]
  have hO3len : O3.length = O.length := by
    simp [O3, hO2len, splice_length O2 (oo + emitI2 k * 4) (encodeLE 4 c1)
      (by rw [hO2len]; exact hb2)]
  have hb0'' : oo + emitI k1 * 4 + 4 ≤ O3.length := by
    rw [hO3len]
    simpa [k1] using hb0'
  have hb1'' : oo + emitI1 k1 * 4 + 4 ≤ O3.length := by
    rw [hO3len]
    simpa [k1] using hb1'
  have hb2'' : oo + emitI2 k1 * 4 + 4 ≤ O3.length := by
    rw [hO3len]
    simpa [k1] using hb2'
  have hload1 : Memory.load e4.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k1) := by
    have hdrop := splice_inside K ko (encodeLE 4 k1) hbk
    simp only [encodeLE_length] at hdrop
    simp [e4, e3, e2, hK1, Memory.load, readBytes, IntTy.u32, IntTy.bytes,
      hkcond, k1]
    rw [hdrop]
    rw [decodeLE_encodeLE]
    exact Nat.mod_eq_of_lt hk1lt
  obtain ⟨e5, hemit2, hO6, hK2, hloc2, hro2, hother2⟩ :=
    emit_call_summary_regs e4 ob oo kb ko a2 b2 c2 k1 O3 K1 20 21 22
      (by
        rw [show e4.locals 0 = e1.locals 0 by simp [e4, e3, e2, Locals.upd]]
        rw [hloc1]
        simp [s3, s2, s1, Locals.upd, h0])
      (by
        rw [show e4.locals 1 = e1.locals 1 by simp [e4, e3, e2, Locals.upd]]
        rw [hloc1]
        simp [s3, s2, s1, Locals.upd, h1])
      (by simp [e4, e3, e2, Locals.upd])
      (by simp [e4, e3, e2, Locals.upd])
      (by simp [e4, e3, e2, Locals.upd])
      (by simp [e4, e3, e2, hO3, O3, O2, O1])
      (by simp [e4, e3, e2, hK1, K1, k1])
      hload1 hb0'' hb1'' hb2'' hbk1 hne
      (by rw [show e4.ro = e1.ro by rfl, hro1]; simp [s3, s2, s1, hro])
  have hrun : RunsCall prog s (emitPairInstrs a1 b1 c1 a2 b2 c2) .normal e5 := by
    unfold emitPairInstrs
    exact RunsCall.step hc2a (RunsCall.step hc3a (RunsCall.step hc4a
      (RunsCall.step hemit1 (RunsCall.step hc2b (RunsCall.step hc3b
      (RunsCall.step hc4b (RunsCall.step hemit2 RunsCall.nil)))))))
  refine ⟨e5, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [k1] using hO6
  · simpa [k1] using hK2
  · intro x hxob hxkb
    have he5e4 : e5.mem x = e4.mem x := hother2 x hxob hxkb
    rw [he5e4]
    have he4e1 : e4.mem x = e1.mem x := by simp [e4, e3, e2]
    rw [he4e1]
    exact hother1 x hxob hxkb
  · intro r h20 h21 h22
    rw [hloc2]
    simp [e4, e3, e2, Locals.upd, h20, h21, h22]
    rw [hloc1]
    simp [s3, s2, s1, Locals.upd, h20, h21, h22]
  · rw [hro2]
    change e3.ro = s.ro
    change e1.ro = s.ro
    rw [hro1]

theorem write_status_refines_n4 (s : State) (rb rof st : Nat) (R : Block)
    (h4 : s.locals 4 = some (.ptr rb rof))
    (h3 : s.locals 3 = some (.int IntTy.i32 st))
    (hR : s.mem rb = some R)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hro : s.ro = false) :
    let R1 := splice R (rof + 12) (encodeLE 4 st)
    ∃ sF, RunsCall prog s
      [.field 10 4 12, .store (.int IntTy.i32) 10 3] .normal sF ∧
      sF.mem rb = some R1 ∧
      (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 10 (.ptr rb (rof + 12)) }
  let u2 : State := { u1 with mem := u1.mem.upd rb (splice R (rof + 12) (encodeLE 4 st)) }
  have hf : StepF prog s (.field 10 4 12) .normal u1 := by
    apply StepF.field (pv := .ptr rb rof) (p' := .ptr rb (rof + 12))
    · exact h4
    · have h12 : rof + 12 ≤ R.length := by omega
      simp [Memory.ptrAddN, hR, h12]
  have hst : StepF prog u1 (.store (.int IntTy.i32) 10 3) .normal u2 := by
    apply StepF.store (pv := .ptr rb (rof + 12)) (v := .int IntTy.i32 st)
      (m' := u1.mem.upd rb (splice R (rof + 12) (encodeLE 4 st)))
    · simp [u1, Locals.upd]
    · simpa [u1, Locals.upd] using h3
    · simp [u1, hro]
    · have hu1R : u1.mem rb = some R := by simp [u1, hR]
      simpa [u2] using store_i32 u1.mem rb (rof + 12) st R hu1R hRoff
  have hrun : RunsF prog s
      [.field 10 4 12, .store (.int IntTy.i32) 10 3] .normal u2 :=
    RunsF.step hf (RunsF.step hst RunsF.nil)
  refine ⟨u2, RunsF.toRunsCall hrun, ?_, ?_⟩
  · simp [u2, u1, hR]
  · intro x hx
    simp [u2, u1, hx]

theorem n4_refines
    (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (split02 status k : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 split02))
    (h3 : s.locals 3 = some (.int IntTy.i32 status))
    (h4 : s.locals 4 = some (.ptr rb rof))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    let k1 := emitKN k
    let K1 := splice K ko (encodeLE 4 k1)
    let K2 := splice K1 ko (encodeLE 4 (emitKN k1))
    let R1 := splice R (rof + 12) (encodeLE 4 status)
    ∃ sF, BlockRunsCall prog s n4Func 0 (.ret none) sF ∧
      sF.mem ob = some (if split02 = 0 then
          let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
          let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
          let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 3);
          let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 1);
          let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2);
          splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)
        else
          let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
          let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
          let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 2);
          let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 0);
          let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2);
          splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)) ∧
      sF.mem kb = some K2 ∧
      sF.mem rb = some R1 ∧
      (∀ x, x ≠ ob → x ≠ kb → x ≠ rb → sF.mem x = s.mem x) := by
  dsimp only
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 0) }
  have hc20 : StepCall prog s (.const 20 (.int IntTy.u32 0)) .normal u1 :=
    StepCall.lift StepF.const
  by_cases hs0 : split02 = 0
  · let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 1) }
    have heq : StepCall prog u1 (.bin 21 .eq (some IntTy.u32) 2 20) .normal u2 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 split02) (vb := .int IntTy.u32 0)
        (v := .int IntTy.i32 1)
      · simpa [u2, u1, Locals.upd, hs0] using h2
      · simp [u2, u1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hs0]
    have hbr : StepCall prog u2 (.branch 21 1 2) (.jump 1) u2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [u2, Locals.upd]
      · simp [Memory.truthy]
    have htest : RunsCall prog s (n4Func.block 0) (.jump 1) u2 := by
      rw [n4Func_eq0]
      exact RunsCall.step hc20 (RunsCall.step heq (RunsCall.stop hbr (by simp)))
    -- split02 == 0 -> n4Split13Emits
    obtain ⟨v1, hrunEmit, hO6, hK2, hotherEmit, hlocEmit, hroEmit⟩ :=
      emit_pair_refines u2 ob oo kb ko 0 1 3 1 2 3 k O K
        (by simp [u2, u1, Locals.upd, h0])
        (by simp [u2, u1, Locals.upd, h1])
        (by simp [u2, u1, hO]) (by simp [u2, u1, hK])
        (by simpa [u2, u1] using hload)
        hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hneOK (by simp [u2, u1, hro])
    have hj3 : StepCall prog v1 (.jump 3) (.jump 3) v1 :=
      StepCall.lift (StepF.jump (target := 3))
    have hb1 : RunsCall prog u2 (n4Func.block 1) (.jump 3) v1 := by
      rw [n4Func_eq1]
      exact RunsCall.append_normal hrunEmit (RunsCall.stop hj3 (by simp))
    obtain ⟨w1, hwrite, hRF, hmemW⟩ :=
      write_status_refines_n4 v1 rb rof status R
        (by
          rw [hlocEmit 4 (by decide) (by decide) (by decide)]
          simpa [u2, u1, Locals.upd] using h4)
        (by
          rw [hlocEmit 3 (by decide) (by decide) (by decide)]
          simpa [u2, u1, Locals.upd] using h3)
        (by rw [hotherEmit rb (Ne.symm hneOR) (Ne.symm hneKR)]; simpa [u2, u1] using hR)
        hRoff (by rw [hroEmit]; exact hro)
    have hrunWrite : RunsCall prog v1 (n4Func.block 3) (.ret none) w1 := by
      rw [n4Func_eq3]
      exact RunsCall.append_normal hwrite (by
        have hret : StepCall prog w1 (.ret none) (.ret none) w1 := StepCall.lift StepF.retNone
        exact RunsCall.stop hret (by simp))
    refine ⟨w1, BlockRunsCall.jump htest (BlockRunsCall.jump hb1
      (BlockRunsCall.ret hrunWrite)), ?_, ?_, ?_, ?_⟩
    · have hw1 : w1.mem ob = v1.mem ob := hmemW ob hneOR
      rw [hw1]
      simpa [hs0] using hO6
    · have hw1 : w1.mem kb = v1.mem kb := hmemW kb hneKR
      rw [hw1]
      simpa using hK2
    · simpa using hRF
    · intro x hxob hxkb hxrb
      rw [hmemW x hxrb]
      exact hotherEmit x hxob hxkb
  · let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 0) }
    have heq : StepCall prog u1 (.bin 21 .eq (some IntTy.u32) 2 20) .normal u2 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 split02) (vb := .int IntTy.u32 0)
        (v := .int IntTy.i32 0)
      · simpa [u2, u1, Locals.upd, hs0] using h2
      · simp [u2, u1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hs0]
    have hbr : StepCall prog u2 (.branch 21 1 2) (.jump 2) u2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [u2, Locals.upd]
      · simp [Memory.truthy]
    have htest : RunsCall prog s (n4Func.block 0) (.jump 2) u2 := by
      rw [n4Func_eq0]
      exact RunsCall.step hc20 (RunsCall.step heq (RunsCall.stop hbr (by simp)))
    obtain ⟨v1, hrunEmit, hO6, hK2, hotherEmit, hlocEmit, hroEmit⟩ :=
      emit_pair_refines u2 ob oo kb ko 0 1 2 0 2 3 k O K
        (by simp [u2, u1, Locals.upd, h0])
        (by simp [u2, u1, Locals.upd, h1])
        (by simp [u2, u1, hO]) (by simp [u2, u1, hK])
        (by simpa [u2, u1] using hload)
        hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hneOK (by simp [u2, u1, hro])
    have hj3 : StepCall prog v1 (.jump 3) (.jump 3) v1 :=
      StepCall.lift (StepF.jump (target := 3))
    have hb2 : RunsCall prog u2 (n4Func.block 2) (.jump 3) v1 := by
      rw [n4Func_eq2]
      exact RunsCall.append_normal hrunEmit (RunsCall.stop hj3 (by simp))
    obtain ⟨w1, hwrite, hRF, hmemW⟩ :=
      write_status_refines_n4 v1 rb rof status R
        (by
          rw [hlocEmit 4 (by decide) (by decide) (by decide)]
          simpa [u2, u1, Locals.upd] using h4)
        (by
          rw [hlocEmit 3 (by decide) (by decide) (by decide)]
          simpa [u2, u1, Locals.upd] using h3)
        (by rw [hotherEmit rb (Ne.symm hneOR) (Ne.symm hneKR)]; simpa [u2, u1] using hR)
        hRoff (by rw [hroEmit]; exact hro)
    have hrunWrite : RunsCall prog v1 (n4Func.block 3) (.ret none) w1 := by
      rw [n4Func_eq3]
      exact RunsCall.append_normal hwrite (by
        have hret : StepCall prog w1 (.ret none) (.ret none) w1 := StepCall.lift StepF.retNone
        exact RunsCall.stop hret (by simp))
    refine ⟨w1, BlockRunsCall.jump htest (BlockRunsCall.jump hb2
      (BlockRunsCall.ret hrunWrite)), ?_, ?_, ?_, ?_⟩
    · have hw1 : w1.mem ob = v1.mem ob := hmemW ob hneOR
      rw [hw1]
      simpa [hs0] using hO6
    · have hw1 : w1.mem kb = v1.mem kb := hmemW kb hneKR
      rw [hw1]
      simpa using hK2
    · simpa using hRF
    · intro x hxob hxkb hxrb
      rw [hmemW x hxrb]
      exact hotherEmit x hxob hxkb

end Obj.C0
