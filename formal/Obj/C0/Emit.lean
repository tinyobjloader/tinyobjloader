import Obj.C0.WorkBind

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Raw FlatC refinement of `tobj_tess_emit`

The generated body loads `*k`, writes the three corner indices at
`out[3*k .. 3*k+2]`, then stores `k+1` back through the counter pointer.
-/
namespace Obj.C0

open Obj.C0.Gen

def emitI (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((k : Int) * 3)
def emitI1 (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((emitI k : Int) + 1)
def emitI2 (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((emitI k : Int) + 2)
def emitKN (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((k : Int) + 1)

def emitB : List Instr :=
  [.load 5 (.int IntTy.u32) 1,
   .const 6 (.int IntTy.u32 3),
   .bin 7 .mul (some IntTy.u32) 5 6,
   .index 8 0 7 4,
   .store (.int IntTy.u32) 8 2,
   .const 9 (.int IntTy.u32 1),
   .bin 10 .add (some IntTy.u32) 7 9,
   .index 11 0 10 4,
   .store (.int IntTy.u32) 11 3,
   .const 12 (.int IntTy.u32 2),
   .bin 13 .add (some IntTy.u32) 7 12,
   .index 14 0 13 4,
   .store (.int IntTy.u32) 14 4,
   .const 15 (.int IntTy.u32 1),
   .bin 16 .add (some IntTy.u32) 5 15,
   .store (.int IntTy.u32) 1 16,
   .ret none]

theorem emitB_eq : tobj_tess_emit.block 0 = emitB := rfl

theorem store_u32 (m : Mem) (b o v : Nat) (R : Block)
    (hr : m b = some R) (h : o + 4 ≤ R.length) :
    Memory.store m (.int IntTy.u32) (.ptr b o) (.int IntTy.u32 v) =
      .ok (m.upd b (splice R o (encodeLE 4 v))) := by
  simp [Memory.store, writeBytes_eq, hr, h, IntTy.u32, IntTy.bytes]

theorem tobj_tess_emit_refines
    (s : State) (ob oo kb ko a b c k : Nat) (O K : Block)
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
    ∃ sF, BlockRunsCall prog s tobj_tess_emit 0 (.ret none) sF ∧
      sF.mem ob = some O3 ∧
      sF.mem kb = some K1 ∧
      (∀ x, x ≠ ob → x ≠ kb → sF.mem x = s.mem x) := by
  dsimp only
  let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a)
  let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b)
  let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 c)
  let K1 := splice K ko (encodeLE 4 (emitKN k))
  let s1 : State := { s with locals := s.locals.upd 5 (.int IntTy.u32 k) }
  let s2 : State := { s1 with locals := s1.locals.upd 6 (.int IntTy.u32 3) }
  let s3 : State := { s2 with locals := s2.locals.upd 7 (.int IntTy.u32 (emitI k)) }
  let s4 : State := { s3 with locals := s3.locals.upd 8 (.ptr ob (oo + emitI k * 4)) }
  let s5 : State := { s4 with mem := s.mem.upd ob O1 }
  let s6 : State := { s5 with locals := s5.locals.upd 9 (.int IntTy.u32 1) }
  let s7 : State := { s6 with locals := s6.locals.upd 10 (.int IntTy.u32 (emitI1 k)) }
  let s8 : State := { s7 with locals := s7.locals.upd 11 (.ptr ob (oo + emitI1 k * 4)) }
  let s9 : State := { s8 with mem := s5.mem.upd ob O2 }
  let s10 : State := { s9 with locals := s9.locals.upd 12 (.int IntTy.u32 2) }
  let s11 : State := { s10 with locals := s10.locals.upd 13 (.int IntTy.u32 (emitI2 k)) }
  let s12 : State := { s11 with locals := s11.locals.upd 14 (.ptr ob (oo + emitI2 k * 4)) }
  let s13 : State := { s12 with mem := s9.mem.upd ob O3 }
  let s14 : State := { s13 with locals := s13.locals.upd 15 (.int IntTy.u32 1) }
  let s15 : State := { s14 with locals := s14.locals.upd 16 (.int IntTy.u32 (emitKN k)) }
  let s16 : State := { s15 with mem := s13.mem.upd kb K1 }
  have hO1len : O1.length = O.length := by
    dsimp [O1]
    rw [splice_length O (oo + emitI k * 4) (encodeLE 4 a) (by simpa using hb0)]
  have hO2len : O2.length = O.length := by
    dsimp [O2]
    rw [splice_length O1 (oo + emitI1 k * 4) (encodeLE 4 b)
      (by rw [hO1len]; simpa using hb1)]
    exact hO1len
  have hO1 : s5.mem ob = some O1 := by simp [s5, s4, s3, s2, s1, O1, Mem.upd]
  have hO2 : s9.mem ob = some O2 := by simp [s9, s8, s7, s6, s5, O2, Mem.upd]
  have hO3 : s13.mem ob = some O3 := by
    simp [s13, s12, s11, s10, s9, O3, Mem.upd]
  have hK16 : s16.mem kb = some K1 := by
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, K1,
      Mem.upd]
  have hro1 : s1.ro = false := by simp [s1, hro]
  have hro5 : s5.ro = false := by simp [s5, s4, s3, s2, s1, hro]
  have hro9 : s9.ro = false := by
    simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
  have hro13 : s13.ro = false := by
    simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
  have hld : StepCall prog s (.load 5 (.int IntTy.u32) 1) .normal s1 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr kb ko) (v := .int IntTy.u32 k)
    · exact h1
    · exact hload
  have hc6 : StepCall prog s1 (.const 6 (.int IntTy.u32 3)) .normal s2 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog s2 (.bin 7 .mul (some IntTy.u32) 5 6) .normal s3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (emitI k))
    · simp [s2, s1, Locals.upd]
    · simp [s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, emitI]
  have hidx0 : StepCall prog s3 (.index 8 0 7 4) .normal s4 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr ob oo) (t := IntTy.u32) (n := emitI k)
      (p' := .ptr ob (oo + emitI k * 4))
    · simp [s3, s2, s1, Locals.upd, h0]
    · simp [s3, s2, s1, Locals.upd]
    · simp [s3, s2, s1, Memory.ptrAddN, hO, hb0]
      omega
  have hst0 : StepCall prog s4 (.store (.int IntTy.u32) 8 2) .normal s5 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr ob (oo + emitI k * 4)) (v := .int IntTy.u32 a)
      (m' := s.mem.upd ob O1)
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [s4, s3, s2, s1, Locals.upd, h2]
    · simp [s4, s3, s2, s1, hro]
    · simpa [s4, s3, s2, s1, O1] using
        store_u32 s.mem ob (oo + emitI k * 4) a O hO hb0
  have hc9 : StepCall prog s5 (.const 9 (.int IntTy.u32 1)) .normal s6 :=
    StepCall.lift StepF.const
  have hadd1 : StepCall prog s6 (.bin 10 .add (some IntTy.u32) 7 9) .normal s7 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (emitI k)) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (emitI1 k))
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, emitI1]
  have hidx1 : StepCall prog s7 (.index 11 0 10 4) .normal s8 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr ob oo) (t := IntTy.u32) (n := emitI1 k)
      (p' := .ptr ob (oo + emitI1 k * 4))
    · simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0]
    · simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s7, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hO1, hO1len, hb1]
      omega
  have hst1 : StepCall prog s8 (.store (.int IntTy.u32) 11 3) .normal s9 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr ob (oo + emitI1 k * 4)) (v := .int IntTy.u32 b)
      (m' := s5.mem.upd ob O2)
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h3]
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, hro]
    · simpa [s8, s7, s6, s5, s4, s3, s2, s1, O2] using
        store_u32 s5.mem ob (oo + emitI1 k * 4) b O1 hO1
          (by rw [hO1len]; exact hb1)
  have hc12 : StepCall prog s9 (.const 12 (.int IntTy.u32 2)) .normal s10 :=
    StepCall.lift StepF.const
  have hadd2 : StepCall prog s10 (.bin 13 .add (some IntTy.u32) 7 12) .normal s11 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (emitI k)) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (emitI2 k))
    · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, emitI2]
  have hidx2 : StepCall prog s11 (.index 14 0 13 4) .normal s12 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr ob oo) (t := IntTy.u32) (n := emitI2 k)
      (p' := .ptr ob (oo + emitI2 k * 4))
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hO2, hO2len, hb2]
      omega
  have hst2 : StepCall prog s12 (.store (.int IntTy.u32) 14 4) .normal s13 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr ob (oo + emitI2 k * 4)) (v := .int IntTy.u32 c)
      (m' := s9.mem.upd ob O3)
    · simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h4]
    · simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
    · simpa [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, O3] using
        store_u32 s9.mem ob (oo + emitI2 k * 4) c O2 hO2
          (by rw [hO2len]; exact hb2)
  have hc15 : StepCall prog s13 (.const 15 (.int IntTy.u32 1)) .normal s14 :=
    StepCall.lift StepF.const
  have haddk : StepCall prog s14 (.bin 16 .add (some IntTy.u32) 5 15) .normal s15 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (emitKN k))
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, emitKN]
  have hstk : StepCall prog s15 (.store (.int IntTy.u32) 1 16) .normal s16 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr kb ko) (v := .int IntTy.u32 (emitKN k))
      (m' := s13.mem.upd kb K1)
    · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h1]
    · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
    · have hK13 : s13.mem kb = some K := by
        simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Mem.upd, hne, Ne.symm hne, hK]
      simpa [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, K1] using
        store_u32 s13.mem kb ko (emitKN k) K hK13 hbk
  have hret : StepCall prog s16 (.ret none) (.ret none) s16 :=
    StepCall.lift StepF.retNone
  have hrun : RunsCall prog s emitB (.ret none) s16 := by
    unfold emitB
    exact RunsCall.step hld (RunsCall.step hc6 (RunsCall.step hmul
      (RunsCall.step hidx0 (RunsCall.step hst0 (RunsCall.step hc9
      (RunsCall.step hadd1 (RunsCall.step hidx1 (RunsCall.step hst1
      (RunsCall.step hc12 (RunsCall.step hadd2 (RunsCall.step hidx2
      (RunsCall.step hst2 (RunsCall.step hc15 (RunsCall.step haddk
      (RunsCall.step hstk (RunsCall.stop hret (by simp)))))))))))))))))
  refine ⟨s16, BlockRunsCall.ret ?_, ?_, ?_, ?_⟩
  · simpa [emitB_eq] using hrun
  · simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      O3, O2, O1, Mem.upd, hne]
  · simpa [K1] using hK16
  · intro x hx1 hx2
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      Mem.upd, hx1, hx2]

end Obj.C0
