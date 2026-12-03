import Obj.C0.Scratch

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Raw FlatC refinement of `tobj_tess_work_bind`

The generated body first calls `tobj_tess_scratch_size` and returns `0` when
the caller's scratch buffer is too small.  On success it casts the vertex
count, binds `p2d`, `nxt`, `prv`, and `reflex` at 16-byte-aligned offsets, and
returns `1`.
-/
namespace Obj.C0

open Obj.C0.Gen

def wbSn (n : Nat) : Nat := IntTy.wrap IntTy.u64 (n : Int)
def wbMul2 (n : Nat) : Nat := IntTy.wrap IntTy.u64 ((wbSn n : Int) * 2)
def wbMul16 (n : Nat) : Nat := IntTy.wrap IntTy.u64 ((wbMul2 n : Int) * 8)
def wbB0 (n : Nat) : Nat := IntTy.wrap IntTy.u64 ((wbSn n : Int) * 4)
def wbA (n : Nat) : Nat := alignM (wbMul16 n) 16
def wbB (n : Nat) : Nat := alignM (wbB0 n) 16
def wbC (n : Nat) : Nat := wbB n
def wbO1 (n : Nat) : Nat := IntTy.wrap IntTy.u64 ((0 : Int) + (wbA n : Int))
def wbO2 (n : Nat) : Nat := IntTy.wrap IntTy.u64 ((wbO1 n : Int) + (wbB n : Int))
def wbO3 (n : Nat) : Nat := IntTy.wrap IntTy.u64 ((wbO2 n : Int) + (wbC n : Int))

def wbPtrBytes (b o : Nat) : Block := encodeLE 8 (1 + b * 4294967296 + o)

def wbS1 (W : Block) (wb wo sb so : Nat) : Block :=
  splice W wo (wbPtrBytes sb so)
def wbS2 (S1 : Block) (wb wo sb so n : Nat) : Block :=
  splice S1 (wo + 8) (wbPtrBytes sb (so + wbO1 n))
def wbS3 (S2 : Block) (wb wo sb so n : Nat) : Block :=
  splice S2 (wo + 16) (wbPtrBytes sb (so + wbO2 n))
def wbS4 (S3 : Block) (wb wo sb so n : Nat) : Block :=
  splice S3 (wo + 24) (wbPtrBytes sb (so + wbO3 n))

theorem wbPtrBytes_length (b o : Nat) : (wbPtrBytes b o).length = 8 := by
  simp [wbPtrBytes]

theorem store_ptr_general (m : Mem) (b o b' o' : Nat) (R : Block)
    (hr : m b = some R) (h : o + 8 ≤ R.length) :
    Memory.store m .ptr (.ptr b o) (.ptr b' o') =
      .ok (m.upd b (splice R o (wbPtrBytes b' o'))) := by
  simp [Memory.store, writeBytes_eq, wbPtrBytes, hr, h]

theorem ptrAddN_eq (m : Mem) (b o : Nat) (R : Block) (q : Nat)
    (hr : m b = some R) (h : o + q ≤ R.length) :
    Memory.ptrAddN m (.ptr b o) q = .ok (.ptr b (o + q)) := by
  simp [Memory.ptrAddN, hr, h]

theorem length_upd_splice (m : Mem) (b o : Nat) (R S : Block) (bs : Block)
    (c : Nat) (hr : m b = some R) (h : o + bs.length ≤ R.length)
    (hc : m c = some S) :
    ∃ S', (m.upd b (splice R o bs)) c = some S' ∧ S'.length = S.length := by
  by_cases hbc : c = b
  · subst c
    have hRS : R = S := by
      rw [hr] at hc
      exact Option.some.inj hc
    subst S
    refine ⟨splice R o bs, by simp [Mem.upd], ?_⟩
    rw [splice_length R o bs h]
  · refine ⟨S, by simp [Mem.upd, hbc, hc], rfl⟩


def workBindB2 : List Instr :=
  [.cast 7 IntTy.u64 3,
   .const 8 (.int IntTy.u64 0),
   .field 9 0 0,
   .index 10 1 8 1,
   .store (.ptr) 9 10,
   .const 11 (.int IntTy.u64 2),
   .const 12 (.int IntTy.u64 8),
   .bin 13 .mul (some IntTy.u64) 7 11,
   .bin 14 .mul (some IntTy.u64) 13 12,
   .const 15 (.int IntTy.u64 16),
   .call (some 16) 4 #[14, 15],
   .bin 17 .add (some IntTy.u64) 8 16,
   .field 18 0 8,
   .index 19 1 17 1,
   .store (.ptr) 18 19,
   .const 20 (.int IntTy.u64 4),
   .bin 21 .mul (some IntTy.u64) 7 20,
   .const 22 (.int IntTy.u64 16),
   .call (some 23) 4 #[21, 22],
   .bin 24 .add (some IntTy.u64) 17 23,
   .field 25 0 16,
   .index 26 1 24 1,
   .store (.ptr) 25 26,
   .const 27 (.int IntTy.u64 16),
   .call (some 28) 4 #[21, 27],
   .bin 29 .add (some IntTy.u64) 24 28,
   .field 30 0 24,
   .index 31 1 29 1,
   .store (.ptr) 30 31,
   .const 32 (.int IntTy.i32 1),
   .ret (some 32)]

theorem workBindB2_eq : tobj_tess_work_bind.block 2 = workBindB2 := rfl

private theorem work_bind_success
    (s : State) (wb wo sb so n : Nat) (W S : Block)
    (h0 : s.locals 0 = some (.ptr wb wo))
    (h1 : s.locals 1 = some (.ptr sb so))
    (h3 : s.locals 3 = some (.int IntTy.u32 n))
    (hw : s.mem wb = some W) (hlenw : wo + 32 ≤ W.length)
    (hs : s.mem sb = some S)
    (hb0 : so ≤ S.length)
    (hb1 : so + wbO1 n ≤ S.length)
    (hb2 : so + wbO2 n ≤ S.length)
    (hb3 : so + wbO3 n ≤ S.length)
    (hro : s.ro = false) :
    let S1 := wbS1 W wb wo sb so
    let S2 := wbS2 S1 wb wo sb so n
    let S3 := wbS3 S2 wb wo sb so n
    let S4 := wbS4 S3 wb wo sb so n
    ∃ sF, BlockRunsCall prog s tobj_tess_work_bind 2
      (.ret (some (.int IntTy.i32 1))) sF ∧
      sF.mem wb = some S4 ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  dsimp only
  let S1 := wbS1 W wb wo sb so
  let S2 := wbS2 S1 wb wo sb so n
  let S3 := wbS3 S2 wb wo sb so n
  let S4 := wbS4 S3 wb wo sb so n
  let s1 : State := { s with locals := s.locals.upd 7 (.int IntTy.u64 (wbSn n)) }
  let s2 : State := { s1 with locals := s1.locals.upd 8 (.int IntTy.u64 0) }
  let s3 : State := { s2 with locals := s2.locals.upd 9 (.ptr wb wo) }
  let s4 : State := { s3 with locals := s3.locals.upd 10 (.ptr sb so) }
  let s5 : State := { s4 with mem := s.mem.upd wb S1 }
  let s6 : State := { s5 with locals := s5.locals.upd 11 (.int IntTy.u64 2) }
  let s7 : State := { s6 with locals := s6.locals.upd 12 (.int IntTy.u64 8) }
  let s8 : State := { s7 with locals := s7.locals.upd 13 (.int IntTy.u64 (wbMul2 n)) }
  let s9 : State := { s8 with locals := s8.locals.upd 14 (.int IntTy.u64 (wbMul16 n)) }
  let s10 : State := { s9 with locals := s9.locals.upd 15 (.int IntTy.u64 16) }
  let s11 : State := { s10 with locals := s10.locals.upd 16 (.int IntTy.u64 (wbA n)) }
  let s12 : State := { s11 with locals := s11.locals.upd 17 (.int IntTy.u64 (wbO1 n)) }
  let s13 : State := { s12 with locals := s12.locals.upd 18 (.ptr wb (wo + 8)) }
  let s14 : State := { s13 with locals := s13.locals.upd 19 (.ptr sb (so + wbO1 n)) }
  let s15 : State := { s14 with mem := s5.mem.upd wb S2 }
  let s16 : State := { s15 with locals := s15.locals.upd 20 (.int IntTy.u64 4) }
  let s17 : State := { s16 with locals := s16.locals.upd 21 (.int IntTy.u64 (wbB0 n)) }
  let s18 : State := { s17 with locals := s17.locals.upd 22 (.int IntTy.u64 16) }
  let s19 : State := { s18 with locals := s18.locals.upd 23 (.int IntTy.u64 (wbB n)) }
  let s20 : State := { s19 with locals := s19.locals.upd 24 (.int IntTy.u64 (wbO2 n)) }
  let s21 : State := { s20 with locals := s20.locals.upd 25 (.ptr wb (wo + 16)) }
  let s22 : State := { s21 with locals := s21.locals.upd 26 (.ptr sb (so + wbO2 n)) }
  let s23 : State := { s22 with mem := s15.mem.upd wb S3 }
  let s24 : State := { s23 with locals := s23.locals.upd 27 (.int IntTy.u64 16) }
  let s25 : State := { s24 with locals := s24.locals.upd 28 (.int IntTy.u64 (wbC n)) }
  let s26 : State := { s25 with locals := s25.locals.upd 29 (.int IntTy.u64 (wbO3 n)) }
  let s27 : State := { s26 with locals := s26.locals.upd 30 (.ptr wb (wo + 24)) }
  let s28 : State := { s27 with locals := s27.locals.upd 31 (.ptr sb (so + wbO3 n)) }
  let s29 : State := { s28 with mem := s23.mem.upd wb S4 }
  let s30 : State := { s29 with locals := s29.locals.upd 32 (.int IntTy.i32 1) }
  have hS1len : S1.length = W.length := by
    dsimp [S1, wbS1]
    rw [splice_length W wo (wbPtrBytes sb so)
      (by rw [wbPtrBytes_length]; omega)]
  have hS2len : S2.length = W.length := by
    dsimp [S2, wbS2]
    rw [splice_length S1 (wo + 8) (wbPtrBytes sb (so + wbO1 n))
      (by rw [hS1len, wbPtrBytes_length]; omega)]
    exact hS1len
  have hS3len : S3.length = W.length := by
    dsimp [S3, wbS3]
    rw [splice_length S2 (wo + 16) (wbPtrBytes sb (so + wbO2 n))
      (by rw [hS2len, wbPtrBytes_length]; omega)]
    exact hS2len
  have hW5 : s5.mem wb = some S1 := by simp [s5, s4, s3, s2, s1, S1, wbS1, Mem.upd]
  have hW15 : s15.mem wb = some S2 := by simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, S2, wbS2, Mem.upd]
  have hW23 : s23.mem wb = some S3 := by
    simp [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9,
      s8, s7, s6, s5, S3, wbS3, Mem.upd]
  have hsb5 : ∃ S', s.mem.upd wb S1 sb = some S' ∧ S'.length = S.length := by
    have := length_upd_splice s.mem wb wo W S (wbPtrBytes sb so) sb
      hw (by rw [wbPtrBytes_length]; omega) hs
    simpa [S1, wbS1] using this
  have hsb15 : ∃ S', (s.mem.upd wb S1).upd wb S2 sb = some S' ∧ S'.length = S.length := by
    obtain ⟨S5, hs5, hlen5⟩ := hsb5
    obtain ⟨S15, hs15, hlen15⟩ :=
      length_upd_splice s5.mem wb (wo + 8) S1 S5 (wbPtrBytes sb (so + wbO1 n)) sb
        hW5 (by rw [hS1len, wbPtrBytes_length]; omega) hs5
    refine ⟨S15, ?_, ?_⟩
    · simpa [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, S2, wbS2] using hs15
    · rw [hlen15, hlen5]
  have hsb23 : ∃ S', ((s.mem.upd wb S1).upd wb S2).upd wb S3 sb = some S' ∧ S'.length = S.length := by
    obtain ⟨S15, hs15, hlen15⟩ := hsb15
    obtain ⟨S23, hs23, hlen23⟩ :=
      length_upd_splice s15.mem wb (wo + 16) S2 S15 (wbPtrBytes sb (so + wbO2 n)) sb
        hW15 (by rw [hS2len, wbPtrBytes_length]; omega) hs15
    refine ⟨S23, ?_, ?_⟩
    · simpa [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9,
        s8, s7, s6, s5, S3, wbS3] using hs23
    · rw [hlen23, hlen15]
  have hro1 : s1.ro = false := by simp [s1, hro]
  have hro5 : s5.ro = false := by simp [s5, s4, s3, s2, s1, hro]
  have hro15 : s15.ro = false := by
    simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
  have hro23 : s23.ro = false := by
    simp [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9,
      s8, s7, s6, s5, s4, s3, s2, s1, hro]
  have h1c : StepCall prog s (.cast 7 IntTy.u64 3) .normal s1 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.u32 n) (v := .int IntTy.u64 (wbSn n))
    · exact h3
    · rfl
  have h2c : StepCall prog s1 (.const 8 (.int IntTy.u64 0)) .normal s2 :=
    StepCall.lift StepF.const
  have h3f : StepCall prog s2 (.field 9 0 0) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb wo)
    · simp [s2, s1, Locals.upd, h0]
    · simp [s2, s1, Memory.ptrAddN, hw, hlenw]
      omega
  have h4i : StepCall prog s3 (.index 10 1 8 1) .normal s4 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr sb so) (t := IntTy.u64) (n := 0) (p' := .ptr sb so)
    · simp [s3, s2, s1, Locals.upd, h1]
    · simp [s3, s2, s1, Locals.upd]
    · simp [s3, s2, s1, Memory.ptrAddN, hs, hb0]
  have h5s : StepCall prog s4 (.store (.ptr) 9 10) .normal s5 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr wb wo) (v := .ptr sb so)
      (m' := s.mem.upd wb S1)
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [s4, s3, s2, s1, hro]
    · simpa [s4, s3, s2, s1, S1, wbS1] using
        store_ptr_general s.mem wb wo sb so W hw (by omega)
  have h6c : StepCall prog s5 (.const 11 (.int IntTy.u64 2)) .normal s6 :=
    StepCall.lift StepF.const
  have h7c : StepCall prog s6 (.const 12 (.int IntTy.u64 8)) .normal s7 :=
    StepCall.lift StepF.const
  have h8b : StepCall prog s7 (.bin 13 .mul (some IntTy.u64) 7 11) .normal s8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 (wbSn n)) (vb := .int IntTy.u64 2)
      (v := .int IntTy.u64 (wbMul2 n))
    · simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, wbMul2]
  have h9b : StepCall prog s8 (.bin 14 .mul (some IntTy.u64) 13 12) .normal s9 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 (wbMul2 n)) (vb := .int IntTy.u64 8)
      (v := .int IntTy.u64 (wbMul16 n))
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, wbMul16]
  have h10c : StepCall prog s9 (.const 15 (.int IntTy.u64 16)) .normal s10 :=
    StepCall.lift StepF.const
  have h11call : StepCall prog s10 (.call (some 16) 4 #[14, 15]) .normal s11 := by
    simpa [s11, wbA] using tobj_tess_align_call_summary s10 16 14 15 (wbMul16 n) 16
      (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      hro5
  have h12b : StepCall prog s11 (.bin 17 .add (some IntTy.u64) 8 16) .normal s12 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 0) (vb := .int IntTy.u64 (wbA n))
      (v := .int IntTy.u64 (wbO1 n))
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, wbO1]
  have h13f : StepCall prog s12 (.field 18 0 8) .normal s13 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 8))
    · simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0]
    · simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hW5, hS1len, hlenw]
      omega
  have h14i : StepCall prog s13 (.index 19 1 17 1) .normal s14 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr sb so) (t := IntTy.u64) (n := wbO1 n)
      (p' := .ptr sb (so + wbO1 n))
    · simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h1]
    · simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · obtain ⟨S', hs', hlen'⟩ := hsb5
      simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hs', hlen', hb1]
  have h15s : StepCall prog s14 (.store (.ptr) 18 19) .normal s15 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr wb (wo + 8)) (v := .ptr sb (so + wbO1 n))
      (m' := s5.mem.upd wb S2)
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
    · have hstore := store_ptr_general s5.mem wb (wo + 8) sb (so + wbO1 n) S1 hW5
        (by rw [hS1len]; omega)
      simpa [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, S2, wbS2] using hstore
  have h16c : StepCall prog s15 (.const 20 (.int IntTy.u64 4)) .normal s16 :=
    StepCall.lift StepF.const
  have h17b : StepCall prog s16 (.bin 21 .mul (some IntTy.u64) 7 20) .normal s17 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 (wbSn n)) (vb := .int IntTy.u64 4)
      (v := .int IntTy.u64 (wbB0 n))
    · simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, wbB0]
  have h18c : StepCall prog s17 (.const 22 (.int IntTy.u64 16)) .normal s18 :=
    StepCall.lift StepF.const
  have h19call : StepCall prog s18 (.call (some 23) 4 #[21, 22]) .normal s19 := by
    simpa [s19, wbB] using tobj_tess_align_call_summary s18 23 21 22 (wbB0 n) 16
      (by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      hro15
  have h20b : StepCall prog s19 (.bin 24 .add (some IntTy.u64) 17 23) .normal s20 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 (wbO1 n)) (vb := .int IntTy.u64 (wbB n))
      (v := .int IntTy.u64 (wbO2 n))
    · simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, wbO2]
  have h21f : StepCall prog s20 (.field 25 0 16) .normal s21 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 16))
    · simp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0]
    · simp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
        s4, s3, s2, s1, Memory.ptrAddN, hW15, hS2len, hlenw]
      omega
  have h22i : StepCall prog s21 (.index 26 1 24 1) .normal s22 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr sb so) (t := IntTy.u64) (n := wbO2 n)
      (p' := .ptr sb (so + wbO2 n))
    · simp [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h1]
    · simp [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · obtain ⟨S', hs', hlen'⟩ := hsb15
      simp [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6,
        s5, s4, s3, s2, s1, Memory.ptrAddN, hs', hlen', hb2]
  have h23s : StepCall prog s22 (.store (.ptr) 25 26) .normal s23 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr wb (wo + 16)) (v := .ptr sb (so + wbO2 n))
      (m' := s15.mem.upd wb S3)
    · simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
    · have hstore := store_ptr_general s15.mem wb (wo + 16) sb (so + wbO2 n) S2 hW15
        (by rw [hS2len]; omega)
      simpa [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7,
        s6, s5, s4, s3, s2, s1, S3, wbS3] using hstore
  have h24c : StepCall prog s23 (.const 27 (.int IntTy.u64 16)) .normal s24 :=
    StepCall.lift StepF.const
  have h25call : StepCall prog s24 (.call (some 28) 4 #[21, 27]) .normal s25 := by
    simpa [s25, wbC, wbB] using tobj_tess_align_call_summary s24 28 21 27 (wbB0 n) 16
      (by simp [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      (by simp [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd])
      hro23
  have h26b : StepCall prog s25 (.bin 29 .add (some IntTy.u64) 24 28) .normal s26 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u64 (wbO2 n)) (vb := .int IntTy.u64 (wbC n))
      (v := .int IntTy.u64 (wbO3 n))
    · simp [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus, wbO3]
  have h27f : StepCall prog s26 (.field 30 0 24) .normal s27 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 24))
    · simp [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0]
    · simp [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12,
        s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hW23, hS3len, hlenw]
      omega
  have h28i : StepCall prog s27 (.index 31 1 29 1) .normal s28 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr sb so) (t := IntTy.u64) (n := wbO3 n)
      (p' := .ptr sb (so + wbO3 n))
    · simp [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h1]
    · simp [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · obtain ⟨S', hs', hlen'⟩ := hsb23
      simp [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13,
        s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        Memory.ptrAddN, hs', hlen', hb3]
  have h29s : StepCall prog s28 (.store (.ptr) 30 31) .normal s29 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr wb (wo + 24)) (v := .ptr sb (so + wbO3 n))
      (m' := s23.mem.upd wb S4)
    · simp [s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]
    · have hstore := store_ptr_general s23.mem wb (wo + 24) sb (so + wbO3 n) S3 hW23
        (by rw [hS3len]; omega)
      simpa [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14,
        s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, S4, wbS4] using hstore
  have h30c : StepCall prog s29 (.const 32 (.int IntTy.i32 1)) .normal s30 :=
    StepCall.lift StepF.const
  have h31r : StepCall prog s30 (.ret (some 32)) (.ret (some (.int IntTy.i32 1))) s30 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16,
      s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  have hrun : RunsCall prog s workBindB2 (.ret (some (.int IntTy.i32 1))) s30 := by
    unfold workBindB2
    exact RunsCall.step h1c (RunsCall.step h2c (RunsCall.step h3f
      (RunsCall.step h4i (RunsCall.step h5s (RunsCall.step h6c
      (RunsCall.step h7c (RunsCall.step h8b (RunsCall.step h9b
      (RunsCall.step h10c (RunsCall.step h11call (RunsCall.step h12b
      (RunsCall.step h13f (RunsCall.step h14i (RunsCall.step h15s
      (RunsCall.step h16c (RunsCall.step h17b (RunsCall.step h18c
      (RunsCall.step h19call (RunsCall.step h20b (RunsCall.step h21f
      (RunsCall.step h22i (RunsCall.step h23s (RunsCall.step h24c
      (RunsCall.step h25call (RunsCall.step h26b (RunsCall.step h27f
      (RunsCall.step h28i (RunsCall.step h29s (RunsCall.step h30c
      (RunsCall.stop h31r (by simp)))))))))))))))))))))))))))))))
  refine ⟨s30, BlockRunsCall.ret ?_, ?_, ?_⟩
  · simpa [workBindB2_eq] using hrun
  · simp [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16,
      s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, S4, S3, S2, S1, wbS1, wbS2, wbS3, wbS4, Mem.upd]
  · intro b hb
    simp [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16,
      s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, S4, Mem.upd, hb]


def workBindB0 : List Instr :=
  [.call (some 4) 5 #[3],
   .bin 5 .lt (some IntTy.u64) 2 4,
   .branch 5 1 2]

def workBindB1 : List Instr :=
  [.const 6 (.int IntTy.i32 0),
   .ret (some 6)]

theorem workBindB0_eq : tobj_tess_work_bind.block 0 = workBindB0 := rfl
theorem workBindB1_eq : tobj_tess_work_bind.block 1 = workBindB1 := rfl

theorem tobj_tess_work_bind_refines
    (s : State) (wb wo sb so size n : Nat) (W S : Block)
    (h0 : s.locals 0 = some (.ptr wb wo))
    (h1 : s.locals 1 = some (.ptr sb so))
    (h2 : s.locals 2 = some (.int IntTy.u64 size))
    (h3 : s.locals 3 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hw : s.mem wb = some W) (hlenw : wo + 32 ≤ W.length)
    (hs : s.mem sb = some S)
    (hb1 : so + wbO1 n ≤ S.length)
    (hb2 : so + wbO2 n ≤ S.length)
    (hb3 : so + wbO3 n ≤ S.length)
    (hro : s.ro = false) :
    if size < scratchM n then
      ∃ sF, BlockRunsCall prog s tobj_tess_work_bind 0
        (.ret (some (.int IntTy.i32 0))) sF
    else
      ∃ sF, BlockRunsCall prog s tobj_tess_work_bind 0
        (.ret (some (.int IntTy.i32 1))) sF ∧
        sF.mem wb = some
          (wbS4 (wbS3 (wbS2 (wbS1 W wb wo sb so) wb wo sb so n) wb wo sb so n)
            wb wo sb so n) ∧
        (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  by_cases hlt : size < scratchM n
  · rw [if_pos hlt]
    let u1 : State := { s with locals := s.locals.upd 4 (.int IntTy.u64 (scratchM n)) }
    let u2 : State := { u1 with locals := u1.locals.upd 5 (.int IntTy.i32 1) }
    let v1 : State := { u2 with locals := u2.locals.upd 6 (.int IntTy.i32 0) }
    have hcall : StepCall prog s (.call (some 4) 5 #[3]) .normal u1 := by
      simpa [u1] using tobj_tess_scratch_size_call_summary s 4 3 n h3 hn32 hro
    have hltstep : StepCall prog u1 (.bin 5 .lt (some IntTy.u64) 2 4) .normal u2 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u64 size) (vb := .int IntTy.u64 (scratchM n))
        (v := .int IntTy.i32 1)
      · simp [u1, Locals.upd, h2]
      · simp [u1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u64, IntTy.i32, hlt]
    have hbr : StepCall prog u2 (.branch 5 1 2) (.jump 1) u2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [u2, u1, Locals.upd]
      · simp [Memory.truthy]
    have hrun0 : RunsCall prog s workBindB0 (.jump 1) u2 := by
      unfold workBindB0
      exact RunsCall.step hcall (RunsCall.step hltstep
        (RunsCall.stop hbr (by simp)))
    have hc6 : StepCall prog u2 (.const 6 (.int IntTy.i32 0)) .normal v1 :=
      StepCall.lift StepF.const
    have hr6 : StepCall prog v1 (.ret (some 6)) (.ret (some (.int IntTy.i32 0))) v1 := by
      apply StepCall.lift
      apply StepF.retSome
      simp [v1, u2, u1, Locals.upd]
    have hrun1 : RunsCall prog u2 workBindB1 (.ret (some (.int IntTy.i32 0))) v1 := by
      unfold workBindB1
      exact RunsCall.step hc6 (RunsCall.stop hr6 (by simp))
    refine ⟨v1, ?_⟩
    simpa [workBindB0_eq, workBindB1_eq] using
      BlockRunsCall.jump hrun0 (BlockRunsCall.ret hrun1)
  · rw [if_neg hlt]
    let u1 : State := { s with locals := s.locals.upd 4 (.int IntTy.u64 (scratchM n)) }
    let u2 : State := { u1 with locals := u1.locals.upd 5 (.int IntTy.i32 0) }
    have hcall : StepCall prog s (.call (some 4) 5 #[3]) .normal u1 := by
      simpa [u1] using tobj_tess_scratch_size_call_summary s 4 3 n h3 hn32 hro
    have hltstep : StepCall prog u1 (.bin 5 .lt (some IntTy.u64) 2 4) .normal u2 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u64 size) (vb := .int IntTy.u64 (scratchM n))
        (v := .int IntTy.i32 0)
      · simp [u1, Locals.upd, h2]
      · simp [u1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u64, IntTy.i32, hlt]
    have hbr : StepCall prog u2 (.branch 5 1 2) (.jump 2) u2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [u2, u1, Locals.upd]
      · simp [Memory.truthy]
    have hrun0 : RunsCall prog s workBindB0 (.jump 2) u2 := by
      unfold workBindB0
      exact RunsCall.step hcall (RunsCall.step hltstep
        (RunsCall.stop hbr (by simp)))
    have h0u : u2.locals 0 = some (.ptr wb wo) := by
      simp [u2, u1, Locals.upd, h0]
    have h1u : u2.locals 1 = some (.ptr sb so) := by
      simp [u2, u1, Locals.upd, h1]
    have h3u : u2.locals 3 = some (.int IntTy.u32 n) := by
      simp [u2, u1, Locals.upd, h3]
    have hwU : u2.mem wb = some W := by simp [u2, u1, hw]
    have hsU : u2.mem sb = some S := by simp [u2, u1, hs]
    have hroU : u2.ro = false := by simp [u2, u1, hro]
    obtain ⟨sF, hF, hmem, hother⟩ := work_bind_success u2 wb wo sb so n W S
      h0u h1u h3u hwU hlenw hsU (by omega) hb1 hb2 hb3 hroU
    refine ⟨sF, ?_, ?_, ?_⟩
    · simpa [workBindB0_eq] using BlockRunsCall.jump hrun0 hF
    · simpa using hmem
    · simpa using hother


theorem tobj_tess_work_bind_call_summary
    (s : State) (wreg sreg szreg nreg : Reg)
    (wb wo sb so n : Nat) (W S : Block)
    (hargs : readArgs s.locals #[wreg, sreg, szreg, nreg] =
      some #[.ptr wb wo, .ptr sb so, .int IntTy.u64 (scratchM n), .int IntTy.u32 n])
    (hn32 : n < 2 ^ 32)
    (hw : s.mem wb = some W) (hlenw : wo + 32 ≤ W.length)
    (hs : s.mem sb = some S)
    (hb1 : so + wbO1 n ≤ S.length)
    (hb2 : so + wbO2 n ≤ S.length)
    (hb3 : so + wbO3 n ≤ S.length)
    (hro : s.ro = false) :
    ∃ sC : State, StepCall prog s (.call none 7 #[wreg, sreg, szreg, nreg]) .normal
      { s with mem := sC.mem } ∧
      sC.mem wb = some
        (wbS4 (wbS3 (wbS2 (wbS1 W wb wo sb so) wb wo sb so n) wb wo sb so n)
          wb wo sb so n) ∧
      (∀ b, b ≠ wb → sC.mem b = s.mem b) := by
  let vs : Array Val :=
    #[.ptr wb wo, .ptr sb so, .int IntTy.u64 (scratchM n), .int IntTy.u32 n]
  let frame : State := ⟨frameLocals tobj_tess_work_bind.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.ptr wb wo) := by
    simp [frame, vs, frameLocals, tobj_tess_work_bind, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have h1 : frame.locals 1 = some (.ptr sb so) := by
    simp [frame, vs, frameLocals, tobj_tess_work_bind, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have h2 : frame.locals 2 = some (.int IntTy.u64 (scratchM n)) := by
    simp [frame, vs, frameLocals, tobj_tess_work_bind, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have h3 : frame.locals 3 = some (.int IntTy.u32 n) := by
    simp [frame, vs, frameLocals, tobj_tess_work_bind, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have h := tobj_tess_work_bind_refines frame wb wo sb so (scratchM n) n W S
    h0 h1 h2 h3 hn32 hw hlenw hs hb1 hb2 hb3 (by simp [frame, hro])
  rw [if_neg (by omega)] at h
  rcases h with ⟨sF, hF, hmem, hother⟩
  refine ⟨sF, StepCall.callNone (f := 7) (args := #[wreg, sreg, szreg, nreg])
    (vs := vs) (fn := tobj_tess_work_bind) (s' := sF) hargs rfl rfl
    hF, ?_, ?_⟩
  · simpa [frame] using hmem
  · simpa [frame] using hother

end Obj.C0
