import Obj.C0.Generated
import Obj.CMem

/-!
# Raw FlatC refinement of `tobj_tess_result_init_f`

The generated body is four typed stores into the caller's result block. The
proof is decomposed into two reusable three-instruction sequences.
-/
namespace Obj.C0

open Obj.C0.Gen

def initBody : List Instr :=
  [ .field 1 0 0, .const 2 .null, .store .ptr 1 2,
    .field 3 0 8, .const 4 (.int IntTy.u32 0), .store (.int IntTy.u32) 3 4,
    .field 5 0 12, .const 6 (.int IntTy.i32 0), .store (.int IntTy.i32) 5 6,
    .field 7 0 16, .const 8 (.int IntTy.i32 2), .store (.int IntTy.i32) 7 8 ]

theorem initBody_eq : tobj_tess_result_init_f.block 0 = initBody := rfl

theorem store_ptr_null (m : Mem) (b o : Nat) (R : Block) (hr : m b = some R)
    (h : o + 8 ≤ R.length) :
    Memory.store m .ptr (.ptr b o) .null =
      .ok (m.upd b (splice R o (encodeLE 8 0))) := by
  simp [Memory.store, writeBytes_eq, hr, h]

theorem mem_store_int (m : Mem) (b o : Nat) (R : Block) (t : IntTy) (v : Nat)
    (hr : m b = some R) (h : o + t.bytes ≤ R.length) :
    Memory.store m (.int t) (.ptr b o) (.int t v) =
      .ok (m.upd b (splice R o (encodeLE t.bytes v))) := by
  simp [Memory.store, writeBytes_eq, hr, h]

theorem ptrAddN_eq (m : Mem) (b o : Nat) (R : Block) (q : Nat)
    (hr : m b = some R) (h : o + q ≤ R.length) :
    Memory.ptrAddN m (.ptr b o) q = .ok (.ptr b (o + q)) := by
  simp [Memory.ptrAddN, hr, h]

theorem runs3_ptr (p : Prog) (s : State) (base addr val : Reg) (off b : Nat)
    (R : Block) (hbase : s.locals base = some (.ptr b 0))
    (hr : s.mem b = some R) (hlen : off + 8 ≤ R.length) (hro : s.ro = false)
    (hne : addr ≠ val) :
    let s1 := { s with locals := s.locals.upd addr (.ptr b off) }
    let s2 := { s1 with locals := s1.locals.upd val .null }
    let s3 := { s2 with mem := s.mem.upd b (splice R off (encodeLE 8 0)) }
    RunsF p s [.field addr base off, .const val .null, .store .ptr addr val] .normal s3 := by
  dsimp only
  let s1 := { s with locals := s.locals.upd addr (.ptr b off) }
  let s2 := { s1 with locals := s1.locals.upd val .null }
  let s3 := { s2 with mem := s.mem.upd b (splice R off (encodeLE 8 0)) }
  refine RunsF.step (s' := s1) (StepF.field hbase ?_)
    (RunsF.step (s' := s2) StepF.const ?_)
  · simpa using ptrAddN_eq s.mem b 0 R off hr (by omega)
  · refine RunsF.step (s' := s3) ?_ RunsF.nil
    apply StepF.store (pv := .ptr b off) (v := .null)
    · simp [s2, s1, Locals.upd, hne]
    · simp [s2, s1, Locals.upd]
    · simp [s2, s1, hro]
    · simpa [s2, s1, s3] using store_ptr_null s.mem b off R hr (by omega)

theorem runs3_int (p : Prog) (s : State) (base addr val : Reg) (off b : Nat)
    (R : Block) (t : IntTy) (v : Nat) (hbase : s.locals base = some (.ptr b 0))
    (hr : s.mem b = some R) (hlen : off + t.bytes ≤ R.length) (hro : s.ro = false)
    (hne : addr ≠ val) :
    let s1 := { s with locals := s.locals.upd addr (.ptr b off) }
    let s2 := { s1 with locals := s1.locals.upd val (.int t v) }
    let s3 := { s2 with mem := s.mem.upd b (splice R off (encodeLE t.bytes v)) }
    RunsF p s [.field addr base off, .const val (.int t v), .store (.int t) addr val] .normal s3 := by
  dsimp only
  let s1 := { s with locals := s.locals.upd addr (.ptr b off) }
  let s2 := { s1 with locals := s1.locals.upd val (.int t v) }
  let s3 := { s2 with mem := s.mem.upd b (splice R off (encodeLE t.bytes v)) }
  refine RunsF.step (s' := s1) (StepF.field hbase ?_)
    (RunsF.step (s' := s2) StepF.const ?_)
  · simpa using ptrAddN_eq s.mem b 0 R off hr (by omega)
  · refine RunsF.step (s' := s3) ?_ RunsF.nil
    apply StepF.store (pv := .ptr b off) (v := .int t v)
    · simp [s2, s1, Locals.upd, hne]
    · simp [s2, s1, Locals.upd]
    · simp [s2, s1, hro]
    · simpa [s2, s1, s3] using mem_store_int s.mem b off R t v hr (by omega)

theorem tobj_tess_result_init_f_refines
    (s : State) (r : Nat) (R : Block)
    (h0 : s.locals 0 = some (.ptr r 0))
    (hr : s.mem r = some R) (hlen : 24 ≤ R.length) (hro : s.ro = false) :
    let S1 := splice R 0 (encodeLE 8 0)
    let S2 := splice S1 8 (encodeLE 4 0)
    let S3 := splice S2 12 (encodeLE 4 0)
    let S4 := splice S3 16 (encodeLE 4 2)
    ∃ sF, RunsF prog s initBody .normal sF ∧
      sF.mem r = some S4 ∧
      (∀ b, b ≠ r → sF.mem b = s.mem b) ∧
      sF.locals 0 = s.locals 0 := by
  dsimp only
  let S1 := splice R 0 (encodeLE 8 0)
  let S2 := splice S1 8 (encodeLE 4 0)
  let S3 := splice S2 12 (encodeLE 4 0)
  let S4 := splice S3 16 (encodeLE 4 2)
  let s1 := { s with locals := s.locals.upd 1 (.ptr r 0) }
  let s2 := { s1 with locals := s1.locals.upd 2 .null }
  let s3 := { s2 with mem := s.mem.upd r S1 }
  let s4 := { s3 with locals := s3.locals.upd 3 (.ptr r 8) }
  let s5 := { s4 with locals := s4.locals.upd 4 (.int IntTy.u32 0) }
  let s6 := { s5 with mem := s3.mem.upd r S2 }
  let s7 := { s6 with locals := s6.locals.upd 5 (.ptr r 12) }
  let s8 := { s7 with locals := s7.locals.upd 6 (.int IntTy.i32 0) }
  let s9 := { s8 with mem := s6.mem.upd r S3 }
  let s10 := { s9 with locals := s9.locals.upd 7 (.ptr r 16) }
  let s11 := { s10 with locals := s10.locals.upd 8 (.int IntTy.i32 2) }
  let s12 := { s11 with mem := s9.mem.upd r S4 }
  have h8 : (encodeLE 8 0).length = 8 := by simp
  have h4 : (encodeLE 4 0).length = 4 := by simp
  have hS1 : S1.length = R.length := by
    dsimp [S1]
    rw [splice_length R 0 (encodeLE 8 0) (by rw [h8]; omega)]
  have hS2 : S2.length = R.length := by
    dsimp [S2]
    rw [splice_length S1 8 (encodeLE 4 0) (by rw [hS1, h4]; omega)]
    exact hS1
  have hS3 : S3.length = R.length := by
    dsimp [S3]
    rw [splice_length S2 12 (encodeLE 4 0) (by rw [hS2, h4]; omega)]
    exact hS2
  have h1 : RunsF prog s [.field 1 0 0, .const 2 .null, .store .ptr 1 2] .normal s3 := by
    simpa [s1, s2, s3, S1] using runs3_ptr prog s 0 1 2 0 r R h0 hr (by omega) hro (by decide)
  have h2 : RunsF prog s3 [.field 3 0 8, .const 4 (.int IntTy.u32 0), .store (.int IntTy.u32) 3 4] .normal s6 := by
    simpa [s4, s5, s6, S2, IntTy.u32, IntTy.bytes] using
      runs3_int prog s3 0 3 4 8 r S1 IntTy.u32 0 (by simp [s3, s2, s1, Locals.upd, h0])
        (by simp [s3, s2, s1]) (by rw [hS1]; change 8 + 4 ≤ R.length; omega)
        (by simp [s3, s2, s1, hro]) (by decide)
  have h3 : RunsF prog s6 [.field 5 0 12, .const 6 (.int IntTy.i32 0), .store (.int IntTy.i32) 5 6] .normal s9 := by
    simpa [s7, s8, s9, S3, IntTy.i32, IntTy.bytes] using
      runs3_int prog s6 0 5 6 12 r S2 IntTy.i32 0 (by simp [s6, s5, s4, s3, s2, s1, Locals.upd, h0])
        (by simp [s6, s5, s4, s3, s2, s1]) (by rw [hS2]; change 12 + 4 ≤ R.length; omega)
        (by simp [s6, s5, s4, s3, s2, s1, hro]) (by decide)
  have h4 : RunsF prog s9 [.field 7 0 16, .const 8 (.int IntTy.i32 2), .store (.int IntTy.i32) 7 8] .normal s12 := by
    simpa [s10, s11, s12, S4, IntTy.i32, IntTy.bytes] using
      runs3_int prog s9 0 7 8 16 r S3 IntTy.i32 2 (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0])
        (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1]) (by rw [hS3]; change 16 + 4 ≤ R.length; omega)
        (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]) (by decide)
  refine ⟨s12, ?_, ?_, ?_, ?_⟩
  · simpa [initBody] using
      RunsF.append_normal h1 (RunsF.append_normal h2 (RunsF.append_normal h3 h4))
  · simp [s12, s9, s6, s3, S1, S2, S3, S4]
  · intro b hb
    simp [s12, s9, s6, s3, s1, s2, s4, s5, s7, s8, s10, s11, Mem.upd, hb]
  · simp [s12, s9, s6, s3, s1, s2, s4, s5, s7, s8, s10, s11, Locals.upd]

end Obj.C0
