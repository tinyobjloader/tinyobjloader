import Obj.C0.Generated
import Obj.CMem

/-!
# Raw FlatC refinement of `tobj_strlen`

The generated loop reads i8 cells until the first NUL. This file proves the
loop by induction on the distance to the terminator.
-/
namespace Obj.C0

open Obj.C0.Gen

theorem ptrAddN_eq (m : Mem) (b o : Nat) (R : Block) (q : Nat)
    (hr : m b = some R) (h : o + q ≤ R.length) :
    Memory.ptrAddN m (.ptr b o) q = .ok (.ptr b (o + q)) := by
  simp [Memory.ptrAddN, hr, h]

theorem load_i8_cell (m : Mem) (b blk : Nat) (o v : Nat) (R : Block)
    (hm : m blk = some R) (hc : Cell R o 1 v) :
    Memory.load m (.int IntTy.i8) (.ptr blk o) = .ok (.int IntTy.i8 v) := by
  simp [Memory.load, readBytes_cell m blk o 1 v R hm hc,
    decodeLE_encodeLE, IntTy.i8, IntTy.bytes, Nat.mod_eq_of_lt hc.2.2]

def sB0 : List Instr := [.const 1 (.int IntTy.u64 0), .jump 1]
def sB1 : List Instr := [.index 2 0 1 1, .load 3 (.int IntTy.i8) 2, .branch 3 2 3]
def sB2 : List Instr := [.const 4 (.int IntTy.u64 1),
  .bin 1 .add (some IntTy.u64) 1 4, .jump 1]
def sB3 : List Instr := [.ret (some 1)]

theorem sB0_eq : tobj_strlen.block 0 = sB0 := rfl
theorem sB1_eq : tobj_strlen.block 1 = sB1 := rfl
theorem sB2_eq : tobj_strlen.block 2 = sB2 := rfl
theorem sB3_eq : tobj_strlen.block 3 = sB3 := rfl

/-- One non-NUL iteration from the loop header. -/
theorem strlen_step_nonzero
    (s : State) (b n : Nat) (R : Block) (byte : Nat)
    (h0 : s.locals 0 = some (.ptr b 0))
    (h1 : s.locals 1 = some (.int IntTy.u64 n))
    (hm : s.mem b = some R) (hn : n < R.length)
    (hbyte : byte = (R.getD n 0).toNat) (hnz : byte ≠ 0)
    (hnlt : n + 1 < 18446744073709551616) :
    let s1 := { s with locals := s.locals.upd 2 (.ptr b n) }
    let s2 := { s1 with locals := s1.locals.upd 3 (.int IntTy.i8 byte) }
    let s3 := { s2 with locals := s2.locals.upd 4 (.int IntTy.u64 1) }
    let s4 := { s3 with locals := s3.locals.upd 1 (.int IntTy.u64 (n + 1)) }
    RunsF prog s sB1 (.jump 2) s2 ∧ RunsF prog s2 sB2 (.jump 1) s4 := by
  dsimp only
  let s1 := { s with locals := s.locals.upd 2 (.ptr b n) }
  let s2 := { s1 with locals := s1.locals.upd 3 (.int IntTy.i8 byte) }
  let s3 := { s2 with locals := s2.locals.upd 4 (.int IntTy.u64 1) }
  let s4 := { s3 with locals := s3.locals.upd 1 (.int IntTy.u64 (n + 1)) }
  have hidx : StepF prog s (.index 2 0 1 1) .normal s1 := by
    apply StepF.index (pb := .ptr b 0) (t := IntTy.u64) (n := n)
    · exact h0
    · exact h1
    · simpa using ptrAddN_eq s.mem b 0 R n hm (by omega)
  have hload : StepF prog s1 (.load 3 (.int IntTy.i8) 2) .normal s2 := by
    apply StepF.load (pv := .ptr b n) (v := .int IntTy.i8 byte)
    · simp [s1, Locals.upd]
    · simpa [hbyte] using load_i8_cell s.mem b b n byte R hm (by
        have := bAt_cell R n hn
        simpa [hbyte] using this)
  have hbr : StepF prog s2 (.branch 3 2 3) (.jump 2) s2 := by
    apply StepF.branch (v := .int IntTy.i8 byte) (b := true)
    · simp [s2, s1, Locals.upd]
    · simp [Memory.truthy, hnz]
  have hb1 : RunsF prog s sB1 (.jump 2) s2 := by
    unfold sB1
    exact RunsF.step hidx (RunsF.step hload (RunsF.stop hbr (by simp)))
  have hconst : StepF prog s2 (.const 4 (.int IntTy.u64 1)) .normal s3 := StepF.const
  have hadd : StepF prog s3 (.bin 1 .add (some IntTy.u64) 1 4) .normal s4 := by
    apply StepF.bin (va := .int IntTy.u64 n) (vb := .int IntTy.u64 1)
      (v := .int IntTy.u64 (n + 1))
    · simp [s3, s2, s1, Locals.upd, h1]
    · simp [s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u64, IntTy.wrap,
        IntTy.modulus]
      have hmod : ((n : Int) + 1) % 18446744073709551616 = (n : Int) + 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      simp
  have hjump : StepF prog s4 (.jump 1) (.jump 1) s4 := StepF.jump
  refine ⟨hb1, ?_⟩
  unfold sB2
  exact RunsF.step hconst (RunsF.step hadd (RunsF.stop hjump (by simp)))

/-- One NUL-terminating header visit. -/
theorem strlen_step_zero
    (s : State) (b n : Nat) (R : Block) (byte : Nat)
    (h0 : s.locals 0 = some (.ptr b 0))
    (h1 : s.locals 1 = some (.int IntTy.u64 n))
    (hm : s.mem b = some R) (hn : n < R.length)
    (hbyte : byte = (R.getD n 0).toNat) (hz : byte = 0) :
    let s1 := { s with locals := s.locals.upd 2 (.ptr b n) }
    let s2 := { s1 with locals := s1.locals.upd 3 (.int IntTy.i8 byte) }
    RunsF prog s sB1 (.jump 3) s2 := by
  dsimp only
  let s1 := { s with locals := s.locals.upd 2 (.ptr b n) }
  let s2 := { s1 with locals := s1.locals.upd 3 (.int IntTy.i8 byte) }
  have hidx : StepF prog s (.index 2 0 1 1) .normal s1 := by
    apply StepF.index (pb := .ptr b 0) (t := IntTy.u64) (n := n)
    · exact h0
    · exact h1
    · simpa using ptrAddN_eq s.mem b 0 R n hm (by omega)
  have hload : StepF prog s1 (.load 3 (.int IntTy.i8) 2) .normal s2 := by
    apply StepF.load (pv := .ptr b n) (v := .int IntTy.i8 byte)
    · simp [s1, Locals.upd]
    · simpa [hbyte] using load_i8_cell s.mem b b n byte R hm (by
        have := bAt_cell R n hn
        simpa [hbyte] using this)
  have hbr : StepF prog s2 (.branch 3 2 3) (.jump 3) s2 := by
    apply StepF.branch (v := .int IntTy.i8 byte) (b := false)
    · simp [s2, s1, Locals.upd]
    · simp [Memory.truthy, hz]
  unfold sB1
  exact RunsF.step hidx (RunsF.step hload (RunsF.stop hbr (by simp)))



/-- Loop execution from header label 1. -/
theorem strlen_loop
    (s : State) (b n d : Nat) (R : Block)
    (h0 : s.locals 0 = some (.ptr b 0))
    (h1 : s.locals 1 = some (.int IntTy.u64 n))
    (hm : s.mem b = some R) (hlen : n + d < R.length)
    (hbound : n + d < 18446744073709551616)
    (hnz : ∀ i, n ≤ i → i < n + d → (R.getD i 0).toNat ≠ 0)
    (hz : (R.getD (n + d) 0).toNat = 0) :
    ∃ sF, BlockRuns prog s tobj_strlen 1 (.ret (some (.int IntTy.u64 (n + d)))) sF := by
  induction d generalizing n s with
  | zero =>
      have hn : n < R.length := by simpa using hlen
      have hstep := strlen_step_zero s b n R ((R.getD n 0).toNat)
        h0 h1 hm hn rfl (by simpa using hz)
      let s2 : State := { s with locals :=
        ((s.locals.upd 2 (.ptr b n)).upd 3 (.int IntTy.i8 ((R.getD n 0).toNat))) }
      have hb1 : RunsF prog s sB1 (.jump 3) s2 := by
        simpa [s2] using hstep
      have hb3 : RunsF prog s2 sB3 (.ret (some (.int IntTy.u64 n))) s2 := by
        unfold sB3
        apply RunsF.stop
        · apply StepF.retSome
          simp [s2, Locals.upd, h1]
        · simp
      refine ⟨s2, BlockRuns.jump (l' := 3) (s' := s2) (s'' := s2)
        (o := .ret (some (.int IntTy.u64 n))) hb1 (BlockRuns.ret hb3)⟩
  | succ d ih =>
      have hnlt : n + 1 < 18446744073709551616 := by omega
      have hn : n < R.length := by omega
      have hnz' : (R.getD n 0).toNat ≠ 0 := hnz n (by omega) (by omega)
      have hstep := strlen_step_nonzero s b n R ((R.getD n 0).toNat)
        h0 h1 hm hn rfl hnz' hnlt
      let s2 : State := { s with locals :=
        ((s.locals.upd 2 (.ptr b n)).upd 3 (.int IntTy.i8 ((R.getD n 0).toNat))) }
      let s4 : State := { s2 with locals :=
        ((s2.locals.upd 4 (.int IntTy.u64 1)).upd 1 (.int IntTy.u64 (n + 1))) }
      have hb1 : RunsF prog s sB1 (.jump 2) s2 := by simpa [s2] using hstep.1
      have hb2 : RunsF prog s2 sB2 (.jump 1) s4 := by simpa [s2, s4] using hstep.2
      have h4_0 : s4.locals 0 = some (.ptr b 0) := by simp [s4, s2, Locals.upd, h0]
      have h4_1 : s4.locals 1 = some (.int IntTy.u64 (n + 1)) := by simp [s4, s2, Locals.upd]
      have h4m : s4.mem b = some R := by simp [s4, s2, hm]
      have hlen4 : (n + 1) + d < R.length := by omega
      have hbound4 : (n + 1) + d < 18446744073709551616 := by omega
      have hnz4 : ∀ i, n + 1 ≤ i → i < (n + 1) + d → (R.getD i 0).toNat ≠ 0 := by
        intro i hi hik; exact hnz i (by omega) (by omega)
      have hz4 : (R.getD ((n + 1) + d) 0).toNat = 0 := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz
      obtain ⟨sF, hF⟩ := ih s4 (n + 1) h4_0 h4_1 h4m hlen4 hbound4 hnz4 hz4
      refine ⟨sF, BlockRuns.jump (l' := 2) (s' := s2) (s'' := sF)
        (o := .ret (some (.int IntTy.u64 (n + (d + 1)))))
        hb1 (BlockRuns.jump (l' := 1) (s' := s4) (s'' := sF)
          (o := .ret (some (.int IntTy.u64 (n + (d + 1))))) hb2 ?_)⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hF

/-- Full `tobj_strlen` refinement. -/
theorem tobj_strlen_refines
    (s : State) (b k : Nat) (R : Block)
    (h0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some R) (hlen : k < R.length)
    (hbound : k < 18446744073709551616)
    (hnz : ∀ i, i < k → (R.getD i 0).toNat ≠ 0)
    (hz : (R.getD k 0).toNat = 0) :
    ∃ sF, BlockRuns prog s tobj_strlen 0 (.ret (some (.int IntTy.u64 k))) sF := by
  let sA : State := { s with locals := s.locals.upd 1 (.int IntTy.u64 0) }
  have hconst : StepF prog s (.const 1 (.int IntTy.u64 0)) .normal sA := StepF.const
  have hjump : StepF prog sA (.jump 1) (.jump 1) sA := StepF.jump
  have hb0 : RunsF prog s sB0 (.jump 1) sA := by
    unfold sB0
    exact RunsF.step hconst (RunsF.stop hjump (by simp))
  have hA0 : sA.locals 0 = some (.ptr b 0) := by simp [sA, Locals.upd, h0]
  have hA1 : sA.locals 1 = some (.int IntTy.u64 0) := by simp [sA, Locals.upd]
  have hAm : sA.mem b = some R := by simp [sA, hm]
  have hnz0 : ∀ i, 0 ≤ i → i < 0 + k → (R.getD i 0).toNat ≠ 0 := by
    intro i _ hi; exact hnz i (by simpa using hi)
  have hz0 : (R.getD (0 + k) 0).toNat = 0 := by simpa using hz
  obtain ⟨sF, hloop⟩ := strlen_loop sA b 0 k R hA0 hA1 hAm
    (by simpa using hlen) (by simpa using hbound) hnz0 hz0
  refine ⟨sF, BlockRuns.jump (l' := 1) (s' := sA) (s'' := sF)
    (o := .ret (some (.int IntTy.u64 k))) ?_ ?_⟩
  · simpa [sB0_eq] using hb0
  · simpa using hloop

end Obj.C0
