import Obj.C0.EarReflex
import Obj.C0.EarRing

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Executed `tobj_tess_set_reflex`

`tobj_tess_set_reflex(w, i, v)` updates bit `i & 7` of byte `i >>> 3` of the
reflex array: it sets the bit when `v ≠ 0` and clears it otherwise.  This file
gives an executable FlatC function and a step-level refinement, which is the
missing building block for the per-iteration `update_reflex` calls in the ear
loop (GAP 4).

Registers: `0,1 = R` pointer, `2 = i`, `3 = v`; `6 = byte address`,
`7 = old byte (u32)`, `11 = mask`, `12 = new byte`.
-/

def setReflexFunc : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    [.const 4 (.int IntTy.u32 3),
     .bin 5 .shr (some IntTy.u32) 2 4,
     .index 6 0 5 1,
     .load 7 (.int IntTy.u8) 6,
     .const 8 (.int IntTy.u32 7),
     .bin 9 .band (some IntTy.u32) 2 8,
     .const 10 (.int IntTy.u32 1),
     .bin 11 .shl (some IntTy.u32) 10 9,
     .cast 7 IntTy.u32 7,
     .branch 3 1 2].toArray,
    [.bin 12 .bor (some IntTy.u32) 7 11,
     .cast 12 IntTy.u8 12,
     .store (.int IntTy.u8) 6 12,
     .ret none].toArray,
    [.const 13 (.int IntTy.u32 255),
     .bin 12 .bxor (some IntTy.u32) 11 13,
     .bin 12 .band (some IntTy.u32) 7 12,
     .cast 12 IntTy.u8 12,
     .store (.int IntTy.u8) 6 12,
     .ret none].toArray
  ]

def setReflexProg : Prog := #[setReflexFunc]

theorem setReflexFunc_block0 : setReflexFunc.block 0 =
  [Instr.const 4 (Val.int IntTy.u32 3),
   .bin 5 BinOp.shr (some IntTy.u32) 2 4,
   .index 6 0 5 1,
   .load 7 (.int IntTy.u8) 6,
   .const 8 (.int IntTy.u32 7),
   .bin 9 BinOp.band (some IntTy.u32) 2 8,
   .const 10 (.int IntTy.u32 1),
   .bin 11 BinOp.shl (some IntTy.u32) 10 9,
   .cast 7 IntTy.u32 7,
   .branch 3 1 2] := rfl

theorem setReflexFunc_block1 : setReflexFunc.block 1 =
  [Instr.bin 12 BinOp.bor (some IntTy.u32) 7 11,
   .cast 12 IntTy.u8 12,
   .store (.int IntTy.u8) 6 12,
   .ret none] := rfl

theorem setReflexFunc_block2 : setReflexFunc.block 2 =
  [Instr.const 13 (Val.int IntTy.u32 255),
   .bin 12 BinOp.bxor (some IntTy.u32) 11 13,
   .bin 12 BinOp.band (some IntTy.u32) 7 12,
   .cast 12 IntTy.u8 12,
   .store (.int IntTy.u8) 6 12,
   .ret none] := rfl

theorem setReflexFunc_params : setReflexFunc.params.size = 4 := rfl

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

theorem load_u8_cell (m : Mem) (b blk : Nat) (o v : Nat) (R : Block)
    (hm : m blk = some R) (hc : Cell R o 1 v) :
    Memory.load m (.int IntTy.u8) (.ptr blk o) = .ok (.int IntTy.u8 v) := by
  simp [Memory.load, readBytes_cell m blk o 1 v R hm hc,
    decodeLE_encodeLE, IntTy.u8, IntTy.bytes, Nat.mod_eq_of_lt hc.2.2]

/-- One `set_reflex`-style update: load byte, compute mask, branch on `v`. -/
theorem setReflex_block0_run (p : Prog)
    (s : State) (rb ro i v old : Nat) (R : Block)
    (h0 : s.locals 0 = some (.ptr rb ro))
    (h2 : s.locals 2 = some (.int IntTy.u32 i))
    (h3 : s.locals 3 = some (.int IntTy.u32 v))
    (hR : s.mem rb = some R)
    (hcell : Cell R (ro + (i >>> 3)) 1 old)
    (hro : s.ro = false) :
    ∃ s9, RunsCall p s (Func.block setReflexFunc 0)
        (.jump (if v = 0 then 2 else 1)) s9 ∧
      s9.locals 6 = some (.ptr rb (ro + (i >>> 3))) ∧
      s9.locals 7 = some (.int IntTy.u32 old) ∧
      s9.locals 11 = some (.int IntTy.u32 ((1 <<< (i &&& 7)) % 2 ^ 32)) ∧
      s9.mem = s.mem ∧ s9.ro = s.ro := by
  let a1 := { s with locals := s.locals.upd 4 (.int IntTy.u32 3) }
  have hc4 : StepCall p s (.const 4 (.int IntTy.u32 3)) .normal a1 :=
    StepCall.lift StepF.const
  let a2 := { a1 with locals := a1.locals.upd 5 (.int IntTy.u32 (i >>> 3)) }
  have hshr : StepCall p a1 (.bin 5 .shr (some IntTy.u32) 2 4) .normal a2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (i >>> 3))
    · simpa [a1, a2, Locals.upd] using h2
    · simp [a1, a2, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  let a3 := { a2 with locals := a2.locals.upd 6 (.ptr rb (ro + (i >>> 3))) }
  have hidx : StepCall p a2 (.index 6 0 5 1) .normal a3 := by
    apply StepCall.lift
    apply StepF.index (t := IntTy.u32) (n := i >>> 3) (pb := .ptr rb ro)
      (p' := .ptr rb (ro + (i >>> 3)))
    · simpa [a2, a3, a1, Locals.upd] using h0
    · simp [a2, a3, a1, Locals.upd]
    · obtain ⟨hc1, _, _⟩ := hcell
      have hm2 : a2.mem rb = some R := by simp [a2, a1, hR]
      simp [Memory.ptrAddN, hm2, Nat.mul_one]
      omega
  let a4 := { a3 with locals := a3.locals.upd 7 (.int IntTy.u8 old) }
  have hload : StepCall p a3 (.load 7 (.int IntTy.u8) 6) .normal a4 := by
    apply StepCall.lift
    apply StepF.load (ty := .int IntTy.u8) (pv := .ptr rb (ro + (i >>> 3)))
      (v := .int IntTy.u8 old)
    · simp [a3, a4, a2, a1, Locals.upd]
    · rw [load_u8_cell a3.mem rb rb (ro + (i >>> 3)) old R
        (by simpa [a3, a2, a1] using hR) hcell]
  let a5 := { a4 with locals := a4.locals.upd 8 (.int IntTy.u32 7) }
  have hc8 : StepCall p a4 (.const 8 (.int IntTy.u32 7)) .normal a5 :=
    StepCall.lift StepF.const
  let a6 := { a5 with locals := a5.locals.upd 9 (.int IntTy.u32 (i &&& 7)) }
  have hband : StepCall p a5 (.bin 9 .band (some IntTy.u32) 2 8) .normal a6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 7)
      (v := .int IntTy.u32 (i &&& 7))
    · simpa [a5, a6, a4, a3, a2, a1, Locals.upd] using h2
    · simp [a5, a6, a4, a3, a2, a1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  let a7 := { a6 with locals := a6.locals.upd 10 (.int IntTy.u32 1) }
  have hc10 : StepCall p a6 (.const 10 (.int IntTy.u32 1)) .normal a7 :=
    StepCall.lift StepF.const
  let a8 := { a7 with locals := a7.locals.upd 11 (.int IntTy.u32 ((1 <<< (i &&& 7)) % 2 ^ 32)) }
  have hshl : StepCall p a7 (.bin 11 .shl (some IntTy.u32) 10 9) .normal a8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 (i &&& 7))
      (v := .int IntTy.u32 ((1 <<< (i &&& 7)) % 2 ^ 32))
    · simp [a7, a8, a6, a5, a4, a3, a2, a1, Locals.upd]
    · simp [a7, a8, a6, a5, a4, a3, a2, a1, Locals.upd]
    · have hy : i &&& 7 < 32 := by have := Nat.and_le_right (n := i) (m := 7); omega
      simp [Memory.evalBin, IntTy.u32, IntTy.modulus, hy]
  let a9 := { a8 with locals := a8.locals.upd 7 (.int IntTy.u32 old) }
  have hcast : StepCall p a8 (.cast 7 IntTy.u32 7) .normal a9 := by
    apply StepCall.lift
    apply StepF.cast (t := IntTy.u32) (va := .int IntTy.u8 old)
      (v := .int IntTy.u32 old)
    · simp [a8, a9, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
    · obtain ⟨_, _, hbyte⟩ := hcell
      simp [Memory.evalCast, IntTy.u32, IntTy.u8, IntTy.wrap, IntTy.modulus]
      omega
  have hbr : StepCall p a9 (.branch 3 1 2)
      (.jump (if v = 0 then 2 else 1)) a9 := by
    apply StepCall.lift
    by_cases hv : v = 0
    · rw [if_pos hv]
      apply StepF.branch (v := .int IntTy.u32 v) (b := false)
      · simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd] using h3
      · simp [Memory.truthy, hv]
    · rw [if_neg hv]
      apply StepF.branch (v := .int IntTy.u32 v) (b := true)
      · simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd] using h3
      · simp [Memory.truthy, hv]
  refine ⟨a9, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setReflexFunc_block0]
    exact RunsCall.step hc4 (RunsCall.step hshr (RunsCall.step hidx
      (RunsCall.step hload (RunsCall.step hc8 (RunsCall.step hband
        (RunsCall.step hc10 (RunsCall.step hshl (RunsCall.step hcast
          (RunsCall.stop (rest := []) hbr (by simp))))))))))
  · simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
  · simp [a9, a8, a7, a6, a5, a4, a3, a2, a1]

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

def setNew (old mask : Nat) : Nat :=
  IntTy.u8.wrap (((old ||| mask : Nat)) : Int)

def clearNew (old mask : Nat) : Nat :=
  IntTy.u8.wrap (((old &&& (mask ^^^ 255) : Nat)) : Int)

theorem setReflex_set_run (p : Prog)
    (s : State) (rb ro i old : Nat) (R : Block)
    (h6 : s.locals 6 = some (.ptr rb (ro + (i >>> 3))))
    (h7 : s.locals 7 = some (.int IntTy.u32 old))
    (h11 : s.locals 11 = some (.int IntTy.u32 ((1 <<< (i &&& 7)) % 2 ^ 32)))
    (hR : s.mem rb = some R)
    (hcell : Cell R (ro + (i >>> 3)) 1 old)
    (hro : s.ro = false) :
    ∃ sF, RunsCall p s (Func.block setReflexFunc 1) (.ret none) sF ∧
      sF.mem rb = some (splice R (ro + (i >>> 3))
        (encodeLE 1 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))) ∧
      sF.locals 12 = some (.int IntTy.u8
        (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32))) ∧
      sF.ro = s.ro ∧ (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  let vbor : Val := .int IntTy.u32 (old ||| ((1 <<< (i &&& 7)) % 2 ^ 32))
  let a1 := { s with locals := s.locals.upd 12 vbor }
  have hbor : StepCall p s
      (.bin 12 .bor (some IntTy.u32) 7 11) .normal a1 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 old)
      (vb := .int IntTy.u32 ((1 <<< (i &&& 7)) % 2 ^ 32))
      (v := .int IntTy.u32 (old ||| ((1 <<< (i &&& 7)) % 2 ^ 32)))
    · simpa [a1, Locals.upd] using h7
    · simpa [a1, Locals.upd] using h11
    · simp [Memory.evalBin, IntTy.u32]
  let vcast : Val := .int IntTy.u8 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32))
  let a2 := { a1 with locals := a1.locals.upd 12 vcast }
  have hcast : StepCall p a1
      (.cast 12 IntTy.u8 12) .normal a2 := by
    apply StepCall.lift
    apply StepF.cast (t := IntTy.u8)
      (va := .int IntTy.u32 (old ||| ((1 <<< (i &&& 7)) % 2 ^ 32)))
      (v := .int IntTy.u8 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))
    · rfl
    · rfl
  have hstore : Memory.store a2.mem (.int IntTy.u8) (.ptr rb (ro + (i >>> 3)))
      (.int IntTy.u8 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32))) =
      .ok (a2.mem.upd rb (splice R (ro + (i >>> 3))
        (encodeLE 1 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32))))) := by
    obtain ⟨hb, _, _⟩ := hcell
    have hdiv : (8 / 8 : Nat) = 1 := by decide
    simpa only [Memory.store, IntTy.u8, IntTy.bytes, hdiv, if_true] using
      writeBytes_eq a2.mem rb (ro + (i >>> 3)) R
        (by simpa [a2, a1] using hR)
        (encodeLE 1 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))
        (by simpa using hb)
  let a3 := { a2 with mem := a2.mem.upd rb (splice R (ro + (i >>> 3))
    (encodeLE 1 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))) }
  have hst : StepCall p a2 (.store (.int IntTy.u8) 6 12) .normal a3 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr rb (ro + (i >>> 3)))
      (v := .int IntTy.u8 (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))
    · simpa [a2, a1, Locals.upd] using h6
    · simp [a2, a1, vcast, Locals.upd]
    · simpa [a2, a1] using hro
    · simpa [a3] using hstore
  have hret : StepCall p a3 (.ret none) (.ret none) a3 :=
    StepCall.lift StepF.retNone
  refine ⟨a3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setReflexFunc_block1]
    exact RunsCall.step hbor (RunsCall.step hcast
      (RunsCall.step hst (RunsCall.stop (rest := []) hret (by simp))))
  · simp [a3, a2, a1]
  · simp [a3, a2, a1, vcast, Locals.upd]
  · simp [a3, a2, a1]
  · intro x hx; simp [a3, a2, a1, hx]

theorem setReflex_clear_run (p : Prog)
    (s : State) (rb ro i old : Nat) (R : Block)
    (h6 : s.locals 6 = some (.ptr rb (ro + (i >>> 3))))
    (h7 : s.locals 7 = some (.int IntTy.u32 old))
    (h11 : s.locals 11 = some (.int IntTy.u32 ((1 <<< (i &&& 7)) % 2 ^ 32)))
    (hR : s.mem rb = some R)
    (hcell : Cell R (ro + (i >>> 3)) 1 old)
    (hro : s.ro = false) :
    ∃ sF, RunsCall p s (Func.block setReflexFunc 2) (.ret none) sF ∧
      sF.mem rb = some (splice R (ro + (i >>> 3))
        (encodeLE 1 (clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))) ∧
      sF.locals 12 = some (.int IntTy.u8
        (clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32))) ∧
      sF.ro = s.ro ∧ (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  let m := (1 <<< (i &&& 7)) % 2 ^ 32
  let a1 := { s with locals := s.locals.upd 13 (.int IntTy.u32 255) }
  have hc255 : StepCall p s (.const 13 (.int IntTy.u32 255)) .normal a1 :=
    StepCall.lift StepF.const
  let a2 := { a1 with locals := a1.locals.upd 12 (.int IntTy.u32 (m ^^^ 255)) }
  have hbxor : StepCall p a1
      (.bin 12 .bxor (some IntTy.u32) 11 13) .normal a2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 m) (vb := .int IntTy.u32 255)
      (v := .int IntTy.u32 (m ^^^ 255))
    · simpa [a1, a2, m, Locals.upd] using h11
    · simp [a1, a2, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  let vband : Val := .int IntTy.u32 (old &&& (m ^^^ 255))
  let a3 := { a2 with locals := a2.locals.upd 12 vband }
  have hband : StepCall p a2
      (.bin 12 .band (some IntTy.u32) 7 12) .normal a3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 old) (vb := .int IntTy.u32 (m ^^^ 255))
      (v := .int IntTy.u32 (old &&& (m ^^^ 255)))
    · simpa [a2, a3, a1, Locals.upd] using h7
    · simp [a2, a3, a1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  let vcast : Val := .int IntTy.u8 (clearNew old m)
  let a4 := { a3 with locals := a3.locals.upd 12 vcast }
  have hcast : StepCall p a3
      (.cast 12 IntTy.u8 12) .normal a4 := by
    apply StepCall.lift
    apply StepF.cast (t := IntTy.u8)
      (va := .int IntTy.u32 (old &&& (m ^^^ 255)))
      (v := .int IntTy.u8 (clearNew old m))
    · rfl
    · rfl
  have hstore : Memory.store a4.mem (.int IntTy.u8) (.ptr rb (ro + (i >>> 3)))
      (.int IntTy.u8 (clearNew old m)) =
      .ok (a4.mem.upd rb (splice R (ro + (i >>> 3))
        (encodeLE 1 (clearNew old m)))) := by
    obtain ⟨hb, _, _⟩ := hcell
    have hdiv : (8 / 8 : Nat) = 1 := by decide
    simpa only [Memory.store, IntTy.u8, IntTy.bytes, hdiv, if_true] using
      writeBytes_eq a4.mem rb (ro + (i >>> 3)) R
        (by simpa [a4, a3, a2, a1] using hR)
        (encodeLE 1 (clearNew old m)) (by simpa using hb)
  let a5 := { a4 with mem := a4.mem.upd rb (splice R (ro + (i >>> 3))
    (encodeLE 1 (clearNew old m))) }
  have hst : StepCall p a4 (.store (.int IntTy.u8) 6 12) .normal a5 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr rb (ro + (i >>> 3)))
      (v := .int IntTy.u8 (clearNew old m))
    · simpa [a4, a3, a2, a1, Locals.upd] using h6
    · simp [a4, a3, a2, a1, vcast, Locals.upd]
    · simpa [a4, a3, a2, a1] using hro
    · simpa [a5] using hstore
  have hret : StepCall p a5 (.ret none) (.ret none) a5 :=
    StepCall.lift StepF.retNone
  refine ⟨a5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setReflexFunc_block2]
    exact RunsCall.step hc255 (RunsCall.step hbxor
      (RunsCall.step hband (RunsCall.step hcast
        (RunsCall.step hst (RunsCall.stop (rest := []) hret (by simp))))))
  · simp [a5, a4, a3, a2, a1, m]
  · simp [a5, a4, a3, a2, a1, m, vcast, Locals.upd]
  · simp [a5, a4, a3, a2, a1, m]
  · intro x hx; simp [a5, a4, a3, a2, a1, hx]

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- Full executed `set_reflex`: set when `v ≠ 0`, clear when `v = 0`. -/
theorem setReflex_run (p : Prog)
    (s : State) (rb ro i v old : Nat) (R : Block)
    (h0 : s.locals 0 = some (.ptr rb ro))
    (h2 : s.locals 2 = some (.int IntTy.u32 i))
    (h3 : s.locals 3 = some (.int IntTy.u32 v))
    (hR : s.mem rb = some R)
    (hcell : Cell R (ro + (i >>> 3)) 1 old)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall p s setReflexFunc 0 (.ret none) sF ∧
      sF.mem rb = some (splice R (ro + (i >>> 3))
        (encodeLE 1 (if v = 0 then clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
                                else setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))) ∧
      sF.ro = s.ro ∧ (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  obtain ⟨s9, h0run, h6, h7, h11, hm9, hr9⟩ :=
    setReflex_block0_run p s rb ro i v old R h0 h2 h3 hR hcell hro
  have hR9 : s9.mem rb = some R := by rw [hm9]; exact hR
  have hcell9 : Cell R (ro + (i >>> 3)) 1 old := hcell
  have hro9 : s9.ro = false := by rw [hr9]; exact hro
  by_cases hv : v = 0
  · obtain ⟨sF, hrun, hmem, _, hroF, hoth⟩ :=
      setReflex_clear_run p s9 rb ro i old R h6 h7 h11 hR9 hcell9 hro9
    have h0run' : RunsCall p s (Func.block setReflexFunc 0) (.jump 2) s9 := by
      simpa [hv] using h0run
    refine ⟨sF, BlockRunsCall.jump h0run' (BlockRunsCall.ret hrun), ?_⟩
    exact ⟨by simpa [hv] using hmem, by rw [hroF, hr9], fun x hx => by rw [hoth x hx, hm9]⟩
  · obtain ⟨sF, hrun, hmem, _, hroF, hoth⟩ :=
      setReflex_set_run p s9 rb ro i old R h6 h7 h11 hR9 hcell9 hro9
    have h0run' : RunsCall p s (Func.block setReflexFunc 0) (.jump 1) s9 := by
      simpa [hv] using h0run
    refine ⟨sF, BlockRunsCall.jump h0run' (BlockRunsCall.ret hrun), ?_⟩
    exact ⟨by simpa [hv] using hmem, by rw [hroF, hr9], fun x hx => by rw [hoth x hx, hm9]⟩

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- The updated byte is a valid one-byte cell of the spliced reflex array. -/
theorem cell_setReflex (R : Block) (ro i new : Nat)
    (hbound : ro + (i >>> 3) + 1 ≤ R.length) (hnew : new < 256) :
    Cell (splice R (ro + (i >>> 3)) (encodeLE 1 new))
      (ro + (i >>> 3)) 1 new :=
  cell_splice_same R (ro + (i >>> 3)) 1 new hbound (by simpa using hnew)

/-- Local spelling of the reflex-byte read (definitionally `reflexByte`). -/
def setReflexByte (R : Block) (ro i : Nat) : Nat :=
  decodeLE ((R.drop (ro + (i >>> 3))).take 1)

/-- Reading the just-written reflex bit byte returns the new byte. -/
theorem setReflexByte_splice_one (R : Block) (ro i new : Nat)
    (hbound : ro + (i >>> 3) + 1 ≤ R.length) (hnew : new < 256) :
    setReflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro i = new := by
  have hc := cell_setReflex R ro i new hbound hnew
  have hread : List.take 1
      ((splice R (ro + (i >>> 3)) (encodeLE 1 new)).drop (ro + (i >>> 3))) =
      encodeLE 1 new := hc.2.1
  simp only [setReflexByte]
  rw [hread, decodeLE_encodeLE]
  exact Nat.mod_eq_of_lt hc.2.2


end Obj.C0
