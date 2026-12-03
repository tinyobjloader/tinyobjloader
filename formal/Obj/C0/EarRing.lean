import Obj.C0.EarFinal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: FlatC refinement of one ring-initialization step

The C code builds the active ring with

```
for (i = 0; i < n; i++) {
  nxt[i] = (i + 1) % n;
  prv[i] = (i + n - 1) % n;
}
```

This module refines one iteration (for `0 < i`, `i < n`, `n ≤ 2^31` so the
u32 intermediate `i + n - 1` does not wrap). The full loop is folded by the
same `Runs`-based pattern used for the fan loop.
-/

theorem u32_add_eval (a b r : Nat) (hr : a + b = r) (hr32 : r < 2 ^ 32) :
    Memory.evalBin BinOp.add (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) =
      .ok (.int IntTy.u32 r) := by
  simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]
  rw [← Int.natCast_add]
  have hlt : ((a + b : Nat) : Int) < 4294967296 := by omega
  rw [Int.emod_eq_of_lt (by omega) hlt]
  simp [hr]

theorem u32_sub_eval (a b r : Nat) (hba : b ≤ a) (hr : a - b = r) (hr32 : r < 2 ^ 32) :
    Memory.evalBin BinOp.sub (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) =
      .ok (.int IntTy.u32 r) := by
  simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]
  have hcast : ((a : Int) - (b : Int)) = (a - b : Nat) := by omega
  rw [hcast]
  have hlt : ((a - b : Nat) : Int) < 4294967296 := by omega
  rw [Int.emod_eq_of_lt (by omega) hlt]
  simp [hr]

theorem u32_mod_eval (a b r : Nat) (hb : b ≠ 0) (hb32 : b < 2 ^ 32) (hr : a % b = r) :
    Memory.evalBin BinOp.mod (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) =
      .ok (.int IntTy.u32 r) := by
  simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32, hb]
  have hmodlt : a % b < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt a (Nat.pos_of_ne_zero hb)) hb32
  rw [← Int.natCast_emod]
  have hlt : ((a % b : Nat) : Int) < 4294967296 := by omega
  rw [Int.emod_eq_of_lt (by omega) hlt]
  simp [hr]

def ringInitStepFunc : Func where
  params := #[2, 3, 12, 13]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 1),
     .bin 21 .add (some IntTy.u32) 12 20,
     .bin 22 .mod (some IntTy.u32) 21 13,
     .index 30 2 12 4,
     .store (.int IntTy.u32) 30 22,
     .bin 23 .add (some IntTy.u32) 12 13,
     .bin 24 .sub (some IntTy.u32) 23 20,
     .bin 25 .mod (some IntTy.u32) 24 13,
     .index 31 3 12 4,
     .store (.int IntTy.u32) 31 25,
     .bin 12 .add (some IntTy.u32) 12 20,
     .ret none].toArray
  ]

def ringInitStepProg : Prog := prog ++ #[ringInitStepFunc]
def fid_ringInitStep : Nat := prog.size

theorem ring_init_step_refines
    (s : State) (nb no pb po : Nat) (N P : Block)
    (i n : Nat)
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 i))
    (h13 : s.locals 13 = some (.int IntTy.u32 n))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hi : 0 < i) (hin : i < n) (hn2 : 2 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : no + i * 4 + 4 ≤ N.length) (hpidx : po + i * 4 + 4 ≤ P.length)
    (hne : nb ≠ pb) (hro : s.ro = false) :
    let succ := (i + 1) % n
    let prev := (i + n - 1) % n
    ∃ sF, BlockRunsCall ringInitStepProg s ringInitStepFunc 0 (.ret none) sF ∧
      sF.mem nb = some (splice N (no + i * 4) (encodeLE 4 succ)) ∧
      sF.mem pb = some (splice P (po + i * 4) (encodeLE 4 prev)) ∧
      sF.locals 12 = some (.int IntTy.u32 (i + 1)) := by
  dsimp only
  have hnpos : 0 < n := by omega
  have hn32 : n < 2 ^ 32 := by omega
  have hi32 : i < 2 ^ 32 := by omega
  have hi1_32 : i + 1 < 2 ^ 32 := by omega
  have hin_32 : i + n < 2 ^ 32 := by omega
  have hin1_32 : i + n - 1 < 2 ^ 32 := by omega
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 1) }
  have hc20 : StepCall ringInitStepProg s (.const 20 (.int IntTy.u32 1)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.u32 (i + 1)) }
  have hadd1 : StepCall ringInitStepProg u1 (.bin 21 .add (some IntTy.u32) 12 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (i + 1))
    · simpa [u2, u1, Locals.upd] using h12
    · simp [u2, u1, Locals.upd]
    · exact u32_add_eval i 1 (i + 1) rfl hi1_32
  let u3 := { u2 with locals := u2.locals.upd 22 (.int IntTy.u32 ((i + 1) % n)) }
  have hmod1 : StepCall ringInitStepProg u2 (.bin 22 .mod (some IntTy.u32) 21 13) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (i + 1)) (vb := .int IntTy.u32 n)
      (v := .int IntTy.u32 ((i + 1) % n))
    · simp [u3, u2, Locals.upd]
    · simpa [u3, u2, u1, Locals.upd] using h13
    · exact u32_mod_eval (i + 1) n ((i + 1) % n) (by omega) hn32 rfl
  have hptrN : Memory.ptrAddN u3.mem (.ptr nb no) (i * 4) =
      .ok (.ptr nb (no + i * 4)) := by
    simpa [u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N)
      (q := i * 4) hN (by omega)
  let u4 := { u3 with locals := u3.locals.upd 30 (.ptr nb (no + i * 4)) }
  have hidxN : StepCall ringInitStepProg u3 (.index 30 2 12 4) .normal u4 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := i)
      (p' := .ptr nb (no + i * 4))
    · simpa [u4, Locals.upd, u3, u2, u1] using h2
    · simpa [u4, Locals.upd, u3, u2, u1] using h12
    · simpa [u4, Locals.upd] using hptrN
  have hstN : Memory.store u4.mem (.int IntTy.u32) (.ptr nb (no + i * 4))
      (.int IntTy.u32 ((i + 1) % n)) =
      .ok (u4.mem.upd nb (splice N (no + i * 4) (encodeLE 4 ((i + 1) % n)))) := by
    simpa [Memory.store, IntTy.bytes, IntTy.u32] using
      writeBytes_eq u4.mem nb (no + i * 4) N (by simpa [u4, u3, u2, u1] using hN)
        (encodeLE 4 ((i + 1) % n)) (by simpa using hnidx)
  let u5 := { u4 with mem := u4.mem.upd nb (splice N (no + i * 4) (encodeLE 4 ((i + 1) % n))) }
  have hstoreN : StepCall ringInitStepProg u4 (.store (.int IntTy.u32) 30 22) .normal u5 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr nb (no + i * 4))
      (v := .int IntTy.u32 ((i + 1) % n))
      (m' := u4.mem.upd nb (splice N (no + i * 4) (encodeLE 4 ((i + 1) % n))))
    · simp [u5, u4, Locals.upd]
    · simp [u5, u4, u3, Locals.upd]
    · simpa [u5, u4, u3, u2, u1] using hro
    · exact hstN
  let u6 := { u5 with locals := u5.locals.upd 23 (.int IntTy.u32 (i + n)) }
  have hadd2 : StepCall ringInitStepProg u5 (.bin 23 .add (some IntTy.u32) 12 13) .normal u6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 n)
      (v := .int IntTy.u32 (i + n))
    · simpa [u6, u5, u4, u3, u2, u1, Locals.upd] using h12
    · simpa [u6, u5, u4, u3, u2, u1, Locals.upd] using h13
    · exact u32_add_eval i n (i + n) rfl hin_32
  let u7 := { u6 with locals := u6.locals.upd 24 (.int IntTy.u32 (i + n - 1)) }
  have hsub2 : StepCall ringInitStepProg u6 (.bin 24 .sub (some IntTy.u32) 23 20) .normal u7 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (i + n)) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (i + n - 1))
    · simp [u7, u6, Locals.upd]
    · simp [u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · exact u32_sub_eval (i + n) 1 (i + n - 1) (by omega) rfl hin1_32
  let u8 := { u7 with locals := u7.locals.upd 25 (.int IntTy.u32 ((i + n - 1) % n)) }
  have hmod2 : StepCall ringInitStepProg u7 (.bin 25 .mod (some IntTy.u32) 24 13) .normal u8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (i + n - 1)) (vb := .int IntTy.u32 n)
      (v := .int IntTy.u32 ((i + n - 1) % n))
    · simp [u8, u7, Locals.upd]
    · simpa [u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h13
    · exact u32_mod_eval (i + n - 1) n ((i + n - 1) % n) (by omega) hn32 rfl
  have hu5pb : u5.mem pb = some P := by simp [u5, Ne.symm hne, u4, u3, u2, u1, hP]
  have hptrP : Memory.ptrAddN u8.mem (.ptr pb po) (i * 4) =
      .ok (.ptr pb (po + i * 4)) := by
    simpa [u8, u7, u6] using ptrAddN_eq (m := u5.mem) (b := pb) (o := po) (R := P)
      (q := i * 4) hu5pb (by omega)
  let u9 := { u8 with locals := u8.locals.upd 31 (.ptr pb (po + i * 4)) }
  have hidxP : StepCall ringInitStepProg u8 (.index 31 3 12 4) .normal u9 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := i)
      (p' := .ptr pb (po + i * 4))
    · simpa [u9, Locals.upd, u8, u7, u6, u5, u4, u3, u2, u1] using h3
    · simpa [u9, Locals.upd, u8, u7, u6, u5, u4, u3, u2, u1] using h12
    · simpa [u9, Locals.upd] using hptrP
  have hstP : Memory.store u9.mem (.int IntTy.u32) (.ptr pb (po + i * 4))
      (.int IntTy.u32 ((i + n - 1) % n)) =
      .ok (u9.mem.upd pb (splice P (po + i * 4) (encodeLE 4 ((i + n - 1) % n)))) := by
    simpa [Memory.store, IntTy.bytes, IntTy.u32] using
      writeBytes_eq u9.mem pb (po + i * 4) P (by simpa [u9, u8, u7, u6] using hu5pb)
        (encodeLE 4 ((i + n - 1) % n)) (by simpa using hpidx)
  let u10 := { u9 with mem := u9.mem.upd pb (splice P (po + i * 4) (encodeLE 4 ((i + n - 1) % n))) }
  have hstoreP : StepCall ringInitStepProg u9 (.store (.int IntTy.u32) 31 25) .normal u10 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr pb (po + i * 4))
      (v := .int IntTy.u32 ((i + n - 1) % n))
      (m' := u9.mem.upd pb (splice P (po + i * 4) (encodeLE 4 ((i + n - 1) % n))))
    · simp [u10, u9, Locals.upd]
    · simp [u10, u9, u8, Locals.upd]
    · simpa [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using hro
    · exact hstP
  let u11 := { u10 with locals := u10.locals.upd 12 (.int IntTy.u32 (i + 1)) }
  have hadd3 : StepCall ringInitStepProg u10 (.bin 12 .add (some IntTy.u32) 12 20) .normal u11 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (i + 1))
    · simpa [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h12
    · simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · exact u32_add_eval i 1 (i + 1) rfl hi1_32
  have hret : StepCall ringInitStepProg u11 (.ret none) (.ret none) u11 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall ringInitStepProg s ringInitStepFunc 0 (.ret none) u11 := by
    unfold ringInitStepFunc
    exact BlockRunsCall.ret (RunsCall.step hc20 <| RunsCall.step hadd1 <|
      RunsCall.step hmod1 <| RunsCall.step hidxN <| RunsCall.step hstoreN <|
      RunsCall.step hadd2 <| RunsCall.step hsub2 <| RunsCall.step hmod2 <|
      RunsCall.step hidxP <| RunsCall.step hstoreP <|
      RunsCall.step hadd3 (RunsCall.stop hret (by simp)))
  refine ⟨u11, hrun, ?_, ?_, ?_⟩
  · simpa [u11, u10, u9, u8, u7, u6, u5, u4, hne] using hN
  · simp [u11, u10, hu5pb]
  · simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, Locals.upd]

end Obj.C0
