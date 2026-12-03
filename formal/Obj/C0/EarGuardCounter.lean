import Obj.C0.EarRing


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

theorem mul_bit_lt (a b : Nat) (hb : b = 0 ∨ b = 1) (ha : a < 2 ^ 32) :
    a * b < 2 ^ 32 := by
  rcases hb with rfl | rfl <;> simp [ha]

theorem mul_bit_eval (a b : Nat) (hb : b = 0 ∨ b = 1) (ha : a < 2 ^ 32) :
    Memory.evalBin BinOp.mul (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) =
      .ok (.int IntTy.u32 (a * b)) := by
  have ha' : a < 4294967296 := by omega
  rcases hb with rfl | rfl
  · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]
  · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (a : Int)) (by omega : (a : Int) < 4294967296)]
    simp

theorem one_sub_bit_eval (b : Nat) (hb : b = 0 ∨ b = 1) :
    Memory.evalBin BinOp.sub (some IntTy.u32) (.int IntTy.u32 1) (.int IntTy.u32 b) =
      .ok (.int IntTy.u32 (1 - b)) := by
  rcases hb with rfl | rfl <;>
    simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]

def earGuardCounterFunc : Func where
  params := #[20, 21, 22, 14]
  entry := 0
  blocks := #[
    [.const 30 (.int IntTy.u32 1),
     .bin 31 .sub (some IntTy.u32) 30 20,
     .bin 32 .mul (some IntTy.u32) 22 31,
     .bin 33 .band (some IntTy.u32) 20 21,
     .bin 34 .add (some IntTy.u32) 14 30,
     .bin 35 .mul (some IntTy.u32) 34 33,
     .bin 36 .mul (some IntTy.u32) 14 31,
     .bin 37 .bor (some IntTy.u32) 35 36,
     .ret none].toArray
  ]

def earGuardCounterProg : Prog := prog ++ #[earGuardCounterFunc]
def fid_earGuardCounter : Nat := prog.size

theorem ear_guard_counter_refines
    (s : State) (g over under relax : Nat)
    (h20 : s.locals 20 = some (.int IntTy.u32 over))
    (h21 : s.locals 21 = some (.int IntTy.u32 under))
    (h22 : s.locals 22 = some (.int IntTy.u32 g))
    (h14 : s.locals 14 = some (.int IntTy.u32 relax))
    (hover : over = 0 ∨ over = 1) (hunder : under = 0 ∨ under = 1)
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earGuardCounterProg s earGuardCounterFunc 0 (.ret none) sF ∧
      sF.locals 32 = some (.int IntTy.u32 (g * (1 - over))) ∧
      sF.locals 37 = some (.int IntTy.u32
        (((relax + 1) * (over &&& under)) ||| (relax * (1 - over)))) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  let hno : 1 - over = 0 ∨ 1 - over = 1 := by
    rcases hover with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  let no := 1 - over
  let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 1) }
  have hc30 : StepCall earGuardCounterProg s (.const 30 (.int IntTy.u32 1)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.u32 no) }
  have hsub : StepCall earGuardCounterProg u1 (.bin 31 .sub (some IntTy.u32) 30 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 over) (v := .int IntTy.u32 no)
    · simp [u1, Locals.upd]
    · simpa [u1, Locals.upd] using h20
    · simpa [no] using one_sub_bit_eval over hover
  let gn := g * no
  let u3 := { u2 with locals := u2.locals.upd 32 (.int IntTy.u32 gn) }
  have hmulG : StepCall earGuardCounterProg u2 (.bin 32 .mul (some IntTy.u32) 22 31) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 g) (vb := .int IntTy.u32 no) (v := .int IntTy.u32 gn)
    · simpa [u2, u1, Locals.upd] using h22
    · simp [u3, u2, u1, Locals.upd]
    · simpa [gn] using mul_bit_eval g no hno hg32
  let ou := over &&& under
  let hou : ou = 0 ∨ ou = 1 := by
    dsimp [ou]
    rcases hover with h0 | h1
    · left; simp [h0]
    · rcases hunder with k0 | k1
      · left; simp [h1, k0]
      · right; simp [h1, k1]
  let u4 := { u3 with locals := u3.locals.upd 33 (.int IntTy.u32 ou) }
  have hband : StepCall earGuardCounterProg u3 (.bin 33 .band (some IntTy.u32) 20 21) .normal u4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 over) (vb := .int IntTy.u32 under) (v := .int IntTy.u32 ou)
    · simpa [u3, u2, u1, Locals.upd] using h20
    · simpa [u4, u3, u2, u1, Locals.upd] using h21
    · simp [ou, Memory.evalBin, IntTy.u32]
  let rp1 := relax + 1
  let u5 := { u4 with locals := u4.locals.upd 34 (.int IntTy.u32 rp1) }
  have hrp132 : rp1 < 2 ^ 32 := by omega
  have haddR : StepCall earGuardCounterProg u4 (.bin 34 .add (some IntTy.u32) 14 30) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 relax) (vb := .int IntTy.u32 1) (v := .int IntTy.u32 rp1)
    · simpa [u4, u3, u2, u1, Locals.upd] using h14
    · rfl
    · exact u32_add_eval relax 1 rp1 rfl hrp132
  let rp1ou := rp1 * ou
  let u6 := { u5 with locals := u5.locals.upd 35 (.int IntTy.u32 rp1ou) }
  have hmul1 : StepCall earGuardCounterProg u5 (.bin 35 .mul (some IntTy.u32) 34 33) .normal u6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rp1) (vb := .int IntTy.u32 ou) (v := .int IntTy.u32 rp1ou)
    · simp [u1, u2, u3, u4, u5, u6, Locals.upd]
    · simp [u1, u2, u3, u4, u5, u6, Locals.upd]
    · simpa [rp1ou] using mul_bit_eval rp1 ou hou hrp132
  let rno := relax * no
  let u7 := { u6 with locals := u6.locals.upd 36 (.int IntTy.u32 rno) }
  have hrelax32 : relax < 2 ^ 32 := by omega
  have hmul2 : StepCall earGuardCounterProg u6 (.bin 36 .mul (some IntTy.u32) 14 31) .normal u7 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 relax) (vb := .int IntTy.u32 no) (v := .int IntTy.u32 rno)
    · simpa [u6, u5, u4, u3, u2, u1, Locals.upd] using h14
    · rfl
    · simpa [rno] using mul_bit_eval relax no hno hrelax32
  let rn := rp1ou ||| rno
  let u8 := { u7 with locals := u7.locals.upd 37 (.int IntTy.u32 rn) }
  have hbor : StepCall earGuardCounterProg u7 (.bin 37 .bor (some IntTy.u32) 35 36) .normal u8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rp1ou) (vb := .int IntTy.u32 rno) (v := .int IntTy.u32 rn)
    · simp [u1, u2, u3, u4, u5, u6, u7, u8, Locals.upd]
    · simp [u1, u2, u3, u4, u5, u6, u7, u8, Locals.upd]
    · simp [rn, Memory.evalBin, IntTy.u32]
  have hret : StepCall earGuardCounterProg u8 (.ret none) (.ret none) u8 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earGuardCounterProg s earGuardCounterFunc 0 (.ret none) u8 := by
    unfold earGuardCounterFunc
    exact BlockRunsCall.ret (RunsCall.step hc30 <| RunsCall.step hsub <|
      RunsCall.step hmulG <| RunsCall.step hband <| RunsCall.step haddR <|
      RunsCall.step hmul1 <| RunsCall.step hmul2 <|
      RunsCall.step hbor (RunsCall.stop hret (by simp)))
  refine ⟨u8, hrun, ?_, ?_, ?_, ?_⟩
  · simp [u1, u2, u3, u4, u5, u6, u7, u8, Locals.upd, gn, no]
  · simp [u1, u2, u3, u4, u5, u6, u7, u8, Locals.upd, rn, rp1ou, rno, rp1, ou, no]
  · simp [u1, u2, u3, u4, u5, u6, u7, u8]
  · simp [u1, u2, u3, u4, u5, u6, u7, u8, hro]

end Obj.C0
