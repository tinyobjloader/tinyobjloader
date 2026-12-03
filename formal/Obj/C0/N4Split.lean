import Obj.C0.N4Decision

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Polygon core n==4: split/status decision

For bits `d02,d13,tie ∈ {0,1}`:
  A = d02*(1-d13), B = (1-d02)*d13
  split = A + tie*(1-A)*(1-B)
  deg   = (1-d02)*(1-d13)
  result = split + 2*deg
-/

def n4SplitResult (d02 d13 tie : Nat) : Nat :=
  let a := d02 * (1 - d13)
  let b := (1 - d02) * d13
  a + tie * (1 - a) * (1 - b) + 2 * ((1 - d02) * (1 - d13))

def splitStatus (d02 d13 tie : Nat) : Nat :=
  if d02 = 1 ∧ d13 ≠ 1 then 1
  else if d13 = 1 ∧ d02 ≠ 1 then 0
  else tie

def degStatus (d02 d13 : Nat) : Nat :=
  if d02 ≠ 1 ∧ d13 ≠ 1 then polyStatusDeg else polyStatusOK

theorem bin_sub_one_u32 (b : Nat) (hb : b = 0 ∨ b = 1) : Memory.evalBin BinOp.sub (some IntTy.u32) (.int IntTy.u32 1) (.int IntTy.u32 b) = .ok (.int IntTy.u32 (1 - b)) := by
  rcases hb with rfl | rfl <;>
    simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]

theorem bin_mul_u32 (a b : Nat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    Memory.evalBin BinOp.mul (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) =
      .ok (.int IntTy.u32 (a * b)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]

theorem bin_add_u32 (a b : Nat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    Memory.evalBin BinOp.add (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) =
      .ok (.int IntTy.u32 (a + b)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]

def n4SplitFunc : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    [.const 10 (.int IntTy.u32 1),
     .bin 3 .sub (some IntTy.u32) 10 1,
     .bin 4 .mul (some IntTy.u32) 0 3,
     .bin 5 .sub (some IntTy.u32) 10 0,
     .bin 6 .mul (some IntTy.u32) 5 1,
     .bin 7 .sub (some IntTy.u32) 10 4,
     .bin 8 .sub (some IntTy.u32) 10 6,
     .bin 9 .mul (some IntTy.u32) 7 8,
     .bin 11 .mul (some IntTy.u32) 2 9,
     .bin 12 .add (some IntTy.u32) 4 11,
     .bin 13 .mul (some IntTy.u32) 5 3,
     .const 14 (.int IntTy.u32 2),
     .bin 15 .mul (some IntTy.u32) 13 14,
     .bin 16 .add (some IntTy.u32) 12 15,
     .ret (some 16)].toArray
  ]

def n4SplitProg : Prog := d02Prog ++ #[n4SplitFunc]
def fid_n4Split : Nat := d02Prog.size

theorem n4_split_call_summary (s : State) (dst : Reg) (d02 d13 tie : Nat)
    (ra rb rc : Reg)
    (h0 : s.locals ra = some (.int IntTy.u32 d02))
    (h1 : s.locals rb = some (.int IntTy.u32 d13))
    (h2 : s.locals rc = some (.int IntTy.u32 tie))
    (hd0 : d02 = 0 ∨ d02 = 1) (hd1 : d13 = 0 ∨ d13 = 1)
    (ht : tie = 0 ∨ tie = 1) :
    StepCall n4SplitProg s (.call (some dst) fid_n4Split #[ra, rb, rc]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.u32 (n4SplitResult d02 d13 tie)), mem := s.mem, ro := s.ro } := by
  let A := d02 * (1 - d13)
  let B := (1 - d02) * d13
  let C := (1 - A) * (1 - B)
  let S := A + tie * C
  let D := (1 - d02) * (1 - d13)
  let R := S + 2 * D
  have hA : A = 0 ∨ A = 1 := by
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp [A]
  have hB : B = 0 ∨ B = 1 := by
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp [B]
  have hC : C = 0 ∨ C = 1 := by
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp [C, B, A]
  have hS : S = 0 ∨ S = 1 ∨ S = 2 := by
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [S, C, B, A]
  have hD : D = 0 ∨ D = 1 := by
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp [D]
  let vs : Array Val := #[.int IntTy.u32 d02, .int IntTy.u32 d13, .int IntTy.u32 tie]
  let frame : State := ⟨frameLocals n4SplitFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.int IntTy.u32 d02) := by simp [frame, vs, n4SplitFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.int IntTy.u32 d13) := by simp [frame, vs, n4SplitFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.int IntTy.u32 tie) := by simp [frame, vs, n4SplitFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  let u1 := { frame with locals := frame.locals.upd 10 (.int IntTy.u32 1) }
  let u2 := { u1 with locals := u1.locals.upd 3 (.int IntTy.u32 (1 - d13)) }
  let u3 := { u2 with locals := u2.locals.upd 4 (.int IntTy.u32 A) }
  let u4 := { u3 with locals := u3.locals.upd 5 (.int IntTy.u32 (1 - d02)) }
  let u5 := { u4 with locals := u4.locals.upd 6 (.int IntTy.u32 B) }
  let u6 := { u5 with locals := u5.locals.upd 7 (.int IntTy.u32 (1 - A)) }
  let u7 := { u6 with locals := u6.locals.upd 8 (.int IntTy.u32 (1 - B)) }
  let u8 := { u7 with locals := u7.locals.upd 9 (.int IntTy.u32 C) }
  let u9 := { u8 with locals := u8.locals.upd 11 (.int IntTy.u32 (tie * C)) }
  let u10 := { u9 with locals := u9.locals.upd 12 (.int IntTy.u32 S) }
  let u11 := { u10 with locals := u10.locals.upd 13 (.int IntTy.u32 D) }
  let u12 := { u11 with locals := u11.locals.upd 14 (.int IntTy.u32 2) }
  let u13 := { u12 with locals := u12.locals.upd 15 (.int IntTy.u32 (D * 2)) }
  let u14 := { u13 with locals := u13.locals.upd 16 (.int IntTy.u32 R) }
  have hc10 : StepCall n4SplitProg frame (.const 10 (.int IntTy.u32 1)) .normal u1 := StepCall.lift StepF.const
  have hs3 : StepCall n4SplitProg u1 (.bin 3 .sub (some IntTy.u32) 10 1) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 d13) (v := .int IntTy.u32 (1 - d13))
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hf1
    · exact bin_sub_one_u32 d13 hd1
  have hm4 : StepCall n4SplitProg u2 (.bin 4 .mul (some IntTy.u32) 0 3) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 d02) (vb := .int IntTy.u32 (1 - d13)) (v := .int IntTy.u32 A)
    · simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hf0
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simpa [A] using bin_mul_u32 d02 (1 - d13) hd0 (by rcases hd1 with rfl | rfl <;> simp)
  have hs5 : StepCall n4SplitProg u3 (.bin 5 .sub (some IntTy.u32) 10 0) .normal u4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 d02) (v := .int IntTy.u32 (1 - d02))
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hf0
    · exact bin_sub_one_u32 d02 hd0
  have hm6 : StepCall n4SplitProg u4 (.bin 6 .mul (some IntTy.u32) 5 1) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (1 - d02)) (vb := .int IntTy.u32 d13) (v := .int IntTy.u32 B)
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hf1
    · simpa [B] using bin_mul_u32 (1 - d02) d13 (by rcases hd0 with rfl | rfl <;> simp) hd1
  have hs7 : StepCall n4SplitProg u5 (.bin 7 .sub (some IntTy.u32) 10 4) .normal u6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 A) (v := .int IntTy.u32 (1 - A))
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · exact bin_sub_one_u32 A hA
  have hs8 : StepCall n4SplitProg u6 (.bin 8 .sub (some IntTy.u32) 10 6) .normal u7 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 B) (v := .int IntTy.u32 (1 - B))
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · exact bin_sub_one_u32 B hB
  have hm9 : StepCall n4SplitProg u7 (.bin 9 .mul (some IntTy.u32) 7 8) .normal u8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (1 - A)) (vb := .int IntTy.u32 (1 - B)) (v := .int IntTy.u32 C)
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simpa [C] using bin_mul_u32 (1 - A) (1 - B)
        (by rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp [A]) (by rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp [B])
  have hm11 : StepCall n4SplitProg u8 (.bin 11 .mul (some IntTy.u32) 2 9) .normal u9 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 tie) (vb := .int IntTy.u32 C) (v := .int IntTy.u32 (tie * C))
    · simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hf2
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · exact bin_mul_u32 tie C ht hC
  have ha12 : StepCall n4SplitProg u9 (.bin 12 .add (some IntTy.u32) 4 11) .normal u10 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 A) (vb := .int IntTy.u32 (tie * C)) (v := .int IntTy.u32 S)
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · have hTC : tie * C = 0 ∨ tie * C = 1 := by
        rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [C, B, A]
      simpa [S] using bin_add_u32 A (tie * C) hA hTC
  have hm13 : StepCall n4SplitProg u10 (.bin 13 .mul (some IntTy.u32) 5 3) .normal u11 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (1 - d02)) (vb := .int IntTy.u32 (1 - d13)) (v := .int IntTy.u32 D)
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simpa [D] using bin_mul_u32 (1 - d02) (1 - d13)
        (by rcases hd0 with rfl | rfl <;> simp) (by rcases hd1 with rfl | rfl <;> simp)
  have hc14 : StepCall n4SplitProg u11 (.const 14 (.int IntTy.u32 2)) .normal u12 := StepCall.lift StepF.const
  have hm15 : StepCall n4SplitProg u12 (.bin 15 .mul (some IntTy.u32) 13 14) .normal u13 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 D) (vb := .int IntTy.u32 2) (v := .int IntTy.u32 (D * 2))
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp [D, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have ha16 : StepCall n4SplitProg u13 (.bin 16 .add (some IntTy.u32) 12 15) .normal u14 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 S) (vb := .int IntTy.u32 (D * 2)) (v := .int IntTy.u32 R)
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp [R, S, D, C, B, A, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hret : StepCall n4SplitProg u14 (.ret (some 16))
      (.ret (some (.int IntTy.u32 R))) u14 := by
    apply StepCall.lift
    apply StepF.retSome
    simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
  have hrun : BlockRunsCall n4SplitProg frame n4SplitFunc 0
      (.ret (some (.int IntTy.u32 R))) u14 := by
    unfold n4SplitFunc
    exact BlockRunsCall.ret (RunsCall.step hc10 <| RunsCall.step hs3 <|
      RunsCall.step hm4 <| RunsCall.step hs5 <| RunsCall.step hm6 <|
      RunsCall.step hs7 <| RunsCall.step hs8 <| RunsCall.step hm9 <|
      RunsCall.step hm11 <| RunsCall.step ha12 <| RunsCall.step hm13 <|
      RunsCall.step hc14 <| RunsCall.step hm15 <| RunsCall.step ha16 <|
      RunsCall.stop hret (by simp))
  have hf : n4SplitProg.getFunc fid_n4Split = some n4SplitFunc := by
    change (d02Prog ++ #[n4SplitFunc])[d02Prog.size]? = some n4SplitFunc
    simp
  have hargs : readArgs s.locals #[ra, rb, rc] =
      some #[.int IntTy.u32 d02, .int IntTy.u32 d13, .int IntTy.u32 tie] := by
    simp [readArgs, h0, h1, h2]
  have hstep := StepCall.callSome (p := n4SplitProg) (dst := dst) (f := fid_n4Split)
    (args := #[ra, rb, rc]) (vs := vs) (fn := n4SplitFunc) (v := .int IntTy.u32 R)
    (s' := u14) hargs hf rfl hrun
  have hR : R = n4SplitResult d02 d13 tie := by
    simp [R, S, D, C, B, A, n4SplitResult, Nat.mul_assoc]
  have hstate : { s with mem := u14.mem, locals := s.locals.upd dst (.int IntTy.u32 R) } =
      { s with locals := s.locals.upd dst (.int IntTy.u32 (n4SplitResult d02 d13 tie)), mem := s.mem, ro := s.ro } := by
    rw [hR]
  rw [hstate] at hstep
  exact hstep

theorem n4_split_result_eq (d02 d13 tie : Nat)
    (hd0 : d02 = 0 ∨ d02 = 1) (hd1 : d13 = 0 ∨ d13 = 1)
    (ht : tie = 0 ∨ tie = 1) :
    n4SplitResult d02 d13 tie =
      (splitStatus d02 d13 tie) + 2 * (degStatus d02 d13) := by
  rcases hd0 with h02 | h02
  all_goals rcases hd1 with h13 | h13
  all_goals rcases ht with ht | ht
  all_goals subst_vars
  all_goals decide

theorem n4_split_result_parts (d02 d13 tie : Nat)
    (hd0 : d02 = 0 ∨ d02 = 1) (hd1 : d13 = 0 ∨ d13 = 1)
    (ht : tie = 0 ∨ tie = 1) :
    n4SplitResult d02 d13 tie % 2 = splitStatus d02 d13 tie ∧
    n4SplitResult d02 d13 tie / 2 = degStatus d02 d13 := by
  rcases hd0 with h02 | h02
  all_goals rcases hd1 with h13 | h13
  all_goals rcases ht with ht | ht
  all_goals subst_vars
  all_goals decide

end Obj.C0
