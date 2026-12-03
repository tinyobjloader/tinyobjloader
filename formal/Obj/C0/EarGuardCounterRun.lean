import Obj.C0.EarMemGuard
import Obj.C0.EarGuard
import Obj.C0.EarGuardCounter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

def earGuardCounterInstrsCanon : List Instr :=
  [.const 30 (.int IntTy.u32 1),
   .bin 31 .sub (some IntTy.u32) 30 60,
   .bin 32 .mul (some IntTy.u32) 62 31,
   .bin 33 .band (some IntTy.u32) 60 61,
   .bin 34 .add (some IntTy.u32) 63 30,
   .bin 35 .mul (some IntTy.u32) 34 33,
   .bin 36 .mul (some IntTy.u32) 63 31,
   .bin 37 .bor (some IntTy.u32) 35 36,
   .bin 39 .sub (some IntTy.u32) 30 61,
   .bin 38 .band (some IntTy.u32) 60 39]

theorem ear_guard_counter_run
    (s : State) (g over under relax : Nat)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = 0 ∨ over = 1) (hunder : under = 0 ∨ under = 1)
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2)
    (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s earGuardCounterInstrsCanon (.normal) sF ∧
      sF.locals 32 = some (.int IntTy.u32 (g * (1 - over))) ∧
      sF.locals 37 = some (.int IntTy.u32
        (((relax + 1) * (over &&& under)) ||| (relax * (1 - over)))) ∧
      sF.locals 38 = some (.int IntTy.u32 (over &&& (1 - under))) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 → r ≠ 38 → r ≠ 39 → r ≠ 63 →
        sF.locals r = s.locals r) := by
  let hno : 1 - over = 0 ∨ 1 - over = 1 := by
    rcases hover with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  let no := 1 - over
  let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 1) }
  have hc30 : StepCall earMemLoopProg s (.const 30 (.int IntTy.u32 1)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.u32 no) }
  have hsub : StepCall earMemLoopProg u1 (.bin 31 .sub (some IntTy.u32) 30 60) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 over) (v := .int IntTy.u32 no)
    · simp [u1, Locals.upd]
    · simpa [u1, Locals.upd] using h60
    · simpa [no] using one_sub_bit_eval over hover
  let gn := g * no
  let u3 := { u2 with locals := u2.locals.upd 32 (.int IntTy.u32 gn) }
  have hmulG : StepCall earMemLoopProg u2 (.bin 32 .mul (some IntTy.u32) 62 31) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 g) (vb := .int IntTy.u32 no) (v := .int IntTy.u32 gn)
    · simpa [u2, u1, Locals.upd] using h62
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
  have hband : StepCall earMemLoopProg u3 (.bin 33 .band (some IntTy.u32) 60 61) .normal u4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 over) (vb := .int IntTy.u32 under) (v := .int IntTy.u32 ou)
    · simpa [u3, u2, u1, Locals.upd] using h60
    · simpa [u4, u3, u2, u1, Locals.upd] using h61
    · simp [ou, Memory.evalBin, IntTy.u32]
  let rp1 := relax + 1
  let u5 := { u4 with locals := u4.locals.upd 34 (.int IntTy.u32 rp1) }
  have hrp132 : rp1 < 2 ^ 32 := by omega
  have haddR : StepCall earMemLoopProg u4 (.bin 34 .add (some IntTy.u32) 63 30) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 relax) (vb := .int IntTy.u32 1) (v := .int IntTy.u32 rp1)
    · simpa [u4, u3, u2, u1, Locals.upd] using h63
    · rfl
    · exact u32_add_eval relax 1 rp1 rfl hrp132
  let rp1ou := rp1 * ou
  let u6 := { u5 with locals := u5.locals.upd 35 (.int IntTy.u32 rp1ou) }
  have hmul1 : StepCall earMemLoopProg u5 (.bin 35 .mul (some IntTy.u32) 34 33) .normal u6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rp1) (vb := .int IntTy.u32 ou) (v := .int IntTy.u32 rp1ou)
    · simp [u1, u2, u3, u4, u5, u6, Locals.upd]
    · simp [u1, u2, u3, u4, u5, u6, Locals.upd]
    · simpa [rp1ou] using mul_bit_eval rp1 ou hou hrp132
  let rno := relax * no
  let u7 := { u6 with locals := u6.locals.upd 36 (.int IntTy.u32 rno) }
  have hrelax32 : relax < 2 ^ 32 := by omega
  have hmul2 : StepCall earMemLoopProg u6 (.bin 36 .mul (some IntTy.u32) 63 31) .normal u7 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 relax) (vb := .int IntTy.u32 no) (v := .int IntTy.u32 rno)
    · simpa [u6, u5, u4, u3, u2, u1, Locals.upd] using h63
    · rfl
    · simpa [rno] using mul_bit_eval relax no hno hrelax32
  let rn := rp1ou ||| rno
  let u8 := { u7 with locals := u7.locals.upd 37 (.int IntTy.u32 rn) }
  have hbor : StepCall earMemLoopProg u7 (.bin 37 .bor (some IntTy.u32) 35 36) .normal u8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rp1ou) (vb := .int IntTy.u32 rno) (v := .int IntTy.u32 rn)
    · simp [u1, u2, u3, u4, u5, u6, u7, u8, Locals.upd]
    · simp [u1, u2, u3, u4, u5, u6, u7, u8, Locals.upd]
    · simp [rn, Memory.evalBin, IntTy.u32]
  let nunder := 1 - under
  let u9 := { u8 with locals := u8.locals.upd 39 (.int IntTy.u32 nunder) }
  have hnunder' : nunder = 0 ∨ nunder = 1 := by
    rcases hunder with h0 | h1
    · right; simp [nunder, h0]
    · left; simp [nunder, h1]
  have hsub2 : StepCall earMemLoopProg u8 (.bin 39 .sub (some IntTy.u32) 30 61) .normal u9 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 1) (vb := .int IntTy.u32 under) (v := .int IntTy.u32 nunder)
    · rfl
    · simpa [u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h61
    · simpa [nunder] using one_sub_bit_eval under hunder
  let forced := over &&& nunder
  let u10 := { u9 with locals := u9.locals.upd 38 (.int IntTy.u32 forced) }
  have hband2 : StepCall earMemLoopProg u9 (.bin 38 .band (some IntTy.u32) 60 39) .normal u10 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 over) (vb := .int IntTy.u32 nunder) (v := .int IntTy.u32 forced)
    · simpa [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h60
    · rfl
    · simp [forced, Memory.evalBin, IntTy.u32]
  have hrun : RunsCall earMemLoopProg s earGuardCounterInstrsCanon (.normal) u10 := by
    dsimp [earGuardCounterInstrsCanon]
    exact RunsCall.step hc30 <| RunsCall.step hsub <|
      RunsCall.step hmulG <| RunsCall.step hband <| RunsCall.step haddR <|
      RunsCall.step hmul1 <| RunsCall.step hmul2 <|
      RunsCall.step hbor <| RunsCall.step hsub2 <|
      RunsCall.step hband2 RunsCall.nil
  refine ⟨u10, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [u10, u9, forced, nunder, Locals.upd]
  · simp [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]
  · simp [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, hro]
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h63
    simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h63]



/-! The executed chain computes exactly the bit-level `guardBits` update from
the C guard/relax model (`EarGuard.lean`). -/

theorem ear_guard_counter_matches_guardBits
    (s : State) (rem g relax over under : Nat)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 (g + 1)))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = if g + 1 > rem then 1 else 0)
    (hunder : under = if relax < 2 then 1 else 0)
    (hg1_32 : g + 1 < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s earGuardCounterInstrsCanon (.normal) sF ∧
      sF.locals 32 = some (.int IntTy.u32 (guardBits rem g relax).1) ∧
      sF.locals 37 = some (.int IntTy.u32 (guardBits rem g relax).2.1) := by
  have hover' : over = 0 ∨ over = 1 := by rw [hover]; split <;> simp
  have hunder' : under = 0 ∨ under = 1 := by rw [hunder]; split <;> simp
  obtain ⟨sF, hRun, hG32, hG37, _, _, _⟩ :=
    ear_guard_counter_run s (g + 1) over under relax h60 h61 h62 h63
      hover' hunder' hg1_32 hrl hro
  refine ⟨sF, hRun, ?_, ?_⟩
  · simpa [guardBits, hover, hunder] using hG32
  · simpa [guardBits, hover, hunder] using hG37

theorem ear_guard_block_matches_outcome
    (s : State) (rem g relax over under : Nat)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 (g + 1)))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = if g + 1 > rem then 1 else 0)
    (hunder : under = if relax < 2 then 1 else 0)
    (hg1_32 : g + 1 < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s earGuardCounterInstrsCanon (.normal) sF ∧
      sF.locals 32 = some (.int IntTy.u32 (guardOutcome rem g relax).1) ∧
      sF.locals 37 = some (.int IntTy.u32 (guardOutcome rem g relax).2.1) ∧
      sF.locals 38 = some (.int IntTy.u32 (guardOutcome rem g relax).2.2) := by
  have hover' : over = 0 ∨ over = 1 := by rw [hover]; split <;> simp
  have hunder' : under = 0 ∨ under = 1 := by rw [hunder]; split <;> simp
  obtain ⟨sF, hRun, hG32, hG37, hG38, _, _, _⟩ :=
    ear_guard_counter_run s (g + 1) over under relax h60 h61 h62 h63
      hover' hunder' hg1_32 hrl hro
  have hbits := guardBits_eq_outcome rem g relax hrl
  refine ⟨sF, hRun, ?_, ?_, ?_⟩
  · rw [← hbits]
    simpa [guardBits, hover, hunder] using hG32
  · rw [← hbits]
    simpa [guardBits, hover, hunder] using hG37
  · rw [← hbits]
    simpa [guardBits, hover, hunder] using hG38

end Obj.C0
