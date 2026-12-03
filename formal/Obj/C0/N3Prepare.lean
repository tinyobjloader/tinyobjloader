import Obj.C0.Scale2d
import Obj.C0.PolyCore3

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Polygon core n==3: load the six projected coordinates

`w->p2d[0..5]` (three 2D points) into registers `10..15`, ready for the
`orient2d` and `scale6` call summaries.
-/

def pf64d (W : Block) (wo o : Nat) : Nat :=
  decodeLE ((W.drop (wo + o)).take 8)


def loadP2d6 : List Instr :=
  [.field 8 2 0,
   .load 10 .f64 8,
   .field 8 2 8,
   .load 11 .f64 8,
   .field 8 2 16,
   .load 12 .f64 8,
   .field 8 2 24,
   .load 13 .f64 8,
   .field 8 2 32,
   .load 14 .f64 8,
   .field 8 2 40,
   .load 15 .f64 8]

theorem load_p2d6_refines (s : State) (wb wo : Nat) (W : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (hW : s.mem wb = some W)
    (hlen : wo + 48 ≤ W.length)
    (hro : s.ro = false) :
    ∃ sF, RunsCall prog s loadP2d6 .normal sF ∧
      sF.locals 10 = some (.f64 (pf64d W wo 0)) ∧
      sF.locals 11 = some (.f64 (pf64d W wo 8)) ∧
      sF.locals 12 = some (.f64 (pf64d W wo 16)) ∧
      sF.locals 13 = some (.f64 (pf64d W wo 24)) ∧
      sF.locals 14 = some (.f64 (pf64d W wo 32)) ∧
      sF.locals 15 = some (.f64 (pf64d W wo 40)) ∧
      sF.mem wb = some W ∧
      sF.ro = s.ro ∧
      (∀ r, r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
        sF.locals r = s.locals r) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro := by
  let u1 : State := { s with locals := s.locals.upd 8 (.ptr wb (wo + 0)) }
  let u2 : State := { u1 with locals := u1.locals.upd 10 (.f64 (pf64d W wo 0)) }
  let u3 : State := { u2 with locals := u2.locals.upd 8 (.ptr wb (wo + 8)) }
  let u4 : State := { u3 with locals := u3.locals.upd 11 (.f64 (pf64d W wo 8)) }
  let u5 : State := { u4 with locals := u4.locals.upd 8 (.ptr wb (wo + 16)) }
  let u6 : State := { u5 with locals := u5.locals.upd 12 (.f64 (pf64d W wo 16)) }
  let u7 : State := { u6 with locals := u6.locals.upd 8 (.ptr wb (wo + 24)) }
  let u8 : State := { u7 with locals := u7.locals.upd 13 (.f64 (pf64d W wo 24)) }
  let u9 : State := { u8 with locals := u8.locals.upd 8 (.ptr wb (wo + 32)) }
  let u10 : State := { u9 with locals := u9.locals.upd 14 (.f64 (pf64d W wo 32)) }
  let u11 : State := { u10 with locals := u10.locals.upd 8 (.ptr wb (wo + 40)) }
  let u12 : State := { u11 with locals := u11.locals.upd 15 (.f64 (pf64d W wo 40)) }
  have hf0 : StepF prog s (.field 8 2 0) .normal u1 := by
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 0))
    · exact h2
    · simp [Memory.ptrAddN, hW]
      omega
  have hld0 : StepF prog u1 (.load 10 .f64 8) .normal u2 := by
    apply StepF.load (pv := .ptr wb (wo + 0)) (v := .f64 (pf64d W wo 0))
    · simp [u2, u1, Locals.upd]
    · have hb : wo + 8 ≤ W.length := by omega
      simp [Memory.load, readBytes, pf64d, hb, u1, hW]
  have hf8 : StepF prog u2 (.field 8 2 8) .normal u3 := by
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 8))
    · simp [u3, u2, u1, Locals.upd, h2]
    · simp [u3, u2, u1, Memory.ptrAddN, hW]
      omega
  have hld8 : StepF prog u3 (.load 11 .f64 8) .normal u4 := by
    apply StepF.load (pv := .ptr wb (wo + 8)) (v := .f64 (pf64d W wo 8))
    · simp [u4, u3, Locals.upd]
    · have hb : wo + 8 + 8 ≤ W.length := by omega
      simp [Memory.load, readBytes, pf64d, hb, u3, u2, u1, hW]
  have hf16 : StepF prog u4 (.field 8 2 16) .normal u5 := by
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 16))
    · simp [u5, u4, u3, u2, u1, Locals.upd, h2]
    · simp [u5, u4, u3, u2, u1, Memory.ptrAddN, hW]
      omega
  have hld16 : StepF prog u5 (.load 12 .f64 8) .normal u6 := by
    apply StepF.load (pv := .ptr wb (wo + 16)) (v := .f64 (pf64d W wo 16))
    · simp [u6, u5, Locals.upd]
    · have hb : wo + 16 + 8 ≤ W.length := by omega
      simp [Memory.load, readBytes, pf64d, hb, u5, u4, u3, u2, u1, hW]
  have hf24 : StepF prog u6 (.field 8 2 24) .normal u7 := by
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 24))
    · simp [u7, u6, u5, u4, u3, u2, u1, Locals.upd, h2]
    · simp [u7, u6, u5, u4, u3, u2, u1, Memory.ptrAddN, hW]
      omega
  have hld24 : StepF prog u7 (.load 13 .f64 8) .normal u8 := by
    apply StepF.load (pv := .ptr wb (wo + 24)) (v := .f64 (pf64d W wo 24))
    · simp [u8, u7, Locals.upd]
    · have hb : wo + 24 + 8 ≤ W.length := by omega
      simp [Memory.load, readBytes, pf64d, hb, u7, u6, u5, u4, u3, u2, u1, hW]
  have hf32 : StepF prog u8 (.field 8 2 32) .normal u9 := by
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 32))
    · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h2]
    · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Memory.ptrAddN, hW]
      omega
  have hld32 : StepF prog u9 (.load 14 .f64 8) .normal u10 := by
    apply StepF.load (pv := .ptr wb (wo + 32)) (v := .f64 (pf64d W wo 32))
    · simp [u10, u9, Locals.upd]
    · have hb : wo + 32 + 8 ≤ W.length := by omega
      simp [Memory.load, readBytes, pf64d, hb, u9, u8, u7, u6, u5, u4, u3, u2, u1, hW]
  have hf40 : StepF prog u10 (.field 8 2 40) .normal u11 := by
    apply StepF.field (pv := .ptr wb wo) (p' := .ptr wb (wo + 40))
    · simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, h2]
    · simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Memory.ptrAddN, hW]
      omega
  have hld40 : StepF prog u11 (.load 15 .f64 8) .normal u12 := by
    apply StepF.load (pv := .ptr wb (wo + 40)) (v := .f64 (pf64d W wo 40))
    · simp [u12, u11, Locals.upd]
    · have hb : wo + 40 + 8 ≤ W.length := by omega
      simp [Memory.load, readBytes, pf64d, hb, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hW]
  have hrun : RunsF prog s loadP2d6 .normal u12 := by
    unfold loadP2d6
    exact RunsF.step hf0 <| RunsF.step hld0 <| RunsF.step hf8 <|
      RunsF.step hld8 <| RunsF.step hf16 <| RunsF.step hld16 <|
      RunsF.step hf24 <| RunsF.step hld24 <| RunsF.step hf32 <|
      RunsF.step hld32 <| RunsF.step hf40 <| RunsF.step hld40 RunsF.nil
  refine ⟨u12, RunsF.toRunsCall hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
  · simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, Locals.upd]
  · simp [u12, u11, u10, u9, u8, u7, u6, u5, Locals.upd]
  · simp [u12, u11, u10, u9, u8, u7, Locals.upd]
  · simp [u12, u11, u10, u9, Locals.upd]
  · simp [u12, u11, Locals.upd]
  · simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hW]
  · simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hro]
  · intro r hr8 hr10 hr11 hr12 hr13 hr14 hr15
    simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd,
      hr8, hr10, hr11, hr12, hr13, hr14, hr15]
  · rfl
  · rfl

end Obj.C0
