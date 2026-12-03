import Obj.C0.FiniteScanFail

set_option linter.unusedSimpArgs false

/-!
# First raw fragment of `tobj_tess_project_f`

Loads `pts[0..2]`, casts them to double, and initialises `coordmax = 0.0`.
The coordinate-max and Newell loops are the next slices.
-/
namespace Obj.C0

open Obj.C0.Gen

def pf32 (P : Block) (po o : Nat) : Nat :=
  decodeLE ((P.drop (po + o)).take 4)

def pf64 (P : Block) (po o : Nat) : Nat :=
  Memory.f64Bits (Float32.toFloat (Memory.f32Of (pf32 P po o)))

def projectPrefix : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .field 6 0 0,
      .load 7 (.f32) 6,
      .fcast 8 .f64 7,
      .field 9 0 4,
      .load 10 (.f32) 9,
      .fcast 11 .f64 10,
      .field 12 0 8,
      .load 13 (.f32) 12,
      .fcast 14 .f64 13,
      .const 15 (.f64 0),
      .ret none
    ]
  ]

theorem project_prefix_refines
    (s : State) (pb po : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (hP : s.mem pb = some P)
    (hlen : po + 12 ≤ P.length) :
    ∃ sF, BlockRuns prog s projectPrefix 0 (.ret none) sF ∧
      sF.locals 8 = some (.f64 (pf64 P po 0)) ∧
      sF.locals 11 = some (.f64 (pf64 P po 4)) ∧
      sF.locals 14 = some (.f64 (pf64 P po 8)) ∧
      sF.locals 15 = some (.f64 0) ∧
      sF.mem = s.mem := by
  let s1 : State := { s with locals := s.locals.upd 6 (.ptr pb po) }
  let s2 : State := { s1 with locals := s1.locals.upd 7 (.f32 (pf32 P po 0)) }
  let s3 : State := { s2 with locals := s2.locals.upd 8 (.f64 (pf64 P po 0)) }
  let s4 : State := { s3 with locals := s3.locals.upd 9 (.ptr pb (po + 4)) }
  let s5 : State := { s4 with locals := s4.locals.upd 10 (.f32 (pf32 P po 4)) }
  let s6 : State := { s5 with locals := s5.locals.upd 11 (.f64 (pf64 P po 4)) }
  let s7 : State := { s6 with locals := s6.locals.upd 12 (.ptr pb (po + 8)) }
  let s8 : State := { s7 with locals := s7.locals.upd 13 (.f32 (pf32 P po 8)) }
  let s9 : State := { s8 with locals := s8.locals.upd 14 (.f64 (pf64 P po 8)) }
  let s10 : State := { s9 with locals := s9.locals.upd 15 (.f64 0) }
  have hb0 : po + 0 + 4 ≤ P.length := by omega
  have hb4 : po + 4 + 4 ≤ P.length := by omega
  have hb8 : po + 8 + 4 ≤ P.length := by omega
  have hf1 : StepF prog s (.field 6 0 0) .normal s1 := by
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb po)
    · exact h0
    · simp [Memory.ptrAddN, hP, hlen]
      omega
  have hl1 : StepF prog s1 (.load 7 .f32 6) .normal s2 := by
    apply StepF.load (pv := .ptr pb po) (v := .f32 (pf32 P po 0))
    · simp [s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s1, hP, hb0]
  have hc1 : StepF prog s2 (.fcast 8 .f64 7) .normal s3 := by
    apply StepF.fcast (va := .f32 (pf32 P po 0)) (v := .f64 (pf64 P po 0))
    · simp [s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf2 : StepF prog s3 (.field 9 0 4) .normal s4 := by
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 4))
    · simpa [s3, s2, s1, Locals.upd] using h0
    · simp [s3, s2, s1, Memory.ptrAddN, hP, hlen]
      omega
  have hl2 : StepF prog s4 (.load 10 .f32 9) .normal s5 := by
    apply StepF.load (pv := .ptr pb (po + 4)) (v := .f32 (pf32 P po 4))
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s4, s3, s2, s1, hP, hb4]
  have hc2 : StepF prog s5 (.fcast 11 .f64 10) .normal s6 := by
    apply StepF.fcast (va := .f32 (pf32 P po 4)) (v := .f64 (pf64 P po 4))
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf3 : StepF prog s6 (.field 12 0 8) .normal s7 := by
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 8))
    · simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hP, hlen]
      omega
  have hl3 : StepF prog s7 (.load 13 .f32 12) .normal s8 := by
    apply StepF.load (pv := .ptr pb (po + 8)) (v := .f32 (pf32 P po 8))
    · simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s7, s6, s5, s4, s3, s2, s1, hP, hb8]
  have hc3 : StepF prog s8 (.fcast 14 .f64 13) .normal s9 := by
    apply StepF.fcast (va := .f32 (pf32 P po 8)) (v := .f64 (pf64 P po 8))
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hcm : StepF prog s9 (.const 15 (.f64 0)) .normal s10 := StepF.const
  have hret : StepF prog s10 (.ret none) (.ret none) s10 := StepF.retNone
  have hrun : RunsF prog s (projectPrefix.block 0) (.ret none) s10 := by
    simp only [projectPrefix]
    exact RunsF.step hf1 (RunsF.step hl1 (RunsF.step hc1
      (RunsF.step hf2 (RunsF.step hl2 (RunsF.step hc2
      (RunsF.step hf3 (RunsF.step hl3 (RunsF.step hc3
      (RunsF.step hcm (RunsF.stop hret (by simp)))))))))))
  refine ⟨s10, BlockRuns.ret hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]

end Obj.C0
