import Obj.C0.EarDecisionTail
import Obj.C0.EarEpsScale

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! The f64 comparison prefix of the decision block: dabs, wind*raw, and the
two comparisons, producing the bits consumed by `ear_decision_tail`. -/

def earCompareInstrs : List Instr :=
  [.call (some 70) 9 #[65],
   .fbin 71 .mul .f64 66 65,
   .fbin 72 .le .f64 70 96,
   .fbin 73 .gt .f64 71 96]

theorem ear_compare_step (s : State) (raw wind eps deg convex : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 96 = some (.f64 eps))
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hro : s.ro = false) :
    ∃ sC, RunsCall earMemLoopProg s earCompareInstrs .normal sC ∧
      sC.locals 72 = some (.int IntTy.i32 deg) ∧
      sC.locals 73 = some (.int IntTy.i32 convex) ∧
      sC.mem = s.mem ∧ sC.ro = s.ro ∧
      (∀ r, r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → sC.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 70 (.f64 (dabsM raw)) }
  have hDabs0 : StepCall prog s (.call (some 70) 9 #[65]) .normal u1 := by
    simpa [u1] using tobj_dabs_call_summary s 70 65 raw h65 hro
  have hDabs : StepCall earMemLoopProg s (.call (some 70) 9 #[65]) .normal u1 := by
    change StepCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc])
      s (.call (some 70) 9 #[65]) .normal u1
    exact stepCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) hDabs0
  let u2 := { u1 with locals := u1.locals.upd 71 (.f64 (fmulBits wind raw)) }
  have hmul : StepCall earMemLoopProg u1 (.fbin 71 .mul .f64 66 65) .normal u2 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 raw) (v := .f64 (fmulBits wind raw))
    · simpa [u2, u1, Locals.upd] using h66
    · simpa [u2, u1, Locals.upd] using h65
    · simp [Memory.evalFBin, fmulBits]
  let u3 := { u2 with locals := u2.locals.upd 72 (.int IntTy.i32 deg) }
  have hle : StepCall earMemLoopProg u2 (.fbin 72 .le .f64 70 96) .normal u3 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (dabsM raw)) (vb := .f64 eps) (v := .int IntTy.i32 deg)
    · simp [u3, u2, u1, Locals.upd]
    · simpa [u3, u2, u1, Locals.upd] using h67
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fle, hdeg]
      rfl
  let u4 := { u3 with locals := u3.locals.upd 73 (.int IntTy.i32 convex) }
  have hgt : StepCall earMemLoopProg u3 (.fbin 73 .gt .f64 71 96) .normal u4 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (fmulBits wind raw)) (vb := .f64 eps) (v := .int IntTy.i32 convex)
    · simp [u4, u3, u2, Locals.upd]
    · simpa [u4, u3, u2, u1, Locals.upd] using h67
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fgt', hconv]
      rfl
  refine ⟨u4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [earCompareInstrs]
    exact RunsCall.step hDabs (RunsCall.step hmul
      (RunsCall.step hle (RunsCall.step hgt RunsCall.nil)))
  · rfl
  · rfl
  · rfl
  · rfl
  · intro r h70 h71 h72 h73
    simp [u4, u3, u2, u1, Locals.upd, h70, h71, h72, h73]



/-! The pure clip bit computed by the executed block equals the first component
of `clipDecision`, for any blocked flag in {0,1}. -/

theorem ear_clip_eq_clipDecision (raw wind eps blocked deg convex clip : Nat)
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked))) :
    clip = (clipDecision raw wind eps blocked).1 := by
  by_cases hd : fle (dabsM raw) eps
  · have hd' : deg = 1 := by simp [hdeg, hd]
    subst deg
    rw [hclip]
    have hc01 : convex = 0 ∨ convex = 1 := by rw [hconv]; split <;> simp
    rcases hc01 with rfl | rfl <;> rcases hblocked with rfl | rfl <;>
      simp [clipDecision, hd]
  · have hd' : deg = 0 := by simp [hdeg, hd]
    subst deg
    by_cases hc : fgt' (fmulBits wind raw) eps
    · have hc' : convex = 1 := by simp [hconv, hc]
      subst convex
      rw [hclip]
      rcases hblocked with rfl | rfl <;> simp [clipDecision, hd, hc]
    · have hc' : convex = 0 := by simp [hconv, hc]
      subst convex
      rw [hclip]
      simp [clipDecision, hd, hc]


/-- The forced-clip override: `deg := deg | forced` (register 60 holds the guard chain's
forced-clip bit). -/
def earForceInstrs : List Instr :=
  [.cast 78 IntTy.i32 60, .bin 72 .bor (some IntTy.i32) 72 78]

theorem ear_force_step (s : State) (deg forced : Nat)
    (h72 : s.locals 72 = some (.int IntTy.i32 deg))
    (h97 : s.locals 60 = some (.int IntTy.u32 forced))
    (hf : forced = 0 ∨ forced = 1) (hd : deg = 0 ∨ deg = 1) :
    ∃ sF, RunsCall earMemLoopProg s earForceInstrs .normal sF ∧
      sF.locals 72 = some (.int IntTy.i32 (Nat.lor deg forced)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 72 → r ≠ 78 → sF.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 78 (.int IntTy.i32 forced) }
  have hcast : StepCall earMemLoopProg s (.cast 78 IntTy.i32 60) .normal u1 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.u32 forced) (v := .int IntTy.i32 forced)
    · exact h97
    · rcases hf with h | h <;> simp [h, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
  let u2 := { u1 with locals := u1.locals.upd 72 (.int IntTy.i32 (Nat.lor deg forced)) }
  have hbor : StepCall earMemLoopProg u1 (.bin 72 .bor (some IntTy.i32) 72 78) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 deg) (vb := .int IntTy.i32 forced)
      (v := .int IntTy.i32 (Nat.lor deg forced))
    · simpa [u1, Locals.upd] using h72
    · simp [u1, Locals.upd]
    · rcases hf with h | h <;> rcases hd with h' | h' <;>
        simp [h, h', Memory.evalBin, IntTy.i32]
  refine ⟨u2, ?_, ?_, rfl, rfl, ?_⟩
  · dsimp [earForceInstrs]
    exact RunsCall.step hcast (RunsCall.step hbor RunsCall.nil)
  · simp [u2, Locals.upd]
  · intro r h72' h78
    simp [u2, u1, Locals.upd, h72', h78]

/-! A drop-in replacement for `ear_mem_decision_step` with data-driven inputs.
When the pure clip decision is 1, the whole block dispatches to label 3. -/

theorem ear_mem_decision_step_general (s : State)
    (raw wind eps blocked deg convex clip : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h67 : s.locals 67 = some (.f64 eps))
    (h97 : s.locals 60 = some (.int IntTy.u32 0))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip1 : clip = 1)
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 96 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  let s0 : State := { s with locals := s.locals.upd 96 (.f64 (epsScaled 0 eps)) }
  have hS : StepCall earMemLoopProg s (.call (some 96) fid_epsScale #[63, 67]) .normal s0 :=
    eps_scale_call s 0 eps 63 67 96 h63 h67 (by omega)
  have hs0 : epsScaled 0 eps = eps := rfl
  have h65' : s0.locals 65 = some (.f64 raw) := by simpa [s0, Locals.upd] using h65
  have h66' : s0.locals 66 = some (.f64 wind) := by simpa [s0, Locals.upd] using h66
  have h96' : s0.locals 96 = some (.f64 eps) := by simp [s0, Locals.upd, hs0]
  have h60' : s0.locals 60 = some (.int IntTy.u32 0) := by simpa [s0, Locals.upd] using h97
  have h68' : s0.locals 68 = some (.int IntTy.i32 blocked) := by simpa [s0, Locals.upd] using h68
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s0 raw wind eps deg convex h65' h66' h96' hdeg hconv hro
  have hdeg01 : deg = 0 ∨ deg = 1 := by rw [hdeg]; split <;> simp
  have h97C : sC.locals 60 = some (.int IntTy.u32 0) := by
    simpa [hlocC 60 (by decide) (by decide) (by decide) (by decide)] using h60'
  obtain ⟨sF, hF, h72F, hmemF, hroF, hlocF⟩ :=
    ear_force_step sC deg 0 h72 h97C (Or.inl rfl) hdeg01
  have hlz : Nat.lor deg 0 = deg := Nat.or_zero deg
  rw [hlz] at h72F
  have h73F : sF.locals 73 = some (.int IntTy.i32 convex) := by
    rw [hlocF 73 (by decide) (by decide)]; exact h73
  have h68C : sF.locals 68 = some (.int IntTy.i32 blocked) := by
    rw [hlocF 68 (by decide) (by decide), hlocC 68 (by decide) (by decide) (by decide) (by decide)]; exact h68
  obtain ⟨sD, hD, hv, hlocD, hmemD, hroD⟩ :=
    (ear_decision_tail sF deg convex blocked clip h72F h73F h68C hblocked hclip).1 hclip1
  refine ⟨sD, ?_, hv, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal (RunsCall.step hS RunsCall.nil) (RunsCall.append_normal hC (RunsCall.append_normal hF hD))
  · intro r h38 h70 h71 h72' h73' h74 h75 h76 h77 h78 h96r
    have hs0r : s0.locals r = s.locals r := by simp [s0, Locals.upd, h96r]
    exact (((hlocD r h38 h74 h75 h76 h77).trans (hlocF r h72' h78)).trans (hlocC r h70 h71 h72' h73')).trans hs0r
  · exact ((hmemD.trans hmemF).trans hmemC)
  · exact ((hroD.trans hroF).trans hroC)


theorem ear_mem_decision_step_noclip (s : State)
    (raw wind eps blocked deg convex clip : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h67 : s.locals 67 = some (.f64 eps))
    (h97 : s.locals 60 = some (.int IntTy.u32 0))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip0 : clip = 0)
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 4) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 96 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  let s0 : State := { s with locals := s.locals.upd 96 (.f64 (epsScaled 0 eps)) }
  have hS : StepCall earMemLoopProg s (.call (some 96) fid_epsScale #[63, 67]) .normal s0 :=
    eps_scale_call s 0 eps 63 67 96 h63 h67 (by omega)
  have hs0 : epsScaled 0 eps = eps := rfl
  have h65' : s0.locals 65 = some (.f64 raw) := by simpa [s0, Locals.upd] using h65
  have h66' : s0.locals 66 = some (.f64 wind) := by simpa [s0, Locals.upd] using h66
  have h96' : s0.locals 96 = some (.f64 eps) := by simp [s0, Locals.upd, hs0]
  have h60' : s0.locals 60 = some (.int IntTy.u32 0) := by simpa [s0, Locals.upd] using h97
  have h68' : s0.locals 68 = some (.int IntTy.i32 blocked) := by simpa [s0, Locals.upd] using h68
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s0 raw wind eps deg convex h65' h66' h96' hdeg hconv hro
  have hdeg01 : deg = 0 ∨ deg = 1 := by rw [hdeg]; split <;> simp
  have h97C : sC.locals 60 = some (.int IntTy.u32 0) := by
    simpa [hlocC 60 (by decide) (by decide) (by decide) (by decide)] using h60'
  obtain ⟨sF, hF, h72F, hmemF, hroF, hlocF⟩ :=
    ear_force_step sC deg 0 h72 h97C (Or.inl rfl) hdeg01
  have hlz : Nat.lor deg 0 = deg := Nat.or_zero deg
  rw [hlz] at h72F
  have h73F : sF.locals 73 = some (.int IntTy.i32 convex) := by
    rw [hlocF 73 (by decide) (by decide)]; exact h73
  have h68C : sF.locals 68 = some (.int IntTy.i32 blocked) := by
    rw [hlocF 68 (by decide) (by decide), hlocC 68 (by decide) (by decide) (by decide) (by decide)]; exact h68
  obtain ⟨sD, hD, hv, hlocD, hmemD, hroD⟩ :=
    (ear_decision_tail sF deg convex blocked clip h72F h73F h68C hblocked hclip).2 hclip0
  refine ⟨sD, ?_, hv, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal (RunsCall.step hS RunsCall.nil) (RunsCall.append_normal hC (RunsCall.append_normal hF hD))
  · intro r h38 h70 h71 h72' h73' h74 h75 h76 h77 h78 h96r
    have hs0r : s0.locals r = s.locals r := by simp [s0, Locals.upd, h96r]
    exact (((hlocD r h38 h74 h75 h76 h77).trans (hlocF r h72' h78)).trans (hlocC r h70 h71 h72' h73')).trans hs0r
  · exact ((hmemD.trans hmemF).trans hmemC)
  · exact ((hroD.trans hroF).trans hroC)

theorem ear_mem_decision_gen_clip (s : State)
    (raw wind eps blocked deg convex clip relax : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax)) (hrl : relax ≤ 2)
    (h67 : s.locals 67 = some (.f64 eps))
    (h97 : s.locals 60 = some (.int IntTy.u32 0))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) (epsScaled relax eps) then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) (epsScaled relax eps) then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip1 : clip = 1)
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 96 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  let s0 : State := { s with locals := s.locals.upd 96 (.f64 (epsScaled relax eps)) }
  have hS : StepCall earMemLoopProg s (.call (some 96) fid_epsScale #[63, 67]) .normal s0 :=
    eps_scale_call s relax eps 63 67 96 h63 h67 hrl
  have h65' : s0.locals 65 = some (.f64 raw) := by simpa [s0, Locals.upd] using h65
  have h66' : s0.locals 66 = some (.f64 wind) := by simpa [s0, Locals.upd] using h66
  have h96' : s0.locals 96 = some (.f64 (epsScaled relax eps)) := by simp [s0, Locals.upd]
  have h60' : s0.locals 60 = some (.int IntTy.u32 0) := by simpa [s0, Locals.upd] using h97
  have h68' : s0.locals 68 = some (.int IntTy.i32 blocked) := by simpa [s0, Locals.upd] using h68
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s0 raw wind (epsScaled relax eps) deg convex h65' h66' h96' hdeg hconv hro
  have hdeg01 : deg = 0 ∨ deg = 1 := by rw [hdeg]; split <;> simp
  have h97C : sC.locals 60 = some (.int IntTy.u32 0) := by
    simpa [hlocC 60 (by decide) (by decide) (by decide) (by decide)] using h60'
  obtain ⟨sF, hF, h72F, hmemF, hroF, hlocF⟩ :=
    ear_force_step sC deg 0 h72 h97C (Or.inl rfl) hdeg01
  have hlz : Nat.lor deg 0 = deg := Nat.or_zero deg
  rw [hlz] at h72F
  have h73F : sF.locals 73 = some (.int IntTy.i32 convex) := by
    rw [hlocF 73 (by decide) (by decide)]; exact h73
  have h68C : sF.locals 68 = some (.int IntTy.i32 blocked) := by
    rw [hlocF 68 (by decide) (by decide), hlocC 68 (by decide) (by decide) (by decide) (by decide)]; exact h68
  obtain ⟨sD, hD, hv, hlocD, hmemD, hroD⟩ :=
    (ear_decision_tail sF deg convex blocked clip h72F h73F h68C hblocked hclip).1 hclip1
  refine ⟨sD, ?_, hv, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal (RunsCall.step hS RunsCall.nil) (RunsCall.append_normal hC (RunsCall.append_normal hF hD))
  · intro r h38 h70 h71 h72' h73' h74 h75 h76 h77 h78 h96r
    have hs0r : s0.locals r = s.locals r := by simp [s0, Locals.upd, h96r]
    exact (((hlocD r h38 h74 h75 h76 h77).trans (hlocF r h72' h78)).trans (hlocC r h70 h71 h72' h73')).trans hs0r
  · exact ((hmemD.trans hmemF).trans hmemC)
  · exact ((hroD.trans hroF).trans hroC)


theorem ear_mem_decision_gen_noclip (s : State)
    (raw wind eps blocked deg convex clip relax : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax)) (hrl : relax ≤ 2)
    (h67 : s.locals 67 = some (.f64 eps))
    (h97 : s.locals 60 = some (.int IntTy.u32 0))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) (epsScaled relax eps) then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) (epsScaled relax eps) then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip0 : clip = 0)
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 4) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 96 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  let s0 : State := { s with locals := s.locals.upd 96 (.f64 (epsScaled relax eps)) }
  have hS : StepCall earMemLoopProg s (.call (some 96) fid_epsScale #[63, 67]) .normal s0 :=
    eps_scale_call s relax eps 63 67 96 h63 h67 hrl
  have h65' : s0.locals 65 = some (.f64 raw) := by simpa [s0, Locals.upd] using h65
  have h66' : s0.locals 66 = some (.f64 wind) := by simpa [s0, Locals.upd] using h66
  have h96' : s0.locals 96 = some (.f64 (epsScaled relax eps)) := by simp [s0, Locals.upd]
  have h60' : s0.locals 60 = some (.int IntTy.u32 0) := by simpa [s0, Locals.upd] using h97
  have h68' : s0.locals 68 = some (.int IntTy.i32 blocked) := by simpa [s0, Locals.upd] using h68
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s0 raw wind (epsScaled relax eps) deg convex h65' h66' h96' hdeg hconv hro
  have hdeg01 : deg = 0 ∨ deg = 1 := by rw [hdeg]; split <;> simp
  have h97C : sC.locals 60 = some (.int IntTy.u32 0) := by
    simpa [hlocC 60 (by decide) (by decide) (by decide) (by decide)] using h60'
  obtain ⟨sF, hF, h72F, hmemF, hroF, hlocF⟩ :=
    ear_force_step sC deg 0 h72 h97C (Or.inl rfl) hdeg01
  have hlz : Nat.lor deg 0 = deg := Nat.or_zero deg
  rw [hlz] at h72F
  have h73F : sF.locals 73 = some (.int IntTy.i32 convex) := by
    rw [hlocF 73 (by decide) (by decide)]; exact h73
  have h68C : sF.locals 68 = some (.int IntTy.i32 blocked) := by
    rw [hlocF 68 (by decide) (by decide), hlocC 68 (by decide) (by decide) (by decide) (by decide)]; exact h68
  obtain ⟨sD, hD, hv, hlocD, hmemD, hroD⟩ :=
    (ear_decision_tail sF deg convex blocked clip h72F h73F h68C hblocked hclip).2 hclip0
  refine ⟨sD, ?_, hv, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal (RunsCall.step hS RunsCall.nil) (RunsCall.append_normal hC (RunsCall.append_normal hF hD))
  · intro r h38 h70 h71 h72' h73' h74 h75 h76 h77 h78 h96r
    have hs0r : s0.locals r = s.locals r := by simp [s0, Locals.upd, h96r]
    exact (((hlocD r h38 h74 h75 h76 h77).trans (hlocF r h72' h78)).trans (hlocC r h70 h71 h72' h73')).trans hs0r
  · exact ((hmemD.trans hmemF).trans hmemC)
  · exact ((hroD.trans hroF).trans hroC)


/-- Forced clip (`guardForced = 1`): the decision register is forced to `1` whatever the geometry. -/
theorem ear_mem_decision_gen_forced (s : State)
    (raw wind eps blocked deg convex relax : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax)) (hrl : relax ≤ 2)
    (h67 : s.locals 67 = some (.f64 eps))
    (h97 : s.locals 60 = some (.int IntTy.u32 1))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) (epsScaled relax eps) then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) (epsScaled relax eps) then 1 else 0)
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧
      sD.locals 38 = some (.int IntTy.i32 1) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 → r ≠ 78 → r ≠ 96 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  let s0 : State := { s with locals := s.locals.upd 96 (.f64 (epsScaled relax eps)) }
  have hS : StepCall earMemLoopProg s (.call (some 96) fid_epsScale #[63, 67]) .normal s0 :=
    eps_scale_call s relax eps 63 67 96 h63 h67 hrl
  have h65' : s0.locals 65 = some (.f64 raw) := by simpa [s0, Locals.upd] using h65
  have h66' : s0.locals 66 = some (.f64 wind) := by simpa [s0, Locals.upd] using h66
  have h96' : s0.locals 96 = some (.f64 (epsScaled relax eps)) := by simp [s0, Locals.upd]
  have h60' : s0.locals 60 = some (.int IntTy.u32 1) := by simpa [s0, Locals.upd] using h97
  have h68' : s0.locals 68 = some (.int IntTy.i32 blocked) := by simpa [s0, Locals.upd] using h68
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s0 raw wind (epsScaled relax eps) deg convex h65' h66' h96' hdeg hconv hro
  have hdeg01 : deg = 0 ∨ deg = 1 := by rw [hdeg]; split <;> simp
  have h97C : sC.locals 60 = some (.int IntTy.u32 1) := by
    simpa [hlocC 60 (by decide) (by decide) (by decide) (by decide)] using h60'
  obtain ⟨sF, hF, h72F, hmemF, hroF, hlocF⟩ :=
    ear_force_step sC deg 1 h72 h97C (Or.inr rfl) hdeg01
  have hl1 : Nat.lor deg 1 = 1 := by rcases hdeg01 with h | h <;> subst h <;> decide
  rw [hl1] at h72F
  have h73F : sF.locals 73 = some (.int IntTy.i32 convex) := by
    rw [hlocF 73 (by decide) (by decide)]; exact h73
  have h68C : sF.locals 68 = some (.int IntTy.i32 blocked) := by
    rw [hlocF 68 (by decide) (by decide), hlocC 68 (by decide) (by decide) (by decide) (by decide)]; exact h68'
  have hclip : (1 : Nat) = Nat.lor 1 (Nat.land convex (1 - blocked)) := by
    have hc01 : convex = 0 ∨ convex = 1 := by rw [hconv]; split <;> simp
    rcases hc01 with h | h <;> rcases hblocked with h' | h' <;> subst h <;> subst h' <;> decide
  obtain ⟨sD, hD, hv, hlocD, hmemD, hroD⟩ :=
    (ear_decision_tail sF 1 convex blocked 1 h72F h73F h68C hblocked hclip).1 rfl
  refine ⟨sD, ?_, hv, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal (RunsCall.step hS RunsCall.nil) (RunsCall.append_normal hC (RunsCall.append_normal hF hD))
  · intro r h38 h70 h71 h72' h73' h74 h75 h76 h77 h78 h96r
    have hs0r : s0.locals r = s.locals r := by simp [s0, Locals.upd, h96r]
    exact (((hlocD r h38 h74 h75 h76 h77).trans (hlocF r h72' h78)).trans (hlocC r h70 h71 h72' h73')).trans hs0r
  · exact ((hmemD.trans hmemF).trans hmemC)
  · exact ((hroD.trans hroF).trans hroC)


end Obj.C0
