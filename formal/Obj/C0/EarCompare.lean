import Obj.C0.EarDecisionTail

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! The f64 comparison prefix of the decision block: dabs, wind*raw, and the
two comparisons, producing the bits consumed by `ear_decision_tail`. -/

def earCompareInstrs : List Instr :=
  [.call (some 70) 9 #[65],
   .fbin 71 .mul .f64 66 65,
   .fbin 72 .le .f64 70 67,
   .fbin 73 .gt .f64 71 67]

theorem ear_compare_step (s : State) (raw wind eps deg convex : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps))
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
    change StepCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc])
      s (.call (some 70) 9 #[65]) .normal u1
    exact stepCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) hDabs0
  let u2 := { u1 with locals := u1.locals.upd 71 (.f64 (fmulBits wind raw)) }
  have hmul : StepCall earMemLoopProg u1 (.fbin 71 .mul .f64 66 65) .normal u2 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 raw) (v := .f64 (fmulBits wind raw))
    · simpa [u2, u1, Locals.upd] using h66
    · simpa [u2, u1, Locals.upd] using h65
    · simp [Memory.evalFBin, fmulBits]
  let u3 := { u2 with locals := u2.locals.upd 72 (.int IntTy.i32 deg) }
  have hle : StepCall earMemLoopProg u2 (.fbin 72 .le .f64 70 67) .normal u3 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (dabsM raw)) (vb := .f64 eps) (v := .int IntTy.i32 deg)
    · simp [u3, u2, u1, Locals.upd]
    · simpa [u3, u2, u1, Locals.upd] using h67
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fle, hdeg]
      rfl
  let u4 := { u3 with locals := u3.locals.upd 73 (.int IntTy.i32 convex) }
  have hgt : StepCall earMemLoopProg u3 (.fbin 73 .gt .f64 71 67) .normal u4 := by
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



theorem ear_mem_decision_general (s : State)
    (raw wind eps blocked deg convex clip : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hro : s.ro = false) :
    (clip = 1 → ∃ sD, RunsCall earMemLoopProg s
      (earCompareInstrs ++ earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4])
      (.jump 3) sD ∧ sD.locals 38 = some (.int IntTy.i32 clip)) ∧
    (clip = 0 → ∃ sD, RunsCall earMemLoopProg s
      (earCompareInstrs ++ earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4])
      (.jump 4) sD ∧ sD.locals 38 = some (.int IntTy.i32 clip)) := by
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s raw wind eps deg convex h65 h66 h67 hdeg hconv hro
  have h68C : sC.locals 68 = some (.int IntTy.i32 blocked) := by
    simpa [hlocC 68 (by decide) (by decide) (by decide) (by decide)] using h68
  have hres := ear_decision_tail sC deg convex blocked clip h72 h73 h68C hblocked hclip
  constructor
  · intro hc1
    obtain ⟨sD, hD, hv, _, _, _⟩ := hres.1 hc1
    exact ⟨sD, RunsCall.append_normal hC hD, hv⟩
  · intro hc0
    obtain ⟨sD, hD, hv, _, _, _⟩ := hres.2 hc0
    exact ⟨sD, RunsCall.append_normal hC hD, hv⟩



/-! Composing the proved orient2d call with the generalized decision: a state
with six p2d coordinates in registers 0..5 can execute the geometry computation
and then the decision block, whose outcome drives the ear loop. -/

theorem ear_geometry_decides (s : State)
    (a0 a1 b0 b1 c0 c1 wind eps blocked deg convex clip : Nat)
    (h0 : s.locals 0 = some (.f64 a0)) (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0)) (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0)) (h5 : s.locals 5 = some (.f64 c1))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM (orient2d a0 a1 b0 b1 c0 c1)) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind (orient2d a0 a1 b0 b1 c0 c1)) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hro : s.ro = false) :
    (clip = 1 → ∃ sF, RunsCall earMemLoopProg s
      ([Instr.call (some 12) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
        Instr.mov 65 12,
        Instr.const 66 (.f64 wind), Instr.const 67 (.f64 eps),
        Instr.const 68 (.int IntTy.i32 blocked)] ++
        earCompareInstrs ++ earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4])
      (.jump 3) sF) ∧
    (clip = 0 → ∃ sF, RunsCall earMemLoopProg s
      ([Instr.call (some 12) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
        Instr.mov 65 12,
        Instr.const 66 (.f64 wind), Instr.const 67 (.f64 eps),
        Instr.const 68 (.int IntTy.i32 blocked)] ++
        earCompareInstrs ++ earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4])
      (.jump 4) sF) := by
  let raw := orient2d a0 a1 b0 b1 c0 c1
  obtain ⟨s1, hcall, hraw, hmem1, hro1⟩ :=
    ear_orient2d_call 12 s a0 a1 b0 b1 c0 c1 h0 h1 h2 h3 h4 h5
  let s2 := { s1 with locals := s1.locals.upd 65 (.f64 raw) }
  have hmov : StepCall earMemLoopProg s1 (.mov 65 12) .normal s2 := by
    apply StepCall.lift
    exact StepF.mov (by simpa [s2, Locals.upd] using hraw)
  let s3 := { s2 with locals := s2.locals.upd 66 (.f64 wind) }
  have hc66 : StepCall earMemLoopProg s2 (.const 66 (.f64 wind)) .normal s3 :=
    StepCall.lift StepF.const
  let s4 := { s3 with locals := s3.locals.upd 67 (.f64 eps) }
  have hc67 : StepCall earMemLoopProg s3 (.const 67 (.f64 eps)) .normal s4 :=
    StepCall.lift StepF.const
  let s5 := { s4 with locals := s4.locals.upd 68 (.int IntTy.i32 blocked) }
  have hc68 : StepCall earMemLoopProg s4 (.const 68 (.int IntTy.i32 blocked)) .normal s5 :=
    StepCall.lift StepF.const
  have h65 : s5.locals 65 = some (.f64 raw) := by simp [s5, s4, s3, s2, Locals.upd]
  have h66 : s5.locals 66 = some (.f64 wind) := by simp [s5, s4, s3, Locals.upd]
  have h67 : s5.locals 67 = some (.f64 eps) := by simp [s5, s4, Locals.upd]
  have h68 : s5.locals 68 = some (.int IntTy.i32 blocked) := by simp [s5, Locals.upd]
  have hro5 : s5.ro = false := by rw [hro1.1]; exact hro
  have hres := ear_mem_decision_general s5 raw wind eps blocked deg convex clip
    h65 h66 h67 h68 hblocked hdeg hconv hclip hro5
  have hpre : RunsCall earMemLoopProg s
      ([Instr.call (some 12) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
        Instr.mov 65 12,
        Instr.const 66 (.f64 wind), Instr.const 67 (.f64 eps),
        Instr.const 68 (.int IntTy.i32 blocked)]) .normal s5 := by
    exact RunsCall.step (by simpa using hcall) (RunsCall.step hmov
      (RunsCall.step hc66 (RunsCall.step hc67 (RunsCall.step hc68 RunsCall.nil))))
  constructor
  · intro hc1
    obtain ⟨sF, hF, _⟩ := hres.1 hc1
    exact ⟨sF, RunsCall.append_normal hpre hF⟩
  · intro hc0
    obtain ⟨sF, hF, _⟩ := hres.2 hc0
    exact ⟨sF, RunsCall.append_normal hpre hF⟩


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

/-! A drop-in replacement for `ear_mem_decision_step` with data-driven inputs.
When the pure clip decision is 1, the whole block dispatches to label 3. -/

theorem ear_mem_decision_step_general (s : State)
    (raw wind eps blocked deg convex clip : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip1 : clip = 1)
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s raw wind eps deg convex h65 h66 h67 hdeg hconv hro
  have h68C : sC.locals 68 = some (.int IntTy.i32 blocked) := by
    simpa [hlocC 68 (by decide) (by decide) (by decide) (by decide)] using h68
  obtain ⟨sD, hD, hv, hlocD, hmemD, hroD⟩ :=
    (ear_decision_tail sC deg convex blocked clip h72 h73 h68C hblocked hclip).1 hclip1
  refine ⟨sD, ?_, hv, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hC hD
  · intro r h38 h70 h71 h72' h73' h74 h75 h76 h77
    exact (hlocD r h38 h74 h75 h76 h77).trans (hlocC r h70 h71 h72' h73')
  · exact hmemD.trans hmemC
  · exact hroD.trans hroC


theorem ear_mem_decision_step_noclip (s : State)
    (raw wind eps blocked deg convex clip : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip0 : clip = 0)
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 4) sD ∧
      sD.locals 38 = some (.int IntTy.i32 clip) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s raw wind eps deg convex h65 h66 h67 hdeg hconv hro
  have h68C : sC.locals 68 = some (.int IntTy.i32 blocked) := by
    simpa [hlocC 68 (by decide) (by decide) (by decide) (by decide)] using h68
  obtain ⟨sD, hD, hv, hlocD, hmemD, hroD⟩ :=
    (ear_decision_tail sC deg convex blocked clip h72 h73 h68C hblocked hclip).2 hclip0
  refine ⟨sD, ?_, hv, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hC hD
  · intro r h38 h70 h71 h72' h73' h74 h75 h76 h77
    exact (hlocD r h38 h74 h75 h76 h77).trans (hlocC r h70 h71 h72' h73')
  · exact hmemD.trans hmemC
  · exact hroD.trans hroC

end Obj.C0
