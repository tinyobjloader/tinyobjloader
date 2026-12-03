import Obj.C0.Run2dWiredRot
import Obj.C0.Gap4RotWitness
import Obj.C0.WiredEarWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Satisfiability witness for `run2d_wired_rot`: the reflex-at-0 pentagon of `Gap4RotWitness`
(first ear rotated past, then the fan from vertex 0 clipped by convexity), entered through the
wired `run2d`. -/

theorem wired_rot_reflex :
    ∃ i < 5, fillBit rotP2 0 5 (run2dWind rotP2 0 5) (run2dEps rotP2 0 5) i = 1 :=
  ⟨0, by decide, by decide +kernel⟩

theorem wired_rot_clip :
    ∀ j < 5 - 3, ClipCond rotP2 0 0 (j + 1) (j + 2) 5 (run2dWind rotP2 0 5) (run2dEps rotP2 0 5) := by
  intro j hj
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · right
    refine ⟨by decide +kernel, ?_⟩
    decide +kernel
  · right
    refine ⟨by decide +kernel, ?_⟩
    decide +kernel

theorem wired_rot_entry :
    ∃ sF, BlockRunsCall run2dWiredProg rotState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (earOutNC (nxtCell (ringFoldN ncsClipN 0 5 5) 0)
        (nxtCell (ringFoldP ncsClipP 0 5 5) 0 1) ncrO 0 1 5) ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_rot rotState 5 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK ncsClipN ncsClipP
    rotP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [rotState_mem, rotMem, ncsTopMem]) (by simp [rotState_mem, rotMem, ncsTopMem])
    (by simp [rotState_mem, rotMem]) (by simp [rotState_mem, rotMem])
    (by simp [rotState_mem, rotMem]) (by simp [rotState_mem, rotMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx rot_hp2idx ncs_hRlen
    wired_rot_reflex (by decide +kernel) (Or.inl (by decide +kernel)) wired_rot_clip
    (by decide) rfl

end Obj.C0
