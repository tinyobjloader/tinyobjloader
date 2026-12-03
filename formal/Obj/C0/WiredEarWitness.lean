import Obj.C0.Run2dWiredEar
import Obj.C0.Gap4ConvexWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Satisfiability witness for `run2d_wired_ear`: the convex-clip pentagon of
`Gap4ConvexWitness` (one reflex vertex; ears `(4,0,1)`, `(4,1,2)` clipped by convexity),
entered through the wired `run2d` (ring init + reflex fill + count > 0 + ear loop). -/

theorem wired_conv_reflex :
    ∃ i < 5, fillBit convP2 0 5 (run2dWind convP2 0 5) (run2dEps convP2 0 5) i = 1 :=
  ⟨1, by decide, by decide +kernel⟩

theorem wired_conv_clip :
    ∀ j < 5 - 3, ClipCond convP2 0 (5 - 1) j (j + 1) 5 (run2dWind convP2 0 5) (run2dEps convP2 0 5) := by
  intro j hj
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · right
    refine ⟨by decide +kernel, ?_⟩
    decide +kernel
  · right
    refine ⟨by decide +kernel, ?_⟩
    decide +kernel

theorem wired_ear_entry :
    ∃ sF, BlockRunsCall run2dWiredProg convState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (earOutAdv (nxtCell (ringFoldN ncsClipN 0 5 5) 0) ncrO 0 (5 - 1) 5) ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_ear convState 5 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK ncsClipN ncsClipP
    convP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [convState_mem, convMem, ncsTopMem]) (by simp [convState_mem, convMem, ncsTopMem])
    (by simp [convState_mem, convMem]) (by simp [convState_mem, convMem])
    (by simp [convState_mem, convMem]) (by simp [convState_mem, convMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx conv_hp2idx ncs_hRlen
    wired_conv_reflex wired_conv_clip (by decide) rfl

end Obj.C0
