import Obj.C0.Run2dWired
import Obj.C0.Gap4ScanWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Satisfiability witness for `run2d_wired_fast`: the all-coincident pentagon (every
`orient2d` is 0, so no vertex is reflex) enters the wired `run2d` and takes the fan fast
path. -/

theorem wired_hnoRefl :
    ∀ i < 5, fillBit ncsZeroP2 0 5 (run2dWind ncsZeroP2 0 5) (run2dEps ncsZeroP2 0 5) i = 0 := by
  decide +kernel

theorem wired_fast_entry :
    ∃ sF, BlockRunsCall run2dWiredProg ncsClipState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (fanFold ncrO 0 (5 - 2)) ∧ sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  have hR : ∀ q < 5, 0 + (q >>> 3) + 1 ≤ ncsR.length := fun q hq => ncs_hRlen q (by omega)
  have hp2 : ∀ j < 5, 0 + j * 16 + 16 ≤ ncsZeroP2.length := fun j hj => ncs_zero_hp2idx j (by omega)
  exact run2d_wired_fast ncsClipState 5 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK ncsClipN ncsClipP
    ncsZeroP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by simp [ncsClipState_mem, ncsClipMem, ncsTopMem]) (by simp [ncsClipState_mem, ncsClipMem, ncsTopMem])
    (by simp [ncsClipState_mem, ncsClipMem]) (by simp [ncsClipState_mem, ncsClipMem])
    (by simp [ncsClipState_mem, ncsClipMem]) (by simp [ncsClipState_mem, ncsClipMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) (by decide) (by decide) hp2 hR wired_hnoRefl
    (by decide) rfl

end Obj.C0
