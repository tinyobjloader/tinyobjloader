import Obj.C0.Run2dWiredScript
import Obj.C0.WiredRotNWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Witness for `run2d_wired_script` with a rotation **after** a clip: script `[clip, rotate, clip]`
on `v0=(0.5,-1)`, `v1=(1,0)`, `v2=(2,-1)`, `v3=(2,2)`, `v4=(0,0)`.
Ear `(4,0,1)` is clipped (convex, empty); the ring is then `1,2,3,4` and the ear `(4,1,2)` is a
reflex corner, so it is rotated past (`prev := 1`); ear `(1,2,3)` is clipped; three vertices remain. -/

def sP2 : Block :=
  encodeLE 8 4602678819172646912 ++ encodeLE 8 13830554455654793216 ++
  encodeLE 8 4607182418800017408 ++ encodeLE 8 0 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 13830554455654793216 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 4611686018427387904 ++
  encodeLE 8 0 ++ encodeLE 8 0 ++
  List.replicate 16 0

def sMem : Mem := fun b =>
  if b = 3 then some ncsClipN else
  if b = 4 then some ncsClipP else
  if b = 5 then some sP2 else ncsTopMem b

def sState : State := ⟨ncsClipLocals, sMem, false⟩
@[simp] theorem sState_mem : sState.mem = sMem := rfl

theorem s_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ sP2.length := by
  intro j hj
  have h : sP2.length = 96 := by decide
  rw [h]; omega

theorem s_reflex :
    ∃ i < 5, fillBit sP2 0 5 (run2dWind sP2 0 5) (run2dEps sP2 0 5) i = 1 :=
  ⟨1, by decide, by decide +kernel⟩

theorem s_script :
    ScriptOK 0 0 0 0 (run2dWind sP2 0 5) (run2dEps sP2 0 5) sP2 [true, false, true]
      ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
       fillR ncsR 0 sP2 0 5 (run2dWind sP2 0 5) (run2dEps sP2 0 5) 5, 5 - 1, 0, 5⟩ := by
  simp only [ScriptOK, RotCondDS]
  decide +kernel

theorem wired_script_entry :
    ∃ sF, BlockRunsCall run2dWiredProg sState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (scOut 0 0 0 0 0 0 (run2dWind sP2 0 5) (run2dEps sP2 0 5) sP2 [true, false, true]
        ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
         fillR ncsR 0 sP2 0 5 (run2dWind sP2 0 5) (run2dEps sP2 0 5) 5, 5 - 1, 0, 5⟩ 0 ncrO ncrK).1 ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_script sState 5 [true, false, true] 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK
    ncsClipN ncsClipP sP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sState_mem, sMem, ncsTopMem]) (by simp [sState_mem, sMem, ncsTopMem])
    (by simp [sState_mem, sMem]) (by simp [sState_mem, sMem])
    (by simp [sState_mem, sMem]) (by simp [sState_mem, sMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx s_hp2idx ncs_hRlen
    s_reflex (by simp [ScriptWF]) (by decide) (by simp [GuardWF]) s_script (by decide) rfl

end Obj.C0
