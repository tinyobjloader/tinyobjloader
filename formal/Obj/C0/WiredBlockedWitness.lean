import Obj.C0.Run2dWiredScript2
import Obj.C0.EarScriptAuto
import Obj.C0.WiredRotNWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Witness for `run2d_wired_script` with a rotation **after** a clip: script `[clip, rotate, clip]`
on `v0=(0.5,-1)`, `v1=(1,0)`, `v2=(2,-1)`, `v3=(2,2)`, `v4=(0,0)`.
Ear `(4,0,1)` is clipped (convex, empty); the ring is then `1,2,3,4` and the ear `(4,1,2)` is a
reflex corner, so it is rotated past (`prev := 1`); ear `(1,2,3)` is clipped; three vertices remain. -/

def bP2 : Block :=
  encodeLE 8 4607182418800017408 ++ encodeLE 8 13839561654909534208 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 13835058055282163712 ++
  encodeLE 8 13839561654909534208 ++ encodeLE 8 4607182418800017408 ++
  encodeLE 8 4613937818241073152 ++ encodeLE 8 4607182418800017408 ++
  encodeLE 8 4607182418800017408 ++ encodeLE 8 0 ++
  List.replicate 16 0

def bMem : Mem := fun b =>
  if b = 3 then some ncsClipN else
  if b = 4 then some ncsClipP else
  if b = 5 then some bP2 else ncsTopMem b

def bState : State := ⟨ncsClipLocals, bMem, false⟩
@[simp] theorem bState_mem : bState.mem = bMem := rfl

theorem b_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ bP2.length := by
  intro j hj
  have h : bP2.length = 96 := by decide
  rw [h]; omega

theorem b_reflex :
    ∃ i < 5, fillBit bP2 0 5 (run2dWind bP2 0 5) (run2dEps bP2 0 5) i = 1 :=
  ⟨1, by decide, by decide +kernel⟩

theorem b_script :
    ScriptOK2 0 0 0 0 (run2dWind bP2 0 5) (run2dEps bP2 0 5) bP2 [false, false, false, true, true]
      ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
       fillR ncsR 0 bP2 0 5 (run2dWind bP2 0 5) (run2dEps bP2 0 5) 5, 5 - 1, 0, 5⟩ 0 0 := by
  decide +kernel

/-- The third ear is *convex but blocked* by a reflex vertex (a rotation that is not a reflex corner). -/
theorem b_blocked_ear :
    let σ := dsRot 0 0 (dsRot 0 0 ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
       fillR ncsR 0 bP2 0 5 (run2dWind bP2 0 5) (run2dEps bP2 0 5) 5, 5 - 1, 0, 5⟩)
    fgt' (fmulBits (run2dWind bP2 0 5) (dsRaw 0 0 bP2 σ)) (run2dEps bP2 0 5) = true ∧
      dsBlocked 0 0 0 (run2dWind bP2 0 5) (run2dEps bP2 0 5) bP2 σ = 1 := by
  decide +kernel

theorem wired_blocked_entry :
    ∃ sF, BlockRunsCall run2dWiredProg bState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (scOut 0 0 0 0 0 0 (run2dWind bP2 0 5) (run2dEps bP2 0 5) bP2 [false, false, false, true, true]
        ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
         fillR ncsR 0 bP2 0 5 (run2dWind bP2 0 5) (run2dEps bP2 0 5) 5, 5 - 1, 0, 5⟩ 0 ncrO ncrK).1 ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_script2 bState 5 [false, false, false, true, true] 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK
    ncsClipN ncsClipP bP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [bState_mem, bMem, ncsTopMem]) (by simp [bState_mem, bMem, ncsTopMem])
    (by simp [bState_mem, bMem]) (by simp [bState_mem, bMem])
    (by simp [bState_mem, bMem]) (by simp [bState_mem, bMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx b_hp2idx ncs_hRlen
    b_reflex (by simp [ScriptWF]) (by decide) b_script (by decide) rfl



theorem b_auto_script :
    runAuto 20 5 0 0 0 0 ncsClipN ncsClipP ncsR bP2 = [false, false, false, true, true] := by
  decide +kernel

/-- Same entry theorem, **without** a script hypothesis: the decisions are derived from the state. -/
theorem wired_blocked_auto :
    ∃ sF, BlockRunsCall run2dWiredProg bState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (scOut 0 0 0 0 0 0 (run2dWind bP2 0 5) (run2dEps bP2 0 5) bP2 (runAuto 20 5 0 0 0 0 ncsClipN ncsClipP ncsR bP2)
        ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
         fillR ncsR 0 bP2 0 5 (run2dWind bP2 0 5) (run2dEps bP2 0 5) 5, 5 - 1, 0, 5⟩ 0 ncrO ncrK).1 ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_auto bState 5 20 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK
    ncsClipN ncsClipP bP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [bState_mem, bMem, ncsTopMem]) (by simp [bState_mem, bMem, ncsTopMem])
    (by simp [bState_mem, bMem]) (by simp [bState_mem, bMem])
    (by simp [bState_mem, bMem]) (by simp [bState_mem, bMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx b_hp2idx ncs_hRlen
    b_reflex (by rw [b_auto_script]; simp [ScriptWF]) (by decide) (by decide) rfl


end Obj.C0
