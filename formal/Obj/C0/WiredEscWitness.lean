import Obj.C0.Run2dWiredScript2
import Obj.C0.EarTermination
import Obj.C0.PolyTopTotal
import Obj.C0.WiredRotNWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Witness for `run2d_wired_script` with a rotation **after** a clip: script `[clip, rotate, clip]`
on `v0=(0.5,-1)`, `v1=(1,0)`, `v2=(2,-1)`, `v3=(2,2)`, `v4=(0,0)`.
Ear `(4,0,1)` is clipped (convex, empty); the ring is then `1,2,3,4` and the ear `(4,1,2)` is a
reflex corner, so it is rotated past (`prev := 1`); ear `(1,2,3)` is clipped; three vertices remain. -/

def eP2 : Block :=
  encodeLE 8 13839561654909534208 ++ encodeLE 8 4611686018427387904 ++
  encodeLE 8 4616189618054758400 ++ encodeLE 8 13837309855095848960 ++
  encodeLE 8 13835058055282163712 ++ encodeLE 8 0 ++
  encodeLE 8 13837309855095848960 ++ encodeLE 8 4607182418800017408 ++
  encodeLE 8 4616189618054758400 ++ encodeLE 8 4611686018427387904 ++
  List.replicate 16 0

def eMem : Mem := fun b =>
  if b = 3 then some ncsClipN else
  if b = 4 then some ncsClipP else
  if b = 5 then some eP2 else ncsTopMem b

def eState : State := ⟨ncsClipLocals, eMem, false⟩
@[simp] theorem eState_mem : eState.mem = eMem := rfl

theorem e_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ eP2.length := by
  intro j hj
  have h : eP2.length = 96 := by decide
  rw [h]; omega

theorem e_reflex :
    ∃ i < 5, fillBit eP2 0 5 (run2dWind eP2 0 5) (run2dEps eP2 0 5) i = 1 :=
  ⟨1, by decide, by decide +kernel⟩

theorem e_script :
    ScriptOK2 0 0 0 0 (run2dWind eP2 0 5) (run2dEps eP2 0 5) eP2 [true, false, false, false, false, false, false, false, false, false, false, true]
      ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
       fillR ncsR 0 eP2 0 5 (run2dWind eP2 0 5) (run2dEps eP2 0 5) 5, 5 - 1, 0, 5⟩ 0 0 := by
  decide +kernel

theorem wired_escalation_entry :
    ∃ sF, BlockRunsCall run2dWiredProg eState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (scOut 0 0 0 0 0 0 (run2dWind eP2 0 5) (run2dEps eP2 0 5) eP2 [true, false, false, false, false, false, false, false, false, false, false, true]
        ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
         fillR ncsR 0 eP2 0 5 (run2dWind eP2 0 5) (run2dEps eP2 0 5) 5, 5 - 1, 0, 5⟩ 0 ncrO ncrK).1 ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_script2 eState 5 [true, false, false, false, false, false, false, false, false, false, false, true] 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK
    ncsClipN ncsClipP eP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [eState_mem, eMem, ncsTopMem]) (by simp [eState_mem, eMem, ncsTopMem])
    (by simp [eState_mem, eMem]) (by simp [eState_mem, eMem])
    (by simp [eState_mem, eMem]) (by simp [eState_mem, eMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx e_hp2idx ncs_hRlen
    e_reflex (by simp [ScriptWF]) (by decide) e_script (by decide) rfl



theorem e_auto_script :
    runAuto 20 5 0 0 0 0 ncsClipN ncsClipP ncsR eP2 = [true, false, false, false, false, false, false, false, false, false, false, true] := by
  decide +kernel

/-- Same entry theorem, **without** a script hypothesis: the decisions are derived from the state. -/
theorem wired_escalation_auto :
    ∃ sF, BlockRunsCall run2dWiredProg eState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (scOut 0 0 0 0 0 0 (run2dWind eP2 0 5) (run2dEps eP2 0 5) eP2 (runAuto 20 5 0 0 0 0 ncsClipN ncsClipP ncsR eP2)
        ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
         fillR ncsR 0 eP2 0 5 (run2dWind eP2 0 5) (run2dEps eP2 0 5) 5, 5 - 1, 0, 5⟩ 0 ncrO ncrK).1 ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_auto eState 5 20 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK
    ncsClipN ncsClipP eP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [eState_mem, eMem, ncsTopMem]) (by simp [eState_mem, eMem, ncsTopMem])
    (by simp [eState_mem, eMem]) (by simp [eState_mem, eMem])
    (by simp [eState_mem, eMem]) (by simp [eState_mem, eMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx e_hp2idx ncs_hRlen
    e_reflex (by rw [e_auto_script]; simp [ScriptWF]) (by decide) (by decide) rfl


/-- The *total* theorem applies (non-vacuous): no script and no termination hypothesis. -/
theorem wired_escalation_total :
    ∃ sF, BlockRunsCall run2dWiredProg eState run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (scOut 0 0 0 0 0 0 (run2dWind eP2 0 5) (run2dEps eP2 0 5) eP2 (runAuto (earFuel 5) 5 0 0 0 0 ncsClipN ncsClipP ncsR eP2)
        ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
         fillR ncsR 0 eP2 0 5 (run2dWind eP2 0 5) (run2dEps eP2 0 5) 5, 5 - 1, 0, 5⟩ 0 ncrO ncrK).1 ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_total eState 5 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK
    ncsClipN ncsClipP eP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [eState_mem, eMem, ncsTopMem]) (by simp [eState_mem, eMem, ncsTopMem])
    (by simp [eState_mem, eMem]) (by simp [eState_mem, eMem])
    (by simp [eState_mem, eMem]) (by simp [eState_mem, eMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx e_hp2idx ncs_hRlen
    e_reflex (by decide) rfl


def eTop : State := ⟨fun r => if r = 30 then some (.int IntTy.u32 5) else ncsClipLocals r, eMem, false⟩
@[simp] theorem eTop_mem : eTop.mem = eMem := rfl

/-- The re-pointed capstone applies to the same concrete polygon (non-vacuous). -/
theorem poly_top_escalation_total :
    ∃ sF, BlockRunsCall polyTopWProg eTop polyTopWFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (scOut 0 0 0 0 0 0 (run2dWind eP2 0 5) (run2dEps eP2 0 5) eP2
        (runAuto (earFuel 5) 5 0 0 0 0 ncsClipN ncsClipP ncsR eP2)
        ⟨ringFoldN ncsClipN 0 5 5, ringFoldP ncsClipP 0 5 5,
         fillR ncsR 0 eP2 0 5 (run2dWind eP2 0 5) (run2dEps eP2 0 5) 5, 5 - 1, 0, 5⟩ 0 ncrO ncrK).1 ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact poly_top_total_ge5 eTop 5 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK
    ncsClipN ncsClipP eP2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 4 1 (by decide) (by decide) (by decide)
    (by simp [eTop_mem, eMem, ncsTopMem]) (by simp [eTop_mem, eMem, ncsTopMem])
    (by simp [eTop_mem, eMem]) (by simp [eTop_mem, eMem])
    (by simp [eTop_mem, eMem]) (by simp [eTop_mem, eMem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx e_hp2idx ncs_hRlen
    e_reflex (by decide) rfl


end Obj.C0
