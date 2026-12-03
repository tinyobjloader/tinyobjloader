import Obj.C0.Run2dWiredRotN
import Obj.C0.Gap4RotWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Witness for `run2d_wired_rotN` with two rotations: `v0=(1,-1)`, `v1=(0,0)`, `v2=(2,0)`,
`v3=(2,2)`, `v4=(0,2)`.  Corners `(4,0,1)` and `(0,1,2)` are reflex, so the ears at `cur = 0`
and `cur = 1` are rotated past; then ears `(1,2,3)`, `(1,3,4)` are clipped by convexity. -/

def r2P2 : Block :=
  encodeLE 8 4607182418800017408 ++ encodeLE 8 13830554455654793216 ++
  encodeLE 8 0 ++ encodeLE 8 0 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 0 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 4611686018427387904 ++
  encodeLE 8 0 ++ encodeLE 8 4611686018427387904 ++
  List.replicate 16 0

def r2Mem : Mem := fun b =>
  if b = 3 then some ncsClipN else
  if b = 4 then some ncsClipP else
  if b = 5 then some r2P2 else ncsTopMem b

def r2State : State := ⟨ncsClipLocals, r2Mem, false⟩
@[simp] theorem r2State_mem : r2State.mem = r2Mem := rfl

theorem r2_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ r2P2.length := by
  intro j hj
  have h : r2P2.length = 96 := by decide
  rw [h]; omega

theorem r2_reflex :
    ∃ i < 5, fillBit r2P2 0 5 (run2dWind r2P2 0 5) (run2dEps r2P2 0 5) i = 1 :=
  ⟨0, by decide, by decide +kernel⟩

theorem r2_seq :
    RotSeq (ringFoldN ncsClipN 0 5 5) (ringFoldP ncsClipP 0 5 5)
      (fillR ncsR 0 r2P2 0 5 (run2dWind r2P2 0 5) (run2dEps r2P2 0 5) 5) r2P2 0 0 0 0 5
      (run2dWind r2P2 0 5) (run2dEps r2P2 0 5) (5 - 3) (1 + 1) (5 - 1) 0 := by
  simp only [RotSeq]
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    Or.inl (by decide +kernel), by decide, by decide, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, Or.inl (by decide +kernel), trivial⟩
  · unfold FirstHit; decide +kernel
  · unfold FirstHit; decide +kernel

theorem r2_clip :
    ∀ j < 5 - 3, ClipCond r2P2 0 1 ((1 + 1 + j) % 5) ((1 + 1 + j + 1) % 5) 5
      (run2dWind r2P2 0 5) (run2dEps r2P2 0 5) := by
  intro j hj
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · right
    refine ⟨by decide +kernel, ?_⟩
    decide +kernel
  · right
    refine ⟨by decide +kernel, ?_⟩
    decide +kernel

theorem wired_rotN_entry :
    ∃ sF, BlockRunsCall run2dWiredProg r2State run2dWiredFunc 0 (.ret none) sF ∧
      sF.mem 1 = some (earOutRN (nxtCell (ringFoldN ncsClipN 0 5 5) 0) 1 (1 + 1) ncrO 0 5) ∧
      sF.mem 2 = some (kFold ncrK 0 (5 - 2)) := by
  exact run2d_wired_rotN r2State 5 1 1 0 2 0 3 0 4 0 5 0 6 0 0 0 ncrO ncrK ncsClipN ncsClipP
    r2P2 ncsR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [r2State_mem, r2Mem, ncsTopMem]) (by simp [r2State_mem, r2Mem, ncsTopMem])
    (by simp [r2State_mem, r2Mem]) (by simp [r2State_mem, r2Mem])
    (by simp [r2State_mem, r2Mem]) (by simp [r2State_mem, r2Mem, ncsTopMem])
    (by decide) ncsClipCtx.hcnt ncsClipCtx.hbk ncsClipCtx.hkn ncsClipCtx.hb0 ncsClipCtx.hb1
    ncsClipCtx.hb2 (by decide) (by decide) ncs_clip_hnidx ncs_clip_hpidx r2_hp2idx ncs_hRlen
    r2_reflex (by decide) r2_seq r2_clip (by decide) rfl

end Obj.C0
