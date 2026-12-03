import Obj.C0.Gap4ScanWitness
import Obj.C0.ReflexFillLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # Rotate-then-clip witness

Index-order ring, one reflex vertex at index 0: `v0=(0,0)`, `v1=(2,0)`, `v2=(0,2)`,
`v3=(-2,0)`, `v4=(0,-2)`.  The first corner `(prev,cur,next) = (4,0,1)` is reflex, so the ear
at `cur = 0` is *not* clipped; the loop rotates to `cur = 1` (`prev = 0`), then clips the convex
empty ears `(0,1,2)` and `(0,2,3)`.  `reflex_count = 1`, so the C entry does reach the ear loop. -/

def rotP2 : Block :=
  encodeLE 8 0 ++ encodeLE 8 0 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 0 ++
  encodeLE 8 0 ++ encodeLE 8 4611686018427387904 ++
  encodeLE 8 13835058055282163712 ++ encodeLE 8 0 ++
  encodeLE 8 0 ++ encodeLE 8 13835058055282163712 ++
  List.replicate 16 0

def rotMem : Mem := fun b =>
  if b = 3 then some ncsClipN else
  if b = 4 then some ncsClipP else
  if b = 5 then some rotP2 else ncsTopMem b

def rotState : State := ⟨ncsClipLocals, rotMem, false⟩

@[simp] theorem rotState_locals : rotState.locals = ncsClipLocals := rfl
@[simp] theorem rotState_mem : rotState.mem = rotMem := rfl

theorem rot_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ rotP2.length := by
  intro j hj
  have h : rotP2.length = 96 := by decide
  rw [h]; omega

theorem rot_reflex_count :
    fillCount rotP2 0 5 (run2dWind rotP2 0 5) (run2dEps rotP2 0 5) 5 = 1 := by
  decide +kernel

def rotCtx : Run2dCtxNoClipScan rotState 5 where
  ob := 1
  oo := 0
  kb := 2
  ko := 0
  O := ncrO
  K := ncrK
  flags := 0
  mask := 0
  h0 := by decide
  h1 := by decide
  h2 := by decide
  h12 := by decide
  h15 := by decide
  h31 := by decide
  h32 := by decide
  hO := by simp [rotState_mem, rotMem, ncsTopMem]
  hK := by simp [rotState_mem, rotMem, ncsTopMem]
  hcnt := by unfold ncrK; decide
  hbk := by decide
  hkn := ncr_hkn
  hb0 := ncr_hb0'
  hb1 := ncr_hb1'
  hb2 := ncr_hb2'
  hn3 := by decide
  hn32 := by decide
  hne := by decide
  hro := rfl
  nb := 3
  no := 0
  pb := 4
  po := 0
  N := ncsClipN
  P := ncsClipP
  prev := 4
  d := 1
  h3 := by decide
  h4 := by decide
  h5 := by decide
  h13 := by decide
  h14 := by decide
  h26 := by decide
  h27 := by decide
  h28 := by decide
  h60 := by decide
  h61 := by decide
  h62 := by decide
  h63 := by decide
  h65 := by decide
  h66 := by decide
  h67 := by decide
  h68 := by decide
  p2b := 5
  p2o := 0
  P2 := rotP2
  h6 := by decide
  hP2 := by simp [rotState_mem, rotMem, ncsTopMem]
  hp2idx := rot_hp2idx
  hneOP2 := by decide
  hneKP2 := by decide
  hneNP2 := by decide
  hnePP2 := by decide
  hmpos := by decide
  hN := by simp [rotState_mem, rotMem, ncsTopMem]
  hP := by simp [rotState_mem, rotMem, ncsTopMem]
  hnidx := ncs_clip_hnidx
  hpidx := ncs_clip_hpidx
  hprevn := by decide
  hdn := by decide
  hccn := by decide
  hp_n := by decide
  hpp_n := by decide
  hneON := by decide
  hneOP := by decide
  hneKN := by decide
  hneKP := by decide
  hneNP := by decide
  rb := 6
  ro := 0
  R := ncsR
  h89 := by decide
  hR := by simp [rotState_mem, rotMem, ncsTopMem]
  hneRO := by decide
  hneRK := by decide
  hneRN := by decide
  hneRP := by decide
  hneRP2 := by decide
  ks := 2
  ks2 := 2
  hfirst := by unfold FirstHit; decide
  hfirst2 := by unfold FirstHit; decide
  hbit01 := fun q => Nat.mod_two_eq_zero_or_one _
  hRlen := ncs_hRlen
  hdeg0 := by decide +kernel
  hnc := Or.inl (by decide +kernel)
  hwalk2 := by decide
  hwalkN2 := by decide
  hclipWalk2 := by
    intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · right
      refine ⟨by decide +kernel, ?_⟩
      decide +kernel
    · right
      refine ⟨by decide +kernel, ?_⟩
      decide +kernel


/-- The no-clip/rotate entry applies to this polygon: first ear rotated, then clipped by
convexity. -/
theorem rot_entry :
    ∃ sF b, BlockRunsCall run2dScanProg rotState run2dTopFuncScan 0 (.ret none) sF ∧
      (b = 1 ∨ b = 2) := by
  obtain ⟨sF, b, hrun, _hA, _hB, _hC, hb12, _hE, _hF, _hG, _hH, _hI⟩ :=
    run2d_refines_noclip_reach rotState 5 rotCtx
  exact ⟨sF, b, hrun, hb12⟩

end Obj.C0
