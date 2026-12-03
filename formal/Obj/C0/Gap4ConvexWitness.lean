import Obj.C0.Gap4ScanWitness
import Obj.C0.ReflexFillLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # Clip-by-convexity witness

Index-order ring `0 → 1 → 2 → 3 → 4 → 0` (as built by the C ring initialisation), `prev = 4`,
apex `v4 = (0,0)`, `v0 = (2,-2)`, `v1 = (1,0)` (the only reflex vertex), `v2 = (2,2)`, `v3 = (0,2)`.
The ears `(4,0,1)` and `(4,1,2)` are non-degenerate convex corners with no vertex inside, so
they are clipped *by convexity* (not by degeneracy): `ClipCond` holds via its second disjunct.
Here `reflex_count = 1`, so the real C entry reaches the ear loop on this polygon. -/

def convP2 : Block :=
  encodeLE 8 4611686018427387904 ++ encodeLE 8 13835058055282163712 ++
  encodeLE 8 4607182418800017408 ++ encodeLE 8 0 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 4611686018427387904 ++
  encodeLE 8 0 ++ encodeLE 8 4611686018427387904 ++
  encodeLE 8 0 ++ encodeLE 8 0 ++
  List.replicate 16 0

def convMem : Mem := fun b =>
  if b = 3 then some ncsClipN else
  if b = 4 then some ncsClipP else
  if b = 5 then some convP2 else ncsTopMem b

def convState : State := ⟨ncsClipLocals, convMem, false⟩

@[simp] theorem convState_locals : convState.locals = ncsClipLocals := rfl
@[simp] theorem convState_mem : convState.mem = convMem := rfl

theorem conv_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ convP2.length := by
  intro j hj
  have h : convP2.length = 96 := by decide
  rw [h]; omega

def convCtx : Run2dCtx convState 5 where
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
  hO := by simp [convState_mem, convMem, ncsTopMem]
  hK := by simp [convState_mem, convMem, ncsTopMem]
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
  cc := 2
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
  P2 := convP2
  h6 := by decide
  hP2 := by simp [convState_mem, convMem]
  hp2idx := conv_hp2idx
  hneOP2 := by decide
  hneKP2 := by decide
  hneNP2 := by decide
  hnePP2 := by decide
  hN := by simp [convState_mem, convMem]
  hP := by simp [convState_mem, convMem]
  hcellA0 := cell_nxtCell ncsClipN 0 0 (by decide)
  hcellB0 := cell_nxtCell ncsClipN 0 1 (by decide)
  hnidx := ncs_clip_hnidx
  hpidx := ncs_clip_hpidx
  hprevn := by decide
  hdn := by decide
  hccn := by decide
  hposA := by decide
  hposB := by decide
  hneON := by decide
  hneOP := by decide
  hneKN := by decide
  hneKP := by decide
  hneNP := by decide

def convInv : Run2dScanInv convState 5 convCtx where
  rb := 6
  ro := 0
  R := ncsR
  h89 := by decide
  hR := by simp [convState_mem, convMem, ncsTopMem]
  hneRO := by decide
  hneRK := by decide
  hneRN := by decide
  hneRP := by decide
  hneRP2 := by decide
  ksC := 2
  hfirstC := by unfold FirstHit; decide
  hbit01 := fun q => Nat.mod_two_eq_zero_or_one _
  hRlen := ncs_hRlen
  hclipC := by
    intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · right
      refine ⟨by decide +kernel, ?_⟩
      decide +kernel
    · right
      refine ⟨by decide +kernel, ?_⟩
      decide +kernel
  hwalkC := by decide
  hwalkNC := by decide
  pp := 3
  hppn := by decide
  hcellPp := cell_nxtCell ncsClipP 0 4 (by decide)


/-- Vertex 1 is the (single) reflex vertex, so the C entry's `reflex_count` is positive and
it does take the ear loop on this polygon (not the fan fast path). -/
theorem conv_reflex_count :
    fillCount convP2 0 5 (run2dWind convP2 0 5) (run2dEps convP2 0 5) 5 = 1 := by
  decide +kernel

/-- The scan-enabled `run2d_refines` (= `run2d_refines_reach`) applies to this polygon, which is
clipped by convexity. -/
theorem conv_clip_entry :
    ∃ sF b, BlockRunsCall run2dScanProg convState run2dTopFuncScan 0 (.ret none) sF ∧
      (b = 1 ∨ b = 2) := by
  obtain ⟨sF, b, hrun, _hA, _hB, _hC, hb12, _hE, _hF, _hG, _hH, _hI⟩ :=
    run2d_refines_reach convState 5 convCtx convInv
  exact ⟨sF, b, hrun, hb12⟩

end Obj.C0
