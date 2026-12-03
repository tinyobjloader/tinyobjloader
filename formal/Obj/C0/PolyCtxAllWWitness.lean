import Obj.C0.PolyTopWAll
import Obj.C0.PolyCtxAllWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Satisfiability witness for `PolyCtxAllW` (the hypothesis set of the unified
`poly_top_total`).  The n >= 5 branch needs a projected polygon with at least
one reflex vertex (`c5reflex`), which the all-zero pentagon of
`PolyMemCtxWitness` does not have.  We use the concave pentagon
`(0,2),(4,2),(4,4),(2,0),(0,4)` (vertex 3 reflex), whose first two ring clips
are genuine ears. -/

def cwP2 : Block :=
  [0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x40,
   0x00,0x00,0x00,0x00,0x00,0x00,0x10,0x40,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x40,
   0x00,0x00,0x00,0x00,0x00,0x00,0x10,0x40,0x00,0x00,0x00,0x00,0x00,0x00,0x10,0x40,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x40,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x10,0x40,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00]

theorem cwP2_hp2 : ∀ j < 5, 0 + j * 16 + 16 ≤ cwP2.length := by
  intro j hj
  have h : cwP2.length = 96 := by rfl
  omega

theorem cw_wind : run2dWind cwP2 0 5 = 4607182418800017408 := by decide +kernel
theorem cw_eps : run2dEps cwP2 0 5 = 4490420932139472533 := by decide +kernel

/-- Vertex 3 of the concave pentagon is reflex. -/
theorem cw_orient3 :
    orient2d (pf64d cwP2 0 32) (pf64d cwP2 0 40) (pf64d cwP2 0 48) (pf64d cwP2 0 56)
      (pf64d cwP2 0 64) (pf64d cwP2 0 72) = 13848568854164275200 := by decide +kernel

theorem cw_hreflex_3 :
    reflexBitOf 4607182418800017408 4490420932139472533 13848568854164275200 = 1 := by
  decide +kernel

theorem cw_hreflex :
    ∃ i < 5, reflexBitOf (run2dWind cwP2 0 5) (run2dEps cwP2 0 5)
      (orient2d (pf64d cwP2 0 (((i + 5 - 1) % 5) * 16)) (pf64d cwP2 0 (((i + 5 - 1) % 5) * 16 + 8))
        (pf64d cwP2 0 (i * 16)) (pf64d cwP2 0 (i * 16 + 8))
        (pf64d cwP2 0 (((i + 1) % 5) * 16)) (pf64d cwP2 0 (((i + 1) % 5) * 16 + 8))) = 1 := by
  refine ⟨3, by decide, ?_⟩
  show reflexBitOf (run2dWind cwP2 0 5) (run2dEps cwP2 0 5)
    (orient2d (pf64d cwP2 0 32) (pf64d cwP2 0 40) (pf64d cwP2 0 48) (pf64d cwP2 0 56)
      (pf64d cwP2 0 64) (pf64d cwP2 0 72)) = 1
  rw [cw_wind, cw_eps, cw_orient3, cw_hreflex_3]

def cwLocals : Locals := fun r =>
  if r = 30 then some (.int IntTy.u32 5) else ncsClipLocals r

def cwMem : Mem := fun b =>
  if b = 5 then some cwP2 else ncsClipMem b

def cwState : State := ⟨cwLocals, cwMem, false⟩
@[simp] theorem cwState_mem : cwState.mem = cwMem := rfl

/-- The `PolyMemCtx` for the concave pentagon, sharing structure with `ncsPolyCtx`
but with `P2 := cwP2`.  Only the fields that read `P2` differ. -/
def cwPolyCtx : PolyMemCtx cwState 5 where
  h30 := by decide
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
  hO := by simp [cwState_mem, cwMem, ncsClipMem, ncsTopMem]
  hK := by simp [cwState_mem, cwMem, ncsClipMem, ncsTopMem]
  hcnt := by unfold ncrK; decide
  hbk := by decide
  hkn := ncr_hkn
  hb0 := ncr_hb0'
  hb1 := ncr_hb1'
  hb2 := ncr_hb2'
  hn32 := by decide
  hn31 := by decide
  hflags := by decide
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
  h3s := by decide
  h4s := by decide
  h5s := by decide
  h13s := by decide
  h14s := by decide
  h26s := by decide
  h27s := by decide
  h28s := by decide
  h60s := by decide
  h61s := by decide
  h62s := by decide
  h63s := by decide
  h65s := by decide
  h66s := by decide
  h67s := by decide
  h68s := by decide
  p2b := 5
  p2o := 0
  P2 := cwP2
  h6s := by decide
  hP2s := by simp [cwState_mem, cwMem]
  hp2idxs := cwP2_hp2
  hneOP2s := by decide
  hneKP2s := by decide
  hneNP2s := by decide
  hnePP2s := by decide
  hN := by simp [cwState_mem, cwMem, ncsClipMem]
  hP := by simp [cwState_mem, cwMem, ncsClipMem]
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
  rxb := 6
  rxo := 0
  RX := ncsR
  h89s := by decide
  hRXs := by simp [cwState_mem, cwMem, ncsClipMem, ncsTopMem]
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
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · right
      refine ⟨by decide +kernel, ?_⟩
      intro q hq hq4
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide +kernel
    · right
      refine ⟨by decide +kernel, ?_⟩
      intro q hq hq4
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide +kernel
  hwalkC := by decide
  hwalkNC := by decide
  pp := 3
  hppn := by decide
  hcellPp := cell_nxtCell ncsClipP 0 4 (by decide)

def cwCtxAll : PolyCtxAll cwState 5 where
  c0 := fun h => absurd h (by decide)
  c3 := fun h => absurd h (by decide)
  c4 := fun h => absurd h (by decide)
  c5 := fun _ => cwPolyCtx

def cwCtxAllW : PolyCtxAllW cwState 5 where
  toPolyCtxAll := cwCtxAll
  c5reflex := fun _ => cw_hreflex

/-- The unified capstone `poly_top_total` is non-vacuous: it applies to the
concave pentagon. -/
theorem cw_poly_top_total_entry :
    ∃ sF, BlockRunsCall polyTopWProgAll cwState polyTopWFuncAll 0 (.ret none) sF :=
  let ⟨sF, h, _, _⟩ := (poly_top_total cwState 5 cwCtxAllW).2.2.2 (by decide)
  ⟨sF, h⟩

end Obj.C0
