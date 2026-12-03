import Obj.C0.Gap4ScanWitness
import Obj.C0.PolyTop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Satisfiability witness for `PolyMemCtx` (the hypothesis set of `poly_top_ge5`):
the all-coincident pentagon of `ncsClipCtx` with register 30 = n. -/

def ncsPolyLocals : Locals := fun r =>
  if r = 30 then some (.int IntTy.u32 5) else ncsClipLocals r

def ncsPolyState : State := ⟨ncsPolyLocals, ncsClipMem, false⟩
@[simp] theorem ncsPolyState_locals : ncsPolyState.locals = ncsPolyLocals := rfl
@[simp] theorem ncsPolyState_mem : ncsPolyState.mem = ncsClipMem := rfl

def ncsPolyCtx : PolyMemCtx ncsPolyState 5 where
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
  hO := by simp [ncsPolyState_mem, ncsClipMem, ncsTopMem]
  hK := by simp [ncsPolyState_mem, ncsClipMem, ncsTopMem]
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
  P2 := ncsZeroP2
  h6s := by decide
  hP2s := by simp [ncsPolyState_mem, ncsClipMem]
  hp2idxs := ncs_zero_hp2idx
  hneOP2s := by decide
  hneKP2s := by decide
  hneNP2s := by decide
  hnePP2s := by decide
  hN := by simp [ncsPolyState_mem, ncsClipMem]
  hP := by simp [ncsPolyState_mem, ncsClipMem]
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
  hRXs := by simp [ncsPolyState_mem, ncsClipMem, ncsTopMem]
  hneRO := by decide
  hneRK := by decide
  hneRN := by decide
  hneRP := by decide
  hneRP2 := by decide
  ksC := 2
  hfirstC := by unfold FirstHit; decide
  hbit01 := fun q => Nat.mod_two_eq_zero_or_one _
  hRlen := ncs_hRlen
  hclipC := fun j _ => Or.inl (by
    show fle (dabsM (earRaw ncsZeroP2 0 _ _ _)) (run2dEps ncsZeroP2 0 5) = true
    rw [earRaw_zero, ncs_zero_eps]; decide)
  hwalkC := by decide
  hwalkNC := by decide
  pp := 3
  hppn := by decide
  hcellPp := cell_nxtCell ncsClipP 0 4 (by decide)

/-- `poly_top_ge5` is non-vacuous: it applies to the concrete pentagon. -/
theorem ncs_poly_entry :
    ∃ sF, BlockRunsCall polyTopProg ncsPolyState polyTopFunc 0 (.ret none) sF :=
  let ⟨sF, h, _⟩ := poly_top_ge5 ncsPolyState 5 ncsPolyCtx (by decide)
  ⟨sF, h⟩

end Obj.C0
