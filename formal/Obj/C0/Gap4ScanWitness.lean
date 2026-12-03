import Obj.C0.Run2dNoClipScan
import Obj.C0.Gap4NoClip

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

def ncrO : Block := List.replicate 4000 0
def ncrK : Block := encodeLE 4 0 ++ List.replicate 100 0

theorem ncrO_length : ncrO.length = 4000 := by unfold ncrO; rw [List.length_replicate]

theorem ncr_hkn : ∀ j ≤ 5, emitKN j = j + 1 := by
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem ncr_hb0_le5 : ∀ j ≤ 5, 0 + emitI j * 4 + 4 ≤ ncrO.length := by
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [ncrO_length]) <;> decide
theorem ncr_hb1_le5 : ∀ j ≤ 5, 0 + emitI1 j * 4 + 4 ≤ ncrO.length := by
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [ncrO_length]) <;> decide
theorem ncr_hb2_le5 : ∀ j ≤ 5, 0 + emitI2 j * 4 + 4 ≤ ncrO.length := by
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [ncrO_length]) <;> decide

theorem ncr_hb0' : ∀ j ≤ 5 - 3, 0 + emitI j * 4 + 4 ≤ ncrO.length :=
  fun j hj => ncr_hb0_le5 j (by omega)
theorem ncr_hb1' : ∀ j ≤ 5 - 3, 0 + emitI1 j * 4 + 4 ≤ ncrO.length :=
  fun j hj => ncr_hb1_le5 j (by omega)
theorem ncr_hb2' : ∀ j ≤ 5 - 3, 0 + emitI2 j * 4 + 4 ≤ ncrO.length :=
  fun j hj => ncr_hb2_le5 j (by omega)

/-- Tightness: an output buffer of exactly `3 * (n - 2) = 9` words (the C contract
`out_cap >= 3 (n - 2)`; triangle `t` at words `3t..3t+2`, `0 <= t <= n-3`) satisfies the emit-index
hypotheses for `n = 5`. -/
theorem ncr_tight_hb :
    (∀ j ≤ 5 - 3, 0 + emitI j * 4 + 4 ≤ (List.replicate 36 (0 : UInt8)).length) ∧
    (∀ j ≤ 5 - 3, 0 + emitI1 j * 4 + 4 ≤ (List.replicate 36 (0 : UInt8)).length) ∧
    (∀ j ≤ 5 - 3, 0 + emitI2 j * 4 + 4 ≤ (List.replicate 36 (0 : UInt8)).length) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro j hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide


/-- C-faithfulness of the fan emission: for `n = 5`, `tobj_tess_fan` writes triangles
`(0,1,2), (0,2,3), (0,3,4)` at words `0..8` (counter starting at 0), exactly what `fanFold` produces
on a 9-word buffer, with the counter cell ending at `n - 2 = 3`. -/
theorem fanFold_c_faithful :
    fanFold (List.replicate 36 (0 : UInt8)) 0 3 =
      encodeLE 4 0 ++ encodeLE 4 1 ++ encodeLE 4 2 ++ encodeLE 4 0 ++ encodeLE 4 2 ++
      encodeLE 4 3 ++ encodeLE 4 0 ++ encodeLE 4 3 ++ encodeLE 4 4 := by
  decide

theorem kFold_c_faithful :
    List.take 4 (List.drop 0 (kFold ncrK 0 3)) = encodeLE 4 3 := by
  decide

/-- p2d block in the C layout (`double p2d[2n]`): point `q` has `x` at byte `16 q` and `y` at
`16 q + 8`.  Points: v0=(0,0), v1=(3,0), v2=(0,1), v3=(1,0), v4=(2,0) (+ one padding point). -/
def ncsP2 : Block :=
  encodeLE 8 0 ++ encodeLE 8 0 ++
  encodeLE 8 13837309855095848960 ++ encodeLE 8 0 ++
  encodeLE 8 0 ++ encodeLE 8 4607182418800017408 ++
  encodeLE 8 4607182418800017408 ++ encodeLE 8 0 ++
  encodeLE 8 4611686018427387904 ++ encodeLE 8 0 ++
  List.replicate 16 0

/-- The only non-degenerate corner: `(2, 0, 3)` has `orient2d = 1.0`. -/
def ncsRaw : Nat := 4607182418800017408

/-! Concrete C-entry witness on the **scan path**: `n = 5`, ear branch, first corner
`(prev, cur, next) = (2, 0, 3)` is non-degenerate (so no clip), then the ring is clipped
with the scan-enabled advancing fold.  Ring `0 → 3 → 4 → 1 → 2 → 0`.  Its role is also to
witness that the scan-path hypothesis set is satisfiable (the previous `∀ q, Cell …`
hypotheses were not). -/

/-- `nxt`: N[0]=3, N[1]=2, N[2]=0, N[3]=4, N[4]=1 (+ one padding word for index 5). -/
def ncsN : Block :=
  encodeLE 4 3 ++ encodeLE 4 2 ++ encodeLE 4 0 ++ encodeLE 4 4 ++ encodeLE 4 1 ++ encodeLE 4 0
/-- `prv`: P[0]=2, P[1]=4, P[2]=1, P[3]=0, P[4]=3 (+ padding). -/
def ncsP : Block :=
  encodeLE 4 2 ++ encodeLE 4 4 ++ encodeLE 4 1 ++ encodeLE 4 0 ++ encodeLE 4 3 ++ encodeLE 4 0
/-- Reflex flags: all clear. -/
def ncsR : Block := List.replicate 8 0

def ncsTopLocals : Locals := fun r =>
  if r = 0 then some (.ptr 1 0) else
  if r = 1 then some (.ptr 2 0) else
  if r = 2 then some (.int IntTy.u32 5) else
  if r = 3 then some (.int IntTy.u32 0) else
  if r = 4 then some (.ptr 3 0) else
  if r = 5 then some (.ptr 4 0) else
  if r = 6 then some (.ptr 5 0) else
  if r = 12 then some (.int IntTy.u32 5) else
  if r = 13 then some (.int IntTy.u32 0) else
  if r = 14 then some (.int IntTy.u32 0) else
  if r = 15 then some (.int IntTy.u32 0) else
  if r = 26 then some (.int IntTy.u32 2) else
  if r = 27 then some (.int IntTy.u32 0) else
  if r = 28 then some (.int IntTy.u32 3) else
  if r = 30 then some (.int IntTy.u32 5) else
  if r = 31 then some (.int IntTy.u32 0) else
  if r = 32 then some (.int IntTy.u32 0) else
  if r = 60 then some (.int IntTy.u32 0) else
  if r = 61 then some (.int IntTy.u32 0) else
  if r = 62 then some (.int IntTy.u32 0) else
  if r = 63 then some (.int IntTy.u32 0) else
  if r = 65 then some (.f64 0) else
  if r = 66 then some (.f64 0) else
  if r = 67 then some (.f64 0) else
  if r = 68 then some (.int IntTy.i32 0) else
  if r = 89 then some (.ptr 6 0) else none

def ncsTopMem : Mem := fun b =>
  if b = 1 then some ncrO else
  if b = 2 then some ncrK else
  if b = 3 then some ncsN else
  if b = 4 then some ncsP else
  if b = 5 then some ncsP2 else
  if b = 6 then some ncsR else none

def ncsTopState : State := ⟨ncsTopLocals, ncsTopMem, false⟩

@[simp] theorem ncsTopState_locals : ncsTopState.locals = ncsTopLocals := rfl
@[simp] theorem ncsTopState_mem : ncsTopState.mem = ncsTopMem := rfl

theorem ncs_hnidx : ∀ j < 5, 0 + j * 4 + 4 ≤ ncsN.length := by
  intro j hj
  have h : ncsN.length = 24 := by decide
  rw [h]; omega
theorem ncs_hpidx : ∀ j < 5, 0 + j * 4 + 4 ≤ ncsP.length := by
  intro j hj
  have h : ncsP.length = 24 := by decide
  rw [h]; omega
theorem ncs_hRlen : ∀ q < 5, 0 + (q >>> 3) + 1 ≤ ncsR.length := by
  intro q hq
  have h : q >>> 3 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hl : ncsR.length = 8 := by decide
  rw [h, hl]; omega

theorem ncs_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ ncsP2.length := by
  intro j hj
  have h : ncsP2.length = 96 := by decide
  rw [h]; omega
theorem ncs_raw_first : earRaw ncsP2 0 2 0 3 = ncsRaw := by decide
theorem ncs_wind : run2dWind ncsP2 0 5 = negOneBits := by decide +kernel
theorem ncs_eps : run2dEps ncsP2 0 5 = 4486521795421909352 := by decide +kernel
theorem ncs_first_not_degenerate : ¬ fle (dabsM ncsRaw) 4486521795421909352 := by decide
theorem ncs_first_not_convex :
    ¬ fgt' (fmulBits negOneBits ncsRaw) 4486521795421909352 := by decide
theorem ncs_raw_a : earRaw ncsP2 0 0 3 4 = 0 := by decide
theorem ncs_raw_b : earRaw ncsP2 0 0 4 1 = 0 := by decide

def ncsCtx : Run2dCtxNoClipScan ncsTopState 5 where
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
  hO := by simp [ncsTopState_mem, ncsTopMem]
  hK := by simp [ncsTopState_mem, ncsTopMem]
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
  N := ncsN
  P := ncsP
  prev := 2
  d := 3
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
  P2 := ncsP2
  h6 := by decide
  hP2 := by simp [ncsTopState_mem, ncsTopMem]
  hp2idx := ncs_hp2idx
  hneOP2 := by decide
  hneKP2 := by decide
  hneNP2 := by decide
  hnePP2 := by decide
  hmpos := by decide
  hN := by simp [ncsTopState_mem, ncsTopMem]
  hP := by simp [ncsTopState_mem, ncsTopMem]
  hnidx := ncs_hnidx
  hpidx := ncs_hpidx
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
  hR := by simp [ncsTopState_mem, ncsTopMem]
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
  hdeg0 := by rw [ncs_raw_first, ncs_eps]; simpa using ncs_first_not_degenerate
  hnc := Or.inl (by rw [ncs_raw_first, ncs_eps, ncs_wind]; simpa using ncs_first_not_convex)
  hwalk2 := by decide
  hwalkN2 := by decide
  hclipWalk2 := by
    intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · left
      show fle (dabsM (earRaw ncsP2 0 0 3 4)) (run2dEps ncsP2 0 5) = true
      rw [ncs_raw_a, ncs_eps]; decide
    · left
      show fle (dabsM (earRaw ncsP2 0 0 4 1)) (run2dEps ncsP2 0 5) = true
      rw [ncs_raw_b, ncs_eps]; decide

/-- The scan-path no-clip witness executes: the entry state runs the public scan-enabled
`run2dTopFuncScan` to completion on one of the two branches. -/
theorem ncs_c_entry :
    ∃ sF b, BlockRunsCall run2dScanProg ncsTopState run2dTopFuncScan 0 (.ret none) sF ∧
      (b = 1 ∨ b = 2) := by
  obtain ⟨sF, b, hrun, _hA, _hB, _hC, hb12, _hE, _hF, _hG, _hH, _hI⟩ :=
    run2d_refines_noclip_reach ncsTopState 5 ncsCtx
  exact ⟨sF, b, hrun, hb12⟩


/-! ### Second witness: the all-degenerate clip-only ring (public `run2d_refines`)

Ring `0 → 1 → 2 → 3 → 4 → 0`, `prev = 4`, `d = 1`, all points coincident (every
`orient2d` is zero), so every ear clips.  This instantiates `Run2dCtx` and
`Run2dScanInv` and hence the public `run2d_refines`. -/

def ncsZeroP2 : Block := List.replicate 96 0

theorem ncs_zero_eps : run2dEps ncsZeroP2 0 5 = 0 := by decide +kernel
def ncsClipN : Block :=
  encodeLE 4 1 ++ encodeLE 4 2 ++ encodeLE 4 3 ++ encodeLE 4 4 ++ encodeLE 4 0 ++ encodeLE 4 0
def ncsClipP : Block :=
  encodeLE 4 4 ++ encodeLE 4 0 ++ encodeLE 4 1 ++ encodeLE 4 2 ++ encodeLE 4 3 ++ encodeLE 4 0

def ncsClipLocals : Locals := fun r =>
  if r = 26 then some (.int IntTy.u32 4) else
  if r = 28 then some (.int IntTy.u32 1) else ncsTopLocals r

def ncsClipMem : Mem := fun b =>
  if b = 3 then some ncsClipN else
  if b = 4 then some ncsClipP else
  if b = 5 then some ncsZeroP2 else ncsTopMem b

def ncsClipState : State := ⟨ncsClipLocals, ncsClipMem, false⟩

@[simp] theorem ncsClipState_locals : ncsClipState.locals = ncsClipLocals := rfl
@[simp] theorem ncsClipState_mem : ncsClipState.mem = ncsClipMem := rfl

theorem decodeLE_replicate_zero : ∀ k, decodeLE (List.replicate k (0 : UInt8)) = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decodeLE, ih]

theorem pf64d_zero (wo o : Nat) : pf64d ncsZeroP2 wo o = 0 := by
  unfold pf64d ncsZeroP2
  rw [List.drop_replicate, List.take_replicate]
  exact decodeLE_replicate_zero _

theorem earRaw_zero (i j l : Nat) : earRaw ncsZeroP2 0 i j l = 0 := by
  simp only [earRaw, pf64d_zero]
  decide

theorem ncs_clip_hnidx : ∀ j < 5, 0 + j * 4 + 4 ≤ ncsClipN.length := by
  intro j hj
  have h : ncsClipN.length = 24 := by decide
  rw [h]; omega
theorem ncs_clip_hpidx : ∀ j < 5, 0 + j * 4 + 4 ≤ ncsClipP.length := by
  intro j hj
  have h : ncsClipP.length = 24 := by decide
  rw [h]; omega
theorem ncs_zero_hp2idx : ∀ j < 5, 0 + j * 16 + 16 ≤ ncsZeroP2.length := by
  intro j hj
  have h : ncsZeroP2.length = 96 := by decide
  rw [h]; omega

def ncsClipCtx : Run2dCtx ncsClipState 5 where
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
  hO := by simp [ncsClipState_mem, ncsClipMem, ncsTopMem]
  hK := by simp [ncsClipState_mem, ncsClipMem, ncsTopMem]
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
  P2 := ncsZeroP2
  h6 := by decide
  hP2 := by simp [ncsClipState_mem, ncsClipMem]
  hp2idx := ncs_zero_hp2idx
  hneOP2 := by decide
  hneKP2 := by decide
  hneNP2 := by decide
  hnePP2 := by decide
  hN := by simp [ncsClipState_mem, ncsClipMem]
  hP := by simp [ncsClipState_mem, ncsClipMem]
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

def ncsClipInv : Run2dScanInv ncsClipState 5 ncsClipCtx where
  rb := 6
  ro := 0
  R := ncsR
  h89 := by decide
  hR := by simp [ncsClipState_mem, ncsClipMem, ncsTopMem]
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

/-- The scan-enabled `run2d_refines` (= `run2d_refines_reach`) is non-vacuous: it applies to this concrete
all-degenerate pentagon and yields a run of `run2dTopFuncScan`. -/
theorem ncs_clip_entry :
    ∃ sF b, BlockRunsCall run2dScanProg ncsClipState run2dTopFuncScan 0 (.ret none) sF ∧
      (b = 1 ∨ b = 2) := by
  obtain ⟨sF, b, hrun, _hA, _hB, _hC, hb12, _hE, _hF, _hG, _hH, _hI⟩ :=
    run2d_refines_reach ncsClipState 5 ncsClipCtx ncsClipInv
  exact ⟨sF, b, hrun, hb12⟩

end Obj.C0
