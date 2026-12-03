import Obj.C0.Run2dScanLayout

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-- State after the `eps_a` / `wind` computation of `run2dTopFuncScan` (blocks 2-4). -/
def epsWindLocals (l : Locals) (sc ar : Nat) : Locals :=
  let l1 := l.upd 70 (.f64 sc)
  let l2 := l1.upd 71 (.f64 (nwMul sc sc))
  let l3 := l2.upd 72 (.f64 relBits)
  let l4 := l3.upd 67 (.f64 (epsOfScale sc))
  let l5 := l4.upd 73 (.f64 ar)
  let l6 := l5.upd 74 (.f64 0)
  let l7 := l6.upd 75 (Memory.boolVal (Float.lt (Memory.f64Of ar) (Memory.f64Of 0)))
  l7.upd 66 (.f64 (windOfArea ar))

def epsWindState (u : State) (sc ar : Nat) : State :=
  { u with locals := epsWindLocals u.locals sc ar }

/-- Blocks 2 → (3 | 4) → 5 compute `eps_a` and `wind` from the p2d array. -/
theorem eps_wind_run (u : State) (pb po n : Nat) (P2 : Block)
    (h6 : u.locals 6 = some (.ptr pb po)) (h12 : u.locals 12 = some (.int IntTy.u32 n))
    (hm : u.mem pb = some P2) (hn32 : n < 2 ^ 32) (hlen : po + n * 16 ≤ P2.length)
    (hro : u.ro = false) :
    ∃ (m : Nat) (mid : State), (m = 3 ∨ m = 4) ∧
      RunsCall run2dScanProg u (run2dTopFuncScan.block 2) (.jump m) mid ∧
      RunsCall run2dScanProg mid (run2dTopFuncScan.block m) (.jump 5)
        (epsWindState u (scale2dSpec P2 po n) (area2dSpec P2 po n)) := by
  let sc := scale2dSpec P2 po n
  let ar := area2dSpec P2 po n
  let x1 : State := { u with locals := u.locals.upd 70 (.f64 sc) }
  have hs : StepCall run2dScanProg u (.call (some 70) fid_scale2dScan #[6, 12]) .normal x1 :=
    scale2d_call run2dScanProg fid_fmaxScan fid_scale2dScan dabsCall_scan fmaxCall_scan
      fid_scale2d_scan_correct u 70 6 12 pb po n P2 h6 h12 hn32 hlen hm hro
  let x2 : State := { x1 with locals := x1.locals.upd 71 (.f64 (nwMul sc sc)) }
  have hm1 : StepCall run2dScanProg x1 (.fbin 71 .mul .f64 70 70) .normal x2 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 sc) (vb := .f64 sc)
    · simp [x1, Locals.upd]
    · simp [x1, Locals.upd]
    · simp [Memory.evalFBin, nwMul]
  let x3 : State := { x2 with locals := x2.locals.upd 72 (.f64 relBits) }
  have hc1 : StepCall run2dScanProg x2 (.const 72 (.f64 relBits)) .normal x3 :=
    StepCall.lift StepF.const
  let x4 : State := { x3 with locals := x3.locals.upd 67 (.f64 (epsOfScale sc)) }
  have hm2 : StepCall run2dScanProg x3 (.fbin 67 .mul .f64 71 72) .normal x4 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (nwMul sc sc)) (vb := .f64 relBits)
    · simp [x3, x2, Locals.upd]
    · simp [x3, Locals.upd]
    · simp [Memory.evalFBin, epsOfScale, nwMul]
  have h6x : x4.locals 6 = some (.ptr pb po) := by simpa [x4, x3, x2, x1, Locals.upd] using h6
  have h12x : x4.locals 12 = some (.int IntTy.u32 n) := by simpa [x4, x3, x2, x1, Locals.upd] using h12
  have hmx : x4.mem pb = some P2 := by simpa [x4, x3, x2, x1] using hm
  have hrox : x4.ro = false := by simpa [x4, x3, x2, x1] using hro
  let x5 : State := { x4 with locals := x4.locals.upd 73 (.f64 ar) }
  have ha : StepCall run2dScanProg x4 (.call (some 73) fid_area2dScan #[6, 12]) .normal x5 :=
    area2d_call run2dScanProg fid_area2dScan fid_area2d_scan_correct x4 73 6 12 pb po n P2
      h6x h12x hn32 hlen hmx hrox
  let x6 : State := { x5 with locals := x5.locals.upd 74 (.f64 0) }
  have hc2 : StepCall run2dScanProg x5 (.const 74 (.f64 0)) .normal x6 := StepCall.lift StepF.const
  let b := Float.lt (Memory.f64Of ar) (Memory.f64Of 0)
  let x7 : State := { x6 with locals := x6.locals.upd 75 (Memory.boolVal b) }
  have hlt : StepCall run2dScanProg x6 (.fbin 75 .lt .f64 73 74) .normal x7 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 ar) (vb := .f64 0)
    · simp [x6, x5, Locals.upd]
    · simp [x6, Locals.upd]
    · simp [Memory.evalFBin, Memory.fcmp, b]
  let x8 : State := { x7 with locals := x7.locals.upd 66 (.f64 (windOfArea ar)) }
  have hfin : epsWindState u sc ar = x8 := rfl
  have hblock2 : ∀ m, (b = true → m = 3) → (b = false → m = 4) →
      RunsCall run2dScanProg u (run2dTopFuncScan.block 2) (.jump m) x7 := by
    intro m h3 h4
    have hbr : StepCall run2dScanProg x7 (.branch 75 3 4) (.jump m) x7 := by
      cases hbb : b
      · have hm4 := h4 hbb
        subst hm4
        apply StepCall.lift
        apply StepF.branch (v := Memory.boolVal b) (b := false)
        · simp [x7, Locals.upd]
        · simp [Memory.truthy, Memory.boolVal, hbb]
      · have hm3 := h3 hbb
        subst hm3
        apply StepCall.lift
        apply StepF.branch (v := Memory.boolVal b) (b := true)
        · simp [x7, Locals.upd]
        · simp [Memory.truthy, Memory.boolVal, hbb]
    simp only [run2dTopFuncScan, Func.block]
    exact RunsCall.step hs <| RunsCall.step hm1 <| RunsCall.step hc1 <| RunsCall.step hm2 <|
      RunsCall.step ha <| RunsCall.step hc2 <| RunsCall.step hlt <|
      RunsCall.stop (rest := []) hbr (by simp)
  by_cases hb : b = true
  · refine ⟨3, x7, Or.inl rfl, hblock2 3 (fun _ => rfl) (fun h => by simp [hb] at h), ?_⟩
    have hw : windOfArea ar = negOneBits := by
      rw [windOfArea, if_pos (show Float.lt (Memory.f64Of ar) (Memory.f64Of 0) = true from hb)]
    have hc : StepCall run2dScanProg x7 (.const 66 (.f64 negOneBits)) .normal x8 := by
      rw [← hw]; exact StepCall.lift StepF.const
    have hj : StepCall run2dScanProg x8 (.jump 5) (.jump 5) x8 := StepCall.lift StepF.jump
    simp only [run2dTopFuncScan, Func.block]
    rw [hfin]
    exact RunsCall.step hc (RunsCall.stop (rest := []) hj (by simp))
  · have hb' : b = false := by simpa using hb
    refine ⟨4, x7, Or.inr rfl, hblock2 4 (fun h => by simp [hb'] at h) (fun _ => rfl), ?_⟩
    have hw : windOfArea ar = oneBits := by
      rw [windOfArea, if_neg (show ¬ (Float.lt (Memory.f64Of ar) (Memory.f64Of 0) = true) from by
        intro h; have : b = true := h
        rw [hb'] at this; exact Bool.false_ne_true this)]
    have hc : StepCall run2dScanProg x7 (.const 66 (.f64 oneBits)) .normal x8 := by
      rw [← hw]; exact StepCall.lift StepF.const
    have hj : StepCall run2dScanProg x8 (.jump 5) (.jump 5) x8 := StepCall.lift StepF.jump
    simp only [run2dTopFuncScan, Func.block]
    rw [hfin]
    exact RunsCall.step hc (RunsCall.stop (rest := []) hj (by simp))

end Obj.C0
