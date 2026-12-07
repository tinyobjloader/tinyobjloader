import Obj.C0.N3Full
import Obj.C0.Orient2d
import Obj.C0.Run2dLoop
import Obj.C0.N3Prepare
import Obj.C0.CoordMax
import Obj.C0.Dabs
import Obj.C0.Weaken
import Obj.C0.SpliceLen
import Obj.C0.WorkBind
import Obj.C0.PolyCore4Proof
import Obj.C0.Run2d

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


namespace Obj.C0
open Obj.C0.Gen

theorem load_f64_cell (m : Mem) (b blk : Nat) (o v : Nat) (R : Block)
    (hm : m blk = some R) (hc : Cell R o 8 v) :
    Memory.load m (.f64) (.ptr blk o) = .ok (.f64 v) := by
  simp [Memory.load, readBytes_cell m blk o 8 v R hm hc,
    decodeLE_encodeLE, Nat.mod_eq_of_lt hc.2.2]

theorem cell_pf64d (P2 : Block) (po o : Nat)
    (h : po + o + 8 ≤ P2.length) :
    Cell P2 (po + o) 8 (pf64d P2 po o) := by
  have hlen : ((P2.drop (po + o)).take 8).length = 8 := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨h, ?_, ?_⟩
  · simp only [pf64d]
    rw [encodeLE_decodeLE 8 ((P2.drop (po + o)).take 8) hlen]
  · simp only [pf64d]
    have hlt := decodeLE_lt ((P2.drop (po + o)).take 8)
    rw [hlen] at hlt
    exact hlt

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-! # `tobj_tess_scale2d` and `tobj_tess_signed_area` as FlatC loops

C: `scale2d` is the max of `|p2d[k]|` over `k < 2n`, accumulated as
`if (x > m) m = x; if (y > m) m = y;`; the signed area is
`0.5 * Σ (x_i*y_j - x_j*y_i)` with `j = (i+1) % n` (unfused build).
`p2d` is `double[2n]`: point `i` has `x` at byte `16 i` and `y` at `16 i + 8`. -/

/-- Accumulated scale over points `i .. i + k - 1`. -/
def scaleAcc (P : Block) (po : Nat) (i : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m =>
      scaleAcc P po (i + 1) k
        (flatFmax (dabsM (pf64d P po (i * 16 + 8)))
          (flatFmax (dabsM (pf64d P po (i * 16))) m))

/-- `scale2d(p2d, n)`. -/
def scale2dSpec (P : Block) (po n : Nat) : Nat := scaleAcc P po 0 n 0

/-- FlatC `tobj_tess_scale2d`; `fF` is the function id of `flatFmaxFunc` in the host program. -/
def scale2dFunc (fF : Nat) : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.const 2 (.int IntTy.u32 0), .const 3 (.f64 0), .jump 1].toArray,
    [.bin 4 .lt (some IntTy.u32) 2 1, .branch 4 2 3].toArray,
    [.index 7 0 2 16, .load 8 (.f64) 7, .field 9 7 8, .load 10 (.f64) 9,
     .call (some 8) 9 #[8], .call (some 10) 9 #[10],
     .call (some 3) fF #[8, 3], .call (some 3) fF #[10, 3],
     .const 11 (.int IntTy.u32 1), .bin 2 .add (some IntTy.u32) 2 11, .jump 1].toArray,
    [.ret (some 3)].toArray
  ]

/-- Call summaries the loop proofs rely on, for the host program `p`. -/
def DabsCall (p : Prog) : Prop :=
  ∀ (s : State) (dst src : Reg) (x : Nat), s.locals src = some (.f64 x) → s.ro = false →
    StepCall p s (.call (some dst) 9 #[src]) .normal
      { s with locals := s.locals.upd dst (.f64 (dabsM x)) }

def FmaxCall (p : Prog) (fF : Nat) : Prop :=
  ∀ (s : State) (dst r1 r2 : Reg) (x y : Nat), s.locals r1 = some (.f64 x) →
    s.locals r2 = some (.f64 y) →
    StepCall p s (.call (some dst) fF #[r1, r2]) .normal
      { s with locals := s.locals.upd dst (.f64 (flatFmax x y)) }

theorem scale2d_loop (p : Prog) (fF : Nat) (hd : DabsCall p) (hf : FmaxCall p fF)
    (pb po n : Nat) (P2 : Block) (hn32 : n < 2 ^ 32) (hlen : po + n * 16 ≤ P2.length) :
    ∀ (k i m : Nat) (s : State), i + k = n →
      s.locals 0 = some (.ptr pb po) → s.locals 1 = some (.int IntTy.u32 n) →
      s.locals 2 = some (.int IntTy.u32 i) → s.locals 3 = some (.f64 m) →
      s.mem pb = some P2 → s.ro = false →
      ∃ sF, BlockRunsCall p s (scale2dFunc fF) 1
        (.ret (some (.f64 (scaleAcc P2 po i k m)))) sF ∧ sF.mem = s.mem := by
  intro k
  induction k with
  | zero =>
      intro i m s hik h0 h1 h2 h3 hm hro
      have hi : i = n := by omega
      subst hi
      let c1 : State := { s with locals := s.locals.upd 4 (.int IntTy.i32 0) }
      have hlt : StepCall p s (.bin 4 .lt (some IntTy.u32) 2 1) .normal c1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 i) (v := .int IntTy.i32 0)
        · exact h2
        · exact h1
        · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
      have hbr : StepCall p c1 (.branch 4 2 3) (.jump 3) c1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [c1, Locals.upd]
        · simp [Memory.truthy]
      have hret : StepCall p c1 (.ret (some 3)) (.ret (some (.f64 m))) c1 := by
        apply StepCall.lift
        apply StepF.retSome
        simpa [c1, Locals.upd] using h3
      refine ⟨c1, ?_, rfl⟩
      exact BlockRunsCall.jump (s' := c1)
        (by
          show RunsCall p s (scale2dFunc fF |>.block 1) (.jump 3) c1
          simp only [scale2dFunc, Func.block]
          exact RunsCall.step hlt (RunsCall.stop (rest := []) hbr (by simp)))
        (BlockRunsCall.ret (by
          simp only [scaleAcc, scale2dFunc, Func.block]
          exact RunsCall.stop (rest := []) hret (by simp)))
  | succ k ih =>
      intro i m s hik h0 h1 h2 h3 hm hro
      have hi : i < n := by omega
      let c1 : State := { s with locals := s.locals.upd 4 (.int IntTy.i32 1) }
      have hlt : StepCall p s (.bin 4 .lt (some IntTy.u32) 2 1) .normal c1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 n) (v := .int IntTy.i32 1)
        · exact h2
        · exact h1
        · simp [Memory.evalBin, IntTy.u32, Memory.boolVal, IntTy.toInt, hi]
      have hbr : StepCall p c1 (.branch 4 2 3) (.jump 2) c1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [c1, Locals.upd]
        · simp [Memory.truthy]
      -- body: load x_i, y_i
      have hcx : Cell P2 (po + i * 16) 8 (pf64d P2 po (i * 16)) :=
        cell_pf64d P2 po (i * 16) (by omega)
      have hcy : Cell P2 (po + i * 16 + 8) 8 (pf64d P2 po (i * 16 + 8)) := by
        simpa [Nat.add_assoc] using cell_pf64d P2 po (i * 16 + 8) (by omega)
      let t1 : State := { c1 with locals := c1.locals.upd 7 (.ptr pb (po + i * 16)) }
      have hix : StepCall p c1 (.index 7 0 2 16) .normal t1 := by
        apply StepCall.lift
        apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := i) (p' := .ptr pb (po + i * 16))
        · simpa [c1, Locals.upd] using h0
        · simpa [c1, Locals.upd] using h2
        · simpa [c1] using ptrAddN_eq s.mem pb po P2 (i * 16) hm (by omega)
      let t2 : State := { t1 with locals := t1.locals.upd 8 (.f64 (pf64d P2 po (i * 16))) }
      have hl1 : StepCall p t1 (.load 8 (.f64) 7) .normal t2 := by
        apply StepCall.lift
        apply StepF.load (pv := .ptr pb (po + i * 16)) (v := .f64 (pf64d P2 po (i * 16)))
        · simp [t1, Locals.upd]
        · simpa [t1, c1] using load_f64_cell s.mem pb pb (po + i * 16) _ P2 hm hcx
      let t3 : State := { t2 with locals := t2.locals.upd 9 (.ptr pb (po + i * 16 + 8)) }
      have hfd : StepCall p t2 (.field 9 7 8) .normal t3 := by
        apply StepCall.lift
        apply StepF.field (pv := .ptr pb (po + i * 16)) (p' := .ptr pb (po + i * 16 + 8))
        · simp [t2, t1, Locals.upd]
        · simpa [t2, t1, c1, Nat.add_assoc] using
            ptrAddN_eq s.mem pb (po + i * 16) P2 8 hm (by omega)
      let t4 : State := { t3 with locals := t3.locals.upd 10 (.f64 (pf64d P2 po (i * 16 + 8))) }
      have hl2 : StepCall p t3 (.load 10 (.f64) 9) .normal t4 := by
        apply StepCall.lift
        apply StepF.load (pv := .ptr pb (po + i * 16 + 8)) (v := .f64 (pf64d P2 po (i * 16 + 8)))
        · simp [t3, Locals.upd]
        · simpa [t3, t2, t1, c1] using load_f64_cell s.mem pb pb (po + i * 16 + 8) _ P2 hm hcy
      have hro4 : t4.ro = false := by simpa [t4, t3, t2, t1, c1] using hro
      let t5 := { t4 with locals := t4.locals.upd 8 (.f64 (dabsM (pf64d P2 po (i * 16)))) }
      have hd1 : StepCall p t4 (.call (some 8) 9 #[8]) .normal t5 :=
        hd t4 8 8 _ (by simp [t4, t3, t2, t1, c1, Locals.upd]) hro4
      let t6 := { t5 with locals := t5.locals.upd 10 (.f64 (dabsM (pf64d P2 po (i * 16 + 8)))) }
      have hd2 : StepCall p t5 (.call (some 10) 9 #[10]) .normal t6 :=
        hd t5 10 10 _ (by simp [t5, t4, Locals.upd]) hro4
      let mx := flatFmax (dabsM (pf64d P2 po (i * 16))) m
      let t7 := { t6 with locals := t6.locals.upd 3 (.f64 mx) }
      have hm1 : StepCall p t6 (.call (some 3) fF #[8, 3]) .normal t7 :=
        hf t6 3 8 3 _ m (by simp [t6, t5, Locals.upd]) (by simpa [t6, t5, t4, t3, t2, t1, c1, Locals.upd] using h3)
      let my := flatFmax (dabsM (pf64d P2 po (i * 16 + 8))) mx
      let t8 := { t7 with locals := t7.locals.upd 3 (.f64 my) }
      have hm2 : StepCall p t7 (.call (some 3) fF #[10, 3]) .normal t8 :=
        hf t7 3 10 3 _ mx (by simp [t7, t6, Locals.upd]) (by simp [t7, Locals.upd])
      let t9 := { t8 with locals := t8.locals.upd 11 (.int IntTy.u32 1) }
      have hc1 : StepCall p t8 (.const 11 (.int IntTy.u32 1)) .normal t9 := StepCall.lift StepF.const
      let t10 := { t9 with locals := t9.locals.upd 2 (.int IntTy.u32 (i + 1)) }
      have hadd : StepCall p t9 (.bin 2 .add (some IntTy.u32) 2 11) .normal t10 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 1) (v := .int IntTy.u32 (i + 1))
        · simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, c1, Locals.upd, h2]
        · simp [t9, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
          omega
      have hj : StepCall p t10 (.jump 1) (.jump 1) t10 := StepCall.lift StepF.jump
      obtain ⟨sF, hrun, hmem⟩ := ih (i + 1) my t10 (by omega)
        (by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1, Locals.upd, h0])
        (by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1, Locals.upd, h1])
        (by simp [t10, Locals.upd])
        (by simp [t10, t9, t8, Locals.upd])
        (by simpa [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1] using hm)
        (by simpa [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1] using hro)
      refine ⟨sF, ?_, ?_⟩
      · have hb1 : RunsCall p s (scale2dFunc fF |>.block 1) (.jump 2) c1 := by
          simp only [scale2dFunc, Func.block]
          exact RunsCall.step hlt (RunsCall.stop (rest := []) hbr (by simp))
        have hb2 : RunsCall p c1 (scale2dFunc fF |>.block 2) (.jump 1) t10 := by
          simp only [scale2dFunc, Func.block]
          exact RunsCall.step hix (RunsCall.step hl1 (RunsCall.step hfd (RunsCall.step hl2
            (RunsCall.step hd1 (RunsCall.step hd2 (RunsCall.step hm1 (RunsCall.step hm2
            (RunsCall.step hc1 (RunsCall.step hadd (RunsCall.stop (rest := []) hj (by simp)))))))))))
        have hres : scaleAcc P2 po i (k + 1) m = scaleAcc P2 po (i + 1) k my := rfl
        rw [hres]
        exact BlockRunsCall.jump hb1 (BlockRunsCall.jump hb2 hrun)
      · rw [hmem]


theorem flatFmax_call_summary_at (p : Prog) (fF : Nat)
    (hfun : p.getFunc fF = some flatFmaxFunc) (s : State) (dst r1 r2 : Reg) (x y : Nat)
    (h1 : s.locals r1 = some (.f64 x))
    (h2 : s.locals r2 = some (.f64 y)) :
    StepCall p s (.call (some dst) fF #[r1, r2]) .normal
      { s with locals := s.locals.upd dst (.f64 (flatFmax x y)) } := by
  let vs : Array Val := #[.f64 x, .f64 y]
  let frame : State := ⟨frameLocals flatFmaxFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 x) := by
    simp [frame, vs, flatFmaxFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 y) := by
    simp [frame, vs, flatFmaxFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases hlt : Float.lt (Memory.f64Of y) (Memory.f64Of x) = true
  · -- x >= y, return x (reg 0)
    let c1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
    have hbin : StepF p frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 1)
      · exact hf0
      · exact hf1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF p c1 (.branch 2 1 2) (.jump 1) c1 := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF p c1 (.ret (some 0)) (.ret (some (.f64 x))) c1 := by
      apply StepF.retSome
      simp [c1, Locals.upd, hf0]
    have hrun : BlockRunsCall p frame flatFmaxFunc 0
        (.ret (some (.f64 x))) c1 := by
      unfold flatFmaxFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.stop (StepCall.lift hret) (by simp)))
    have hf : p.getFunc fF = some flatFmaxFunc := hfun
    have hstep := StepCall.callSome (p := p) (dst := dst) (f := fF)
      (args := #[r1, r2]) (vs := vs) (fn := flatFmaxFunc) (v := .f64 x) (s' := c1)
      (by simp [readArgs, vs, h1, h2]) hf rfl hrun
    simpa [frame, flatFmax, hlt] using hstep
  · -- y > x, return y (reg 1)
    let c1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
    have hbin : StepF p frame (.fbin 2 .gt .f64 0 1) .normal c1 := by
      apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .int IntTy.i32 0)
      · exact hf0
      · exact hf1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hlt]
    have hbr : StepF p c1 (.branch 2 1 2) (.jump 2) c1 := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [c1, Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF p c1 (.ret (some 1)) (.ret (some (.f64 y))) c1 := by
      apply StepF.retSome
      simp [c1, Locals.upd, hf1]
    have hrun : BlockRunsCall p frame flatFmaxFunc 0
        (.ret (some (.f64 y))) c1 := by
      unfold flatFmaxFunc
      exact BlockRunsCall.jump (RunsCall.step (StepCall.lift hbin)
        (RunsCall.stop (StepCall.lift hbr) (by simp)))
        (BlockRunsCall.ret (RunsCall.stop (StepCall.lift hret) (by simp)))
    have hf : p.getFunc fF = some flatFmaxFunc := hfun
    have hstep := StepCall.callSome (p := p) (dst := dst) (f := fF)
      (args := #[r1, r2]) (vs := vs) (fn := flatFmaxFunc) (v := .f64 y) (s' := c1)
      (by simp [readArgs, vs, h1, h2]) hf rfl hrun
    simpa [frame, flatFmax, hlt] using hstep



theorem scale2d_call (p : Prog) (fF fS : Nat) (hd : DabsCall p) (hf : FmaxCall p fF)
    (hfun : p.getFunc fS = some (scale2dFunc fF))
    (s : State) (dst rp rn : Reg) (pb po n : Nat) (P2 : Block)
    (hp : s.locals rp = some (.ptr pb po)) (hn : s.locals rn = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32) (hlen : po + n * 16 ≤ P2.length)
    (hm : s.mem pb = some P2) (hro : s.ro = false) :
    StepCall p s (.call (some dst) fS #[rp, rn]) .normal
      { s with locals := s.locals.upd dst (.f64 (scale2dSpec P2 po n)) } := by
  let vs : Array Val := #[.ptr pb po, .int IntTy.u32 n]
  let frame : State := ⟨frameLocals (scale2dFunc fF).params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr pb po) := by
    simp [frame, vs, scale2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.int IntTy.u32 n) := by
    simp [frame, vs, scale2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  let s1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.u32 0) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.f64 0) }
  have hc2 : StepCall p frame (.const 2 (.int IntTy.u32 0)) .normal s1 := StepCall.lift StepF.const
  have hc3 : StepCall p s1 (.const 3 (.f64 0)) .normal s2 := StepCall.lift StepF.const
  have hj : StepCall p s2 (.jump 1) (.jump 1) s2 := StepCall.lift StepF.jump
  obtain ⟨sF, hrun, hmem⟩ := scale2d_loop p fF hd hf pb po n P2 hn32 hlen n 0 0 s2 (by omega)
    (by simp [s2, s1, Locals.upd, hf0]) (by simp [s2, s1, Locals.upd, hf1])
    (by simp [s2, s1, Locals.upd]) (by simp [s2, Locals.upd])
    (by simpa [s2, s1, frame] using hm) (by simpa [s2, s1, frame] using hro)
  have hbody : BlockRunsCall p frame (scale2dFunc fF) 0
      (.ret (some (.f64 (scale2dSpec P2 po n)))) sF :=
    BlockRunsCall.jump (s' := s2)
      (by
        simp only [scale2dFunc, Func.block]
        exact RunsCall.step hc2 (RunsCall.step hc3 (RunsCall.stop (rest := []) hj (by simp))))
      hrun
  have hstep := StepCall.callSome (p := p) (dst := dst) (f := fS) (args := #[rp, rn])
    (vs := vs) (fn := scale2dFunc fF) (v := .f64 (scale2dSpec P2 po n)) (s' := sF)
    (by simp [readArgs, vs, hp, hn]) hfun rfl hbody
  have hmem' : sF.mem = s.mem := by simpa [s2, s1, frame] using hmem
  simpa [hmem'] using hstep

end Obj.C0
