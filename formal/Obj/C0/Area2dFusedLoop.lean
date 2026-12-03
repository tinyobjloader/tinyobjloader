import Obj.C0.Scale2dLoop
import Obj.C0.Orient2d
import Obj.C0.Area2dUnfusedLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-- Signed-area accumulator over edges `i .. i + k - 1` (`j = (i+1) % n`). -/
def areaAccF (P : Block) (po n : Nat) (i : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a =>
      areaAccF P po n (i + 1) k
        (nwAdd a (nwFma (pf64d P po (i * 16)) (pf64d P po (((i + 1) % n) * 16 + 8))
          (nwNeg (nwMul (pf64d P po (((i + 1) % n) * 16)) (pf64d P po (i * 16 + 8))))))

/-- `0.5 * signed_area_sum` of `tobj_tess_signed_area` (unfused build). -/
def area2dSpecF (P : Block) (po n : Nat) : Nat :=
  nwMul 0x3FE0000000000000 (areaAccF P po n 0 n 0)

def area2dFFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.const 2 (.int IntTy.u32 0), .const 3 (.f64 0), .jump 1].toArray,
    [.bin 4 .lt (some IntTy.u32) 2 1, .branch 4 2 3].toArray,
    [.const 11 (.int IntTy.u32 1), .bin 12 .add (some IntTy.u32) 2 11,
     .bin 13 .mod (some IntTy.u32) 12 1,
     .index 7 0 2 16, .load 14 (.f64) 7, .field 15 7 8, .load 16 (.f64) 15,
     .index 8 0 13 16, .load 17 (.f64) 8, .field 18 8 8, .load 19 (.f64) 18,
     .fbin 21 .mul .f64 17 16, .fun 25 .neg .f64 21, .ffma 22 14 19 25,
     .fbin 3 .add .f64 3 22, .mov 2 12, .jump 1].toArray,
    [.const 23 (.f64 0x3FE0000000000000), .fbin 24 .mul .f64 23 3, .ret (some 24)].toArray
  ]

theorem area2dF_loop (p : Prog)
    (pb po n : Nat) (P2 : Block) (hn32 : n < 2 ^ 32) (hlen : po + n * 16 ≤ P2.length) :
    ∀ (k i a : Nat) (s : State), i + k = n →
      s.locals 0 = some (.ptr pb po) → s.locals 1 = some (.int IntTy.u32 n) →
      s.locals 2 = some (.int IntTy.u32 i) → s.locals 3 = some (.f64 a) →
      s.mem pb = some P2 → s.ro = false →
      ∃ sF, BlockRunsCall p s area2dFFunc 1
        (.ret (some (.f64 (nwMul 0x3FE0000000000000 (areaAccF P2 po n i k a))))) sF ∧
        sF.mem = s.mem := by
  intro k
  induction k with
  | zero =>
      intro i a s hik h0 h1 h2 h3 hm hro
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
      let c2 : State := { c1 with locals := c1.locals.upd 23 (.f64 0x3FE0000000000000) }
      have hc : StepCall p c1 (.const 23 (.f64 0x3FE0000000000000)) .normal c2 :=
        StepCall.lift StepF.const
      let c3 : State := { c2 with locals := c2.locals.upd 24 (.f64 (nwMul 0x3FE0000000000000 a)) }
      have hmul : StepCall p c2 (.fbin 24 .mul .f64 23 3) .normal c3 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 0x3FE0000000000000) (vb := .f64 a)
        · simp [c2, Locals.upd]
        · simpa [c2, c1, Locals.upd] using h3
        · simp [Memory.evalFBin, nwMul]
      have hret : StepCall p c3 (.ret (some 24))
          (.ret (some (.f64 (nwMul 0x3FE0000000000000 a)))) c3 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [c3, Locals.upd]
      refine ⟨c3, ?_, rfl⟩
      exact BlockRunsCall.jump (s' := c1)
        (by
          simp only [area2dFFunc, Func.block]
          exact RunsCall.step hlt (RunsCall.stop (rest := []) hbr (by simp)))
        (BlockRunsCall.ret (by
          simp only [areaAccF, area2dFFunc, Func.block]
          exact RunsCall.step hc (RunsCall.step hmul (RunsCall.stop (rest := []) hret (by simp)))))
  | succ k ih =>
      intro i a s hik h0 h1 h2 h3 hm hro
      have hi : i < n := by omega
      have hnpos : 0 < n := by omega
      let j := (i + 1) % n
      have hj : j < n := Nat.mod_lt _ hnpos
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
      -- cells
      have hcxi : Cell P2 (po + i * 16) 8 (pf64d P2 po (i * 16)) := cell_pf64d P2 po (i * 16) (by omega)
      have hcyi : Cell P2 (po + i * 16 + 8) 8 (pf64d P2 po (i * 16 + 8)) := by
        simpa [Nat.add_assoc] using cell_pf64d P2 po (i * 16 + 8) (by omega)
      have hcxj : Cell P2 (po + j * 16) 8 (pf64d P2 po (j * 16)) := cell_pf64d P2 po (j * 16) (by omega)
      have hcyj : Cell P2 (po + j * 16 + 8) 8 (pf64d P2 po (j * 16 + 8)) := by
        simpa [Nat.add_assoc] using cell_pf64d P2 po (j * 16 + 8) (by omega)
      let t1 : State := { c1 with locals := c1.locals.upd 11 (.int IntTy.u32 1) }
      have hk1 : StepCall p c1 (.const 11 (.int IntTy.u32 1)) .normal t1 := StepCall.lift StepF.const
      let t2 : State := { t1 with locals := t1.locals.upd 12 (.int IntTy.u32 (i + 1)) }
      have hadd : StepCall p t1 (.bin 12 .add (some IntTy.u32) 2 11) .normal t2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 1) (v := .int IntTy.u32 (i + 1))
        · simp [t1, c1, Locals.upd, h2]
        · simp [t1, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
          omega
      let t3 : State := { t2 with locals := t2.locals.upd 13 (.int IntTy.u32 j) }
      have hmod : StepCall p t2 (.bin 13 .mod (some IntTy.u32) 12 1) .normal t3 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 (i + 1)) (vb := .int IntTy.u32 n) (v := .int IntTy.u32 j)
        · simp [t2, Locals.upd]
        · simpa [t2, t1, c1, Locals.upd] using h1
        · have hn0 : n ≠ 0 := by omega
          simp [Memory.evalBin, Memory.arith, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus, hn0, j]
          have hc : ((i : Int) + 1) % (n : Int) = (((i + 1) % n : Nat) : Int) := by
            exact Eq.symm (Nat.ToInt.mod_congr rfl rfl)
          rw [hc]
          have hjn : (i + 1) % n < n := Nat.mod_lt _ hnpos
          generalize (i + 1) % n = jj at hjn ⊢
          omega
      let t4 : State := { t3 with locals := t3.locals.upd 7 (.ptr pb (po + i * 16)) }
      have hix1 : StepCall p t3 (.index 7 0 2 16) .normal t4 := by
        apply StepCall.lift
        apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := i) (p' := .ptr pb (po + i * 16))
        · simpa [t3, t2, t1, c1, Locals.upd] using h0
        · simpa [t3, t2, t1, c1, Locals.upd] using h2
        · simpa [t3, t2, t1, c1] using ptrAddN_eq s.mem pb po P2 (i * 16) hm (by omega)
      let t5 : State := { t4 with locals := t4.locals.upd 14 (.f64 (pf64d P2 po (i * 16))) }
      have hl1 : StepCall p t4 (.load 14 (.f64) 7) .normal t5 := by
        apply StepCall.lift
        apply StepF.load (pv := .ptr pb (po + i * 16)) (v := .f64 (pf64d P2 po (i * 16)))
        · simp [t4, Locals.upd]
        · simpa [t4, t3, t2, t1, c1] using load_f64_cell s.mem pb pb (po + i * 16) _ P2 hm hcxi
      let t6 : State := { t5 with locals := t5.locals.upd 15 (.ptr pb (po + i * 16 + 8)) }
      have hf1 : StepCall p t5 (.field 15 7 8) .normal t6 := by
        apply StepCall.lift
        apply StepF.field (pv := .ptr pb (po + i * 16)) (p' := .ptr pb (po + i * 16 + 8))
        · simp [t5, t4, Locals.upd]
        · simpa [t5, t4, t3, t2, t1, c1, Nat.add_assoc] using
            ptrAddN_eq s.mem pb (po + i * 16) P2 8 hm (by omega)
      let t7 : State := { t6 with locals := t6.locals.upd 16 (.f64 (pf64d P2 po (i * 16 + 8))) }
      have hl2 : StepCall p t6 (.load 16 (.f64) 15) .normal t7 := by
        apply StepCall.lift
        apply StepF.load (pv := .ptr pb (po + i * 16 + 8)) (v := .f64 (pf64d P2 po (i * 16 + 8)))
        · simp [t6, Locals.upd]
        · simpa [t6, t5, t4, t3, t2, t1, c1] using load_f64_cell s.mem pb pb (po + i * 16 + 8) _ P2 hm hcyi
      let t8 : State := { t7 with locals := t7.locals.upd 8 (.ptr pb (po + j * 16)) }
      have hix2 : StepCall p t7 (.index 8 0 13 16) .normal t8 := by
        apply StepCall.lift
        apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := j) (p' := .ptr pb (po + j * 16))
        · simpa [t7, t6, t5, t4, t3, t2, t1, c1, Locals.upd] using h0
        · simp [t7, t6, t5, t4, t3, Locals.upd]
        · simpa [t7, t6, t5, t4, t3, t2, t1, c1] using ptrAddN_eq s.mem pb po P2 (j * 16) hm (by omega)
      let t9 : State := { t8 with locals := t8.locals.upd 17 (.f64 (pf64d P2 po (j * 16))) }
      have hl3 : StepCall p t8 (.load 17 (.f64) 8) .normal t9 := by
        apply StepCall.lift
        apply StepF.load (pv := .ptr pb (po + j * 16)) (v := .f64 (pf64d P2 po (j * 16)))
        · simp [t8, Locals.upd]
        · simpa [t8, t7, t6, t5, t4, t3, t2, t1, c1] using load_f64_cell s.mem pb pb (po + j * 16) _ P2 hm hcxj
      let t10 : State := { t9 with locals := t9.locals.upd 18 (.ptr pb (po + j * 16 + 8)) }
      have hf2 : StepCall p t9 (.field 18 8 8) .normal t10 := by
        apply StepCall.lift
        apply StepF.field (pv := .ptr pb (po + j * 16)) (p' := .ptr pb (po + j * 16 + 8))
        · simp [t9, t8, Locals.upd]
        · simpa [t9, t8, t7, t6, t5, t4, t3, t2, t1, c1, Nat.add_assoc] using
            ptrAddN_eq s.mem pb (po + j * 16) P2 8 hm (by omega)
      let t11 : State := { t10 with locals := t10.locals.upd 19 (.f64 (pf64d P2 po (j * 16 + 8))) }
      have hl4 : StepCall p t10 (.load 19 (.f64) 18) .normal t11 := by
        apply StepCall.lift
        apply StepF.load (pv := .ptr pb (po + j * 16 + 8)) (v := .f64 (pf64d P2 po (j * 16 + 8)))
        · simp [t10, Locals.upd]
        · simpa [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1] using load_f64_cell s.mem pb pb (po + j * 16 + 8) _ P2 hm hcyj
      let xi := pf64d P2 po (i * 16)
      let yi := pf64d P2 po (i * 16 + 8)
      let xj := pf64d P2 po (j * 16)
      let yj := pf64d P2 po (j * 16 + 8)
      let t12 : State := { t11 with locals := t11.locals.upd 21 (.f64 (nwMul xj yi)) }
      have hm2 : StepCall p t11 (.fbin 21 .mul .f64 17 16) .normal t12 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 xj) (vb := .f64 yi)
        · simp [t11, t10, Locals.upd, t9, xj]
        · simp [t11, t10, t9, t8, t7, Locals.upd, yi]
        · simp [Memory.evalFBin, nwMul]
      let t13 : State := { t12 with locals := t12.locals.upd 25 (.f64 (nwNeg (nwMul xj yi))) }
      have hng : StepCall p t12 (.fun 25 .neg .f64 21) .normal t13 := by
        apply StepCall.lift
        apply StepF.fun (va := .f64 (nwMul xj yi))
        · simp [t12, Locals.upd]
        · simp [nwNeg, Memory.evalFUn]
      let t14 : State := { t13 with locals := t13.locals.upd 22 (.f64 (nwFma xi yj (nwNeg (nwMul xj yi)))) }
      have hsb : StepCall p t13 (.ffma 22 14 19 25) .normal t14 := by
        apply StepCall.lift
        apply StepF.ffma (va := .f64 xi) (vb := .f64 yj) (vc := .f64 (nwNeg (nwMul xj yi)))
        · simp [t13, t12, t11, t10, t9, t8, t7, t6, t5, Locals.upd, xi]
        · simp [t13, t12, t11, Locals.upd, yj]
        · simp [t13, Locals.upd]
        · simp [Memory.evalFma, nwFma]
      let a' := nwAdd a (nwFma xi yj (nwNeg (nwMul xj yi)))
      let t15 : State := { t14 with locals := t14.locals.upd 3 (.f64 a') }
      have hadd2 : StepCall p t14 (.fbin 3 .add .f64 3 22) .normal t15 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 a) (vb := .f64 (nwFma xi yj (nwNeg (nwMul xj yi))))
        · simpa [t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1, Locals.upd] using h3
        · simp [t14, Locals.upd]
        · simp [Memory.evalFBin, a', nwAdd]
      let t16 : State := { t15 with locals := t15.locals.upd 2 (.int IntTy.u32 (i + 1)) }
      have hmv : StepCall p t15 (.mov 2 12) .normal t16 := by
        apply StepCall.lift
        apply StepF.mov
        simp [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, Locals.upd]
      have hjp : StepCall p t16 (.jump 1) (.jump 1) t16 := StepCall.lift StepF.jump
      obtain ⟨sF, hrun, hmem⟩ := ih (i + 1) a' t16 (by omega)
        (by simp [t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1, Locals.upd, h0])
        (by simp [t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1, Locals.upd, h1])
        (by simp [t16, Locals.upd])
        (by simp [t16, t15, Locals.upd])
        (by simpa [t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1] using hm)
        (by simpa [t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, c1] using hro)
      refine ⟨sF, ?_, ?_⟩
      · have hb1 : RunsCall p s (area2dFFunc |>.block 1) (.jump 2) c1 := by
          simp only [area2dFFunc, Func.block]
          exact RunsCall.step hlt (RunsCall.stop (rest := []) hbr (by simp))
        have hb2 : RunsCall p c1 (area2dFFunc |>.block 2) (.jump 1) t16 := by
          simp only [area2dFFunc, Func.block]
          exact RunsCall.step hk1 <| RunsCall.step hadd <| RunsCall.step hmod <|
            RunsCall.step hix1 <| RunsCall.step hl1 <| RunsCall.step hf1 <|
            RunsCall.step hl2 <| RunsCall.step hix2 <| RunsCall.step hl3 <|
            RunsCall.step hf2 <| RunsCall.step hl4 <|
            RunsCall.step hm2 <| RunsCall.step hng <| RunsCall.step hsb <| RunsCall.step hadd2 <|
            RunsCall.step hmv <| RunsCall.stop (rest := []) hjp (by simp)
        have hres : areaAccF P2 po n i (k + 1) a = areaAccF P2 po n (i + 1) k a' := rfl
        rw [hres]
        exact BlockRunsCall.jump hb1 (BlockRunsCall.jump hb2 hrun)
      · rw [hmem]

theorem area2dF_call (p : Prog) (fA : Nat) (hfun : p.getFunc fA = some area2dFFunc)
    (s : State) (dst rp rn : Reg) (pb po n : Nat) (P2 : Block)
    (hp : s.locals rp = some (.ptr pb po)) (hn : s.locals rn = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32) (hlen : po + n * 16 ≤ P2.length)
    (hm : s.mem pb = some P2) (hro : s.ro = false) :
    StepCall p s (.call (some dst) fA #[rp, rn]) .normal
      { s with locals := s.locals.upd dst (.f64 (area2dSpecF P2 po n)) } := by
  let vs : Array Val := #[.ptr pb po, .int IntTy.u32 n]
  let frame : State := ⟨frameLocals area2dFFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr pb po) := by
    simp [frame, vs, area2dFFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.int IntTy.u32 n) := by
    simp [frame, vs, area2dFFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  let s1 : State := { frame with locals := frame.locals.upd 2 (.int IntTy.u32 0) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.f64 0) }
  have hc2 : StepCall p frame (.const 2 (.int IntTy.u32 0)) .normal s1 := StepCall.lift StepF.const
  have hc3 : StepCall p s1 (.const 3 (.f64 0)) .normal s2 := StepCall.lift StepF.const
  have hj : StepCall p s2 (.jump 1) (.jump 1) s2 := StepCall.lift StepF.jump
  obtain ⟨sF, hrun, hmem⟩ := area2dF_loop p pb po n P2 hn32 hlen n 0 0 s2 (by omega)
    (by simp [s2, s1, Locals.upd, hf0]) (by simp [s2, s1, Locals.upd, hf1])
    (by simp [s2, s1, Locals.upd]) (by simp [s2, Locals.upd])
    (by simpa [s2, s1, frame] using hm) (by simpa [s2, s1, frame] using hro)
  have hbody : BlockRunsCall p frame area2dFFunc 0
      (.ret (some (.f64 (area2dSpecF P2 po n)))) sF :=
    BlockRunsCall.jump (s' := s2)
      (by
        simp only [area2dFFunc, Func.block]
        exact RunsCall.step hc2 (RunsCall.step hc3 (RunsCall.stop (rest := []) hj (by simp))))
      hrun
  have hstep := StepCall.callSome (p := p) (dst := dst) (f := fA) (args := #[rp, rn])
    (vs := vs) (fn := area2dFFunc) (v := .f64 (area2dSpecF P2 po n)) (s' := sF)
    (by simp [readArgs, vs, hp, hn]) hfun rfl hbody
  have hmem' : sF.mem = s.mem := by simpa [s2, s1, frame] using hmem
  simpa [hmem'] using hstep

end Obj.C0
