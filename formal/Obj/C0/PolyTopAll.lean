import Obj.C0.ShiftAppend

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-- Appended shifted n3 chain, preserving the base program's proof. -/
def appendedN3b : Prog := n3CallableProg.map (shiftFunc p2off)

def n4offb : Nat := polyTopProg.size + appendedN3b.size

def appendedN4b : Prog := n4CallableProg.map (shiftFunc n4offb)

def polyTopProgAll : Prog := polyTopProg ++ appendedN3b ++ appendedN4b

def fid_n3All : Nat := p2off + n3FullProg.size
def fid_n4All : Nat := n4offb + n4TopProg.size

def polyTopFuncAll : Func where
  params := polyTopFunc.params ++ #[7, 8, 9]
  entry := polyTopFunc.entry
  blocks := (polyTopFunc.blocks.set 3
    ([.mov 30 6, .mov 2 7, .call none fid_n4All n4TopFunc.params, .ret none].toArray)).set 5
    ([.mov 30 9, .mov 2 8, .call none fid_n3All n3FullFunc.params, .ret none].toArray)

def polyTopProgAllF : Prog := polyTopProgAll ++ #[polyTopFuncAll]

theorem hp_n3 :
    ∀ f fn, Prog.getFunc n3CallableProg f = some fn →
      ∀ l i, i ∈ Func.block fn l → NoCallIndInstr i := by
  intro f fn hf l i hi
  rw [Prog.getFunc] at hf
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hf
  unfold NoCallIndInstr
  have hfB : noCallIndFuncB fn = true := by
    rw [← hget]
    simpa using noCallIndProgB_func (p := n3CallableProg) noCallInd_n3Callable hlt
  by_cases hl : l < fn.blocks.size
  · exact noCallIndFuncB_instr hfB hl hi
  · have hb : Func.block fn l = [] := by
      simp [Func.block, Nat.not_lt.mp hl]
    rw [hb] at hi; simp at hi

theorem appendedN3b_getFunc (f : Nat) :
    Prog.getFunc appendedN3b f =
      (Prog.getFunc n3CallableProg f).map (shiftFunc p2off) := by
  simp [appendedN3b, Prog.getFunc, Array.getElem?_map]

theorem n3CallableProg_getFunc_n3Full :
    Prog.getFunc n3CallableProg fid_n3Callable = some n3FullFunc := by
  simp [n3CallableProg, fid_n3Callable, Prog.getFunc]

theorem hpfn_n3 :
    ∀ l i, i ∈ Func.block n3FullFunc l → NoCallIndInstr i := by
  intro l i hi
  exact hp_n3 fid_n3Callable n3FullFunc n3CallableProg_getFunc_n3Full l i hi

theorem n3_call_shifted {s sF : State}
    (hstep : StepCall n3CallableProg s
      (.call none fid_n3Callable n3FullFunc.params) .normal sF) :
    StepCall polyTopProgAll s
      (.call none (p2off + fid_n3Callable) n3FullFunc.params) .normal sF := by
  cases hstep with
  | lift hf => cases hf
  | callNone hargs hf hlen hbody =>
      have hf' := hf
      have hnf : Prog.getFunc n3CallableProg fid_n3Callable = some n3FullFunc :=
        n3CallableProg_getFunc_n3Full
      rw [hnf] at hf
      cases hf
      exact StepCall.callNone hargs
        (by
          have hbase : Prog.getFunc appendedN3b fid_n3Callable =
              some (shiftFunc p2off n3FullFunc) := by
            rw [appendedN3b_getFunc, n3CallableProg_getFunc_n3Full]; rfl
          have hmid := getFunc_append_shift (p := polyTopProg) (q := appendedN3b) hbase
          have hglob : Prog.getFunc polyTopProgAll (p2off + fid_n3Callable) =
              some (shiftFunc p2off n3FullFunc) := by
            apply getFunc_append_left (p := polyTopProg ++ appendedN3b) (q := appendedN4b)
            · simp [polyTopProgAll, polyTopProg, p2off, appendedN3b, fid_n3Callable, n3CallableProg]
            · simpa [p2off] using hmid
          exact hglob)
        (by simpa [shiftFunc] using hlen)
        (by
          have := blockRunsCall_shiftAppend (p := n3CallableProg)
            (q := polyTopProg) hp_n3 hpfn_n3 hbody
          apply blockRunsCall_weaken_append (p := polyTopProg ++ appendedN3b) (q := appendedN4b)
          simpa [polyTopProgAll, appendedN3b, shiftFunc, p2off] using this)

theorem n4_call_shifted_all {s sF : State}
    (hstep : StepCall n4CallableProg s
      (.call none fid_n4Callable n4TopFunc.params) .normal sF) :
    StepCall polyTopProgAll s
      (.call none (n4offb + fid_n4Callable) n4TopFunc.params) .normal sF := by
  cases hstep with
  | lift hf => cases hf
  | callNone hargs hf hlen hbody =>
      have hf' := hf
      have hnf : Prog.getFunc n4CallableProg fid_n4Callable = some n4TopFunc := by
        simpa [fid_n4Callable] using n4CallableProg_getFunc_n4TopFunc
      rw [hnf] at hf
      cases hf
      exact StepCall.callNone hargs
        (by
          have := getFunc_shiftAppend n4CallableProg (polyTopProg ++ appendedN3b)
            fid_n4Callable n4TopFunc hf'
          simpa [polyTopProgAll, n4offb, appendedN4b, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (by simpa [shiftFunc] using hlen)
        (by
          have := blockRunsCall_shiftAppend (p := n4CallableProg)
            (q := polyTopProg ++ appendedN3b) hp_n4 hpfn_n4 hbody
          simpa [polyTopProgAll, n4offb, appendedN4b, shiftFunc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)

theorem polyTopProgAllF_preserves :
    polyTopProgAllF.take polyTopProg.size = polyTopProg := by
  simp [polyTopProgAllF, polyTopProgAll]

theorem polyTopProgAllF_getFunc_polyTop :
    Prog.getFunc polyTopProgAllF fid_polyTop = some polyTopFunc := by
  have h1 : Prog.getFunc polyTopProgAll fid_polyTop = some polyTopFunc := by
    have hb : fid_polyTop < polyTopProg.size := by
      simp [polyTopProg, polyDispatchProg, fid_polyTop]
    have h := getFunc_append_left (p := polyTopProg) (q := appendedN3b ++ appendedN4b)
      hb fid_polyTop_correct
    simpa [polyTopProgAll] using h
  have hb2 : fid_polyTop < polyTopProgAll.size := by
    simp [polyTopProgAll, polyTopProg, polyDispatchProg, fid_polyTop]; omega
  exact getFunc_append_left (p := polyTopProgAll) (q := #[polyTopFuncAll]) hb2 h1

def fid_polyTopAll : Nat := polyTopProgAll.size

theorem fid_polyTopAll_correct :
    Prog.getFunc polyTopProgAllF fid_polyTopAll = some polyTopFuncAll := by
  simp [polyTopProgAllF, fid_polyTopAll, Prog.getFunc]

theorem polyTopFuncAll_block3 :
    Func.block polyTopFuncAll 3 =
      [.mov 30 6, .mov 2 7, .call none fid_n4All n4TopFunc.params, .ret none] := by
  simp [polyTopFuncAll, Func.block]
theorem polyTopFuncAll_block5 :
    Func.block polyTopFuncAll 5 =
      [.mov 30 9, .mov 2 8, .call none fid_n3All n3FullFunc.params, .ret none] := by
  simp [polyTopFuncAll, Func.block]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_4_block3
    (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block) (k eps : Nat)
    (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (h6 : s.locals 6 = some (.f64 eps))
    (h7 : s.locals 7 = some (.ptr rb rof))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7))
    (h40 : s.locals 40 = some (.f64 p0)) (h41 : s.locals 41 = some (.f64 p1))
    (h42 : s.locals 42 = some (.f64 p2)) (h43 : s.locals 43 = some (.f64 p3))
    (h44 : s.locals 44 = some (.f64 p4)) (h45 : s.locals 45 = some (.f64 p5))
    (h46 : s.locals 46 = some (.f64 p6)) (h47 : s.locals 47 = some (.f64 p7))
    (h48 : s.locals 48 = some (.f64 p8)) (h49 : s.locals 49 = some (.f64 p9))
    (h50 : s.locals 50 = some (.f64 p10)) (h51 : s.locals 51 = some (.f64 p11))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hd0 : convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 0 ∨
           convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 1)
    (hd1 : convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 0 ∨
           convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 1)
    (ht : diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 0 ∨
          diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 1)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb) (hro : s.ro = false) :
    ∃ sF, RunsCall polyTopProgAll s (Func.block polyTopFuncAll 3) (.ret none) sF ∧
      sF.mem ob = some (n4OutO O oo k q0 q1 q2 q3 q4 q5 q6 q7 eps p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) ∧
      sF.mem kb = some (n4OutK K ko k) ∧
      sF.mem rb = some (n4OutR R rof q0 q1 q2 q3 q4 q5 q6 q7 eps) := by
  let u1 := { s with locals := s.locals.upd 30 (.f64 eps) }
  have hm1 : StepCall polyTopProgAll s (.mov 30 6) .normal u1 :=
    StepCall.lift (StepF.mov h6)
  let u2 := { u1 with locals := u1.locals.upd 2 (.ptr rb rof) }
  have hm2 : StepCall polyTopProgAll u1 (.mov 2 7) .normal u2 :=
    StepCall.lift (StepF.mov h7)
  obtain ⟨sB, hCallBase, hOf, hKf, hRf⟩ :=
    n4_full_call u2 ob oo kb ko rb rof O K R k eps
      q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      h0 h1 (by simpa [u2, u1, Locals.upd] using h7)
      (by simpa [u2, u1, Locals.upd] using h10) (by simpa [u2, u1, Locals.upd] using h11)
      (by simpa [u2, u1, Locals.upd] using h12) (by simpa [u2, u1, Locals.upd] using h13)
      (by simpa [u2, u1, Locals.upd] using h14) (by simpa [u2, u1, Locals.upd] using h15)
      (by simpa [u2, u1, Locals.upd] using h16) (by simpa [u2, u1, Locals.upd] using h17)
      (by simpa [u2, u1, Locals.upd] using h40) (by simpa [u2, u1, Locals.upd] using h41)
      (by simpa [u2, u1, Locals.upd] using h42) (by simpa [u2, u1, Locals.upd] using h43)
      (by simpa [u2, u1, Locals.upd] using h44) (by simpa [u2, u1, Locals.upd] using h45)
      (by simpa [u2, u1, Locals.upd] using h46) (by simpa [u2, u1, Locals.upd] using h47)
      (by simpa [u2, u1, Locals.upd] using h48) (by simpa [u2, u1, Locals.upd] using h49)
      (by simpa [u2, u1, Locals.upd] using h50) (by simpa [u2, u1, Locals.upd] using h51)
      (by simpa [u2, u1, Locals.upd] using h6)
      hO hK hR hload hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff hd0 hd1 ht
      hneOK hneOR hneKR (by simpa [u2, u1] using hro)
  have hCall := n4_call_shifted_all hCallBase
  have hret : StepCall polyTopProgAll sB (.ret none) (.ret none) sB :=
    StepCall.lift StepF.retNone
  refine ⟨sB, ?_, ?_, ?_, ?_⟩
  · rw [polyTopFuncAll_block3]
    exact RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.step hCall (RunsCall.stop (rest := []) hret (by simp))))
  · simpa using hOf
  · simpa using hKf
  · simpa using hRf

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_3_block5
    (s : State) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k : Nat)
    (h8 : s.locals 8 = some (.ptr wb wo))
    (h9 : s.locals 9 = some (.ptr rb rof))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    ∃ sF, RunsCall polyTopProgAll s (Func.block polyTopFuncAll 5) (.ret none) sF ∧
      sF.mem ob = some (n3OutO O oo k) ∧ sF.mem kb = some (n3OutK K ko k) ∧
      sF.mem rb = some (n3OutR R W rof wo) := by
  let u1 := { s with locals := s.locals.upd 30 (.ptr rb rof) }
  have hm1 : StepCall polyTopProgAll s (.mov 30 9) .normal u1 :=
    StepCall.lift (StepF.mov h9)
  let u2 := { u1 with locals := u1.locals.upd 2 (.ptr wb wo) }
  have hm2 : StepCall polyTopProgAll u1 (.mov 2 8) .normal u2 :=
    StepCall.lift (StepF.mov h8)
  obtain ⟨sB, hCallBase, hOf, hKf, hRf⟩ :=
    n3_full_call_exact u2 ob oo kb ko wb wo rb rof O K R W k
      h0 h1 (by simpa [u2, u1, Locals.upd] using h8)
      (by simpa [u2, u1, Locals.upd] using h9)
      hO hK hR hW hload hWlen hb0 hb1 hb2 hbk hRoff hneOK hneOR hneKR
      (by simpa [u2, u1] using hro)
  have hCall := n3_call_shifted hCallBase
  have hret : StepCall polyTopProgAll sB (.ret none) (.ret none) sB :=
    StepCall.lift StepF.retNone
  refine ⟨sB, ?_, ?_, ?_, ?_⟩
  · rw [polyTopFuncAll_block5]
    exact RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.step hCall (RunsCall.stop (rest := []) hret (by simp))))
  · simpa using hOf
  · simpa using hKf
  · simpa using hRf

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_4_all
    (s : State) (n : Nat) (ob oo kb ko rb rof : Nat) (O K R : Block) (k eps : Nat)
    (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 4)
    (h6 : s.locals 6 = some (.f64 eps))
    (h7 : s.locals 7 = some (.ptr rb rof))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7))
    (h40 : s.locals 40 = some (.f64 p0)) (h41 : s.locals 41 = some (.f64 p1))
    (h42 : s.locals 42 = some (.f64 p2)) (h43 : s.locals 43 = some (.f64 p3))
    (h44 : s.locals 44 = some (.f64 p4)) (h45 : s.locals 45 = some (.f64 p5))
    (h46 : s.locals 46 = some (.f64 p6)) (h47 : s.locals 47 = some (.f64 p7))
    (h48 : s.locals 48 = some (.f64 p8)) (h49 : s.locals 49 = some (.f64 p9))
    (h50 : s.locals 50 = some (.f64 p10)) (h51 : s.locals 51 = some (.f64 p11))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hd0 : convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 0 ∨
           convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 1)
    (hd1 : convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 0 ∨
           convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 1)
    (ht : diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 0 ∨
          diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 1)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall polyTopProgAll s polyTopFuncAll 0 (.ret none) sF ∧
      sF.mem ob = some (n4OutO O oo k q0 q1 q2 q3 q4 q5 q6 q7 eps p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) ∧
      sF.mem kb = some (n4OutK K ko k) ∧
      sF.mem rb = some (n4OutR R rof q0 q1 q2 q3 q4 q5 q6 q7 eps) := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, hloc1⟩ :=
    poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD, hD2, hmemD, hroD, h30D, hloc2⟩ :=
    poly_dispatch_4 sD1 n (by simpa [h30D1] using h30) hn
  have hD1' : RunsCall polyTopProgAll s (Func.block polyTopFuncAll 0) (.jump 2) sD1 := by
    have := runsCall_weaken_append (p := polyDispatchProg)
      (q := #[polyTopFunc] ++ appendedN3b ++ appendedN4b) hD1
    simpa [polyTopProgAll, polyTopProg, polyTopFuncAll, polyTopFunc, polyDispatchFunc, Func.block] using this
  have hD2' : RunsCall polyTopProgAll sD1 (Func.block polyTopFuncAll 2) (.jump 3) sD := by
    have := runsCall_weaken_append (p := polyDispatchProg)
      (q := #[polyTopFunc] ++ appendedN3b ++ appendedN4b) hD2
    simpa [polyTopProgAll, polyTopProg, polyTopFuncAll, polyTopFunc, polyDispatchFunc, Func.block] using this
  obtain ⟨sF, hrun3, hOf, hKf, hRf⟩ :=
    poly_top_4_block3 sD ob oo kb ko rb rof O K R k eps
      q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      (by rw [hloc2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6)
      (by rw [hloc2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7)
      (by rw [hloc2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
      (by rw [hloc2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
      (by rw [hloc2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10)
      (by rw [hloc2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h11)
      (by rw [hloc2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
      (by rw [hloc2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
      (by rw [hloc2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
      (by rw [hloc2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15)
      (by rw [hloc2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h16)
      (by rw [hloc2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h17)
      (by rw [hloc2 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h40)
      (by rw [hloc2 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h41)
      (by rw [hloc2 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h42)
      (by rw [hloc2 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h43)
      (by rw [hloc2 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h44)
      (by rw [hloc2 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h45)
      (by rw [hloc2 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h46)
      (by rw [hloc2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h47)
      (by rw [hloc2 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h48)
      (by rw [hloc2 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h49)
      (by rw [hloc2 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h50)
      (by rw [hloc2 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hloc1 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h51)
      (by rw [hmemD, hmemD1]; exact hO)
      (by rw [hmemD, hmemD1]; exact hK)
      (by rw [hmemD, hmemD1]; exact hR)
      (by simpa [hmemD, hmemD1] using hload)
      hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff hd0 hd1 ht hneOK hneOR hneKR
      (by rw [hroD, hroD1]; exact hro)
  refine ⟨sF, ?_, hOf, hKf, hRf⟩
  exact BlockRunsCall.jump hD1' (BlockRunsCall.jump hD2' (BlockRunsCall.ret hrun3))

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_3_all
    (s : State) (n : Nat) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 3)
    (h8 : s.locals 8 = some (.ptr wb wo))
    (h9 : s.locals 9 = some (.ptr rb rof))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall polyTopProgAll s polyTopFuncAll 0 (.ret none) sF ∧
      sF.mem ob = some (n3OutO O oo k) ∧ sF.mem kb = some (n3OutK K ko k) ∧
      sF.mem rb = some (n3OutR R W rof wo) := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, hloc1⟩ :=
    poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmemD2, hroD2, h30D2, hloc2⟩ :=
    poly_dispatch_ne4 sD1 n (by rw [h30D1]; exact h30) (by omega : n ≠ 4)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc : StepCall polyTopProgAll sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 1) }
  have heq : StepCall polyTopProgAll u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · subst n
      simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall polyTopProgAll u2 (.branch 25 5 6) (.jump 5) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall polyTopProgAll sD2 (Func.block polyTopFuncAll 4) (.jump 5) u2 := by
    rw [show Func.block polyTopFuncAll 4 = [.const 24 (.int IntTy.u32 3),
      .bin 25 .eq (some IntTy.u32) 30 24, .branch 25 5 6] by simp [polyTopFuncAll, polyTopFunc, Func.block]]
    exact RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hD1' : RunsCall polyTopProgAll s (Func.block polyTopFuncAll 0) (.jump 2) sD1 := by
    have := runsCall_weaken_append (p := polyDispatchProg)
      (q := #[polyTopFunc] ++ appendedN3b ++ appendedN4b) hD1
    simpa [polyTopProgAll, polyTopProg, polyTopFuncAll, polyTopFunc, polyDispatchFunc, Func.block] using this
  have hD2' : RunsCall polyTopProgAll sD1 (Func.block polyTopFuncAll 2) (.jump 4) sD2 := by
    have := runsCall_weaken_append (p := polyDispatchProg)
      (q := #[polyTopFunc] ++ appendedN3b ++ appendedN4b) hD2
    simpa [polyTopProgAll, polyTopProg, polyTopFuncAll, polyTopFunc, polyDispatchFunc, Func.block] using this
  obtain ⟨sF, hrun5, hOf, hKf, hRf⟩ :=
    poly_top_3_block5 u2 ob oo kb ko wb wo rb rof O K R W k
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8))
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9))
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0))
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1))
      (by rw [hmemD2, hmemD1]; exact hO) (by rw [hmemD2, hmemD1]; exact hK)
      (by rw [hmemD2, hmemD1]; exact hR) (by rw [hmemD2, hmemD1]; exact hW)
      (by rw [show u2.mem = s.mem by simp [u2, u1, hmemD2, hmemD1]]; simpa [hmemD2, hmemD1] using hload) hWlen hb0 hb1 hb2 hbk hRoff
      hneOK hneOR hneKR (by rw [hroD2, hroD1]; exact hro)
  refine ⟨sF, ?_, hOf, hKf, hRf⟩
  exact BlockRunsCall.jump hD1' (BlockRunsCall.jump hD2'
    (BlockRunsCall.jump hD3 (BlockRunsCall.ret hrun5)))

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Hypotheses of the n = 3 branch (`poly_top_3_all`). -/
structure PolyCtx3 (s : State) (n : Nat) where
  ob : Nat
  oo : Nat
  kb : Nat
  ko : Nat
  rb : Nat
  rof : Nat
  wb : Nat
  wo : Nat
  O : Block
  K : Block
  R : Block
  W : Block
  k : Nat
  h30 : s.locals 30 = some (.int IntTy.u32 n)
  h8 : s.locals 8 = some (.ptr wb wo)
  h9 : s.locals 9 = some (.ptr rb rof)
  h0 : s.locals 0 = some (.ptr ob oo)
  h1 : s.locals 1 = some (.ptr kb ko)
  hO : s.mem ob = some O
  hK : s.mem kb = some K
  hR : s.mem rb = some R
  hW : s.mem wb = some W
  hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k)
  hWlen : wo + 48 ≤ W.length
  hb0k : oo + emitI k * 4 + 4 ≤ O.length
  hb1k : oo + emitI1 k * 4 + 4 ≤ O.length
  hb2k : oo + emitI2 k * 4 + 4 ≤ O.length
  hbk : ko + 4 ≤ K.length
  hRoff : rof + 12 + 4 ≤ R.length
  hne : ob ≠ kb
  hneOR : ob ≠ rb
  hneKR : kb ≠ rb
  hro : s.ro = false

/-- Hypotheses of the n = 4 branch (`poly_top_4_all`). -/
structure PolyCtx4 (s : State) (n : Nat) where
  ob : Nat
  oo : Nat
  kb : Nat
  ko : Nat
  rb : Nat
  rof : Nat
  O : Block
  K : Block
  R : Block
  eps : Nat
  k : Nat
  h30 : s.locals 30 = some (.int IntTy.u32 n)
  h6 : s.locals 6 = some (.f64 eps)
  h7 : s.locals 7 = some (.ptr rb rof)
  h0 : s.locals 0 = some (.ptr ob oo)
  h1 : s.locals 1 = some (.ptr kb ko)
  hq10 : s.locals 10 = some (.f64 0)
  hq11 : s.locals 11 = some (.f64 0)
  hq12 : s.locals 12 = some (.f64 0)
  hq13 : s.locals 13 = some (.f64 0)
  hq14 : s.locals 14 = some (.f64 0)
  hq15 : s.locals 15 = some (.f64 0)
  hq16 : s.locals 16 = some (.f64 0)
  hq17 : s.locals 17 = some (.f64 0)
  hp40 : s.locals 40 = some (.f64 0)
  hp41 : s.locals 41 = some (.f64 0)
  hp42 : s.locals 42 = some (.f64 0)
  hp43 : s.locals 43 = some (.f64 0)
  hp44 : s.locals 44 = some (.f64 0)
  hp45 : s.locals 45 = some (.f64 0)
  hp46 : s.locals 46 = some (.f64 0)
  hp47 : s.locals 47 = some (.f64 0)
  hp48 : s.locals 48 = some (.f64 0)
  hp49 : s.locals 49 = some (.f64 0)
  hp50 : s.locals 50 = some (.f64 0)
  hp51 : s.locals 51 = some (.f64 0)
  hO : s.mem ob = some O
  hK : s.mem kb = some K
  hR : s.mem rb = some R
  hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k)
  hb0k : oo + emitI k * 4 + 4 ≤ O.length
  hb1k : oo + emitI1 k * 4 + 4 ≤ O.length
  hb2k : oo + emitI2 k * 4 + 4 ≤ O.length
  hb0k' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length
  hb1k' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length
  hb2k' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length
  hbk : ko + 4 ≤ K.length
  hk1lt : emitKN k < 2 ^ 32
  hRoff : rof + 12 + 4 ≤ R.length
  hd0 : convexDecision (orient2d 0 0 0 0 0 0) (orient2d 0 0 0 0 0 0) eps = 0 ∨
        convexDecision (orient2d 0 0 0 0 0 0) (orient2d 0 0 0 0 0 0) eps = 1
  hd1 : convexDecision (orient2d 0 0 0 0 0 0) (orient2d 0 0 0 0 0 0) eps = 0 ∨
        convexDecision (orient2d 0 0 0 0 0 0) (orient2d 0 0 0 0 0 0) eps = 1
  ht : diagTie 0 0 0 0 0 0 0 0 0 0 0 0 = 0 ∨ diagTie 0 0 0 0 0 0 0 0 0 0 0 0 = 1
  hne : ob ≠ kb
  hneOR : ob ≠ rb
  hneKR : kb ≠ rb
  hro : s.ro = false

/-- Per-branch hypotheses.  The branches use *different* register types (e.g. `12` is a
`u32` for n >= 5 but an `f64` temporary for n = 4), so the contexts are separate
implications rather than one conjoined structure (which was unsatisfiable). -/
structure PolyCtxAll (s : State) (n : Nat) where
  c0 : n < 3 → s.locals 30 = some (.int IntTy.u32 n)
  c3 : n = 3 → PolyCtx3 s n
  c4 : n = 4 → PolyCtx4 s n
  c5 : 5 ≤ n → PolyMemCtx s n

theorem polyTopFuncAll_block0 : Func.block polyTopFuncAll 0 = Func.block polyTopFunc 0 := by
  simp [polyTopFuncAll, Func.block]
theorem polyTopFuncAll_block1 : Func.block polyTopFuncAll 1 = Func.block polyTopFunc 1 := by
  simp [polyTopFuncAll, Func.block]
theorem polyTopFuncAll_block2 : Func.block polyTopFuncAll 2 = Func.block polyTopFunc 2 := by
  simp [polyTopFuncAll, Func.block]
theorem polyTopFuncAll_block4 : Func.block polyTopFuncAll 4 = Func.block polyTopFunc 4 := by
  simp [polyTopFuncAll, Func.block]
theorem polyTopFuncAll_block6 : Func.block polyTopFuncAll 6 = Func.block polyTopFunc 6 := by
  simp [polyTopFuncAll, Func.block]

/-- Single-entry top-level refinement: every range of `n` runs `polyTopFuncAll`
in `polyTopProgAll`, and the n = 3 / n = 4 branches state the exact emitted
`O`, `K` and status (`R`) blocks. -/
theorem poly_top_refines_single (s : State) (n : Nat) (call : PolyCtxAll s n) :
    (n < 3 → ∃ sF, BlockRunsCall polyTopProgAll s polyTopFuncAll 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro) ∧
    (∀ hn : n = 3, ∃ sF, BlockRunsCall polyTopProgAll s polyTopFuncAll 0 (.ret none) sF ∧
      sF.mem (call.c3 hn).ob = some (n3OutO (call.c3 hn).O (call.c3 hn).oo (call.c3 hn).k) ∧
      sF.mem (call.c3 hn).kb = some (n3OutK (call.c3 hn).K (call.c3 hn).ko (call.c3 hn).k) ∧
      sF.mem (call.c3 hn).rb = some (n3OutR (call.c3 hn).R (call.c3 hn).W (call.c3 hn).rof (call.c3 hn).wo)) ∧
    (∀ hn : n = 4, ∃ sF, BlockRunsCall polyTopProgAll s polyTopFuncAll 0 (.ret none) sF ∧
      sF.mem (call.c4 hn).ob = some (n4OutO (call.c4 hn).O (call.c4 hn).oo (call.c4 hn).k 0 0 0 0 0 0 0 0 (call.c4 hn).eps
        0 0 0 0 0 0 0 0 0 0 0 0) ∧
      sF.mem (call.c4 hn).kb = some (n4OutK (call.c4 hn).K (call.c4 hn).ko (call.c4 hn).k) ∧
      sF.mem (call.c4 hn).rb = some (n4OutR (call.c4 hn).R (call.c4 hn).rof 0 0 0 0 0 0 0 0 (call.c4 hn).eps)) ∧
    (∀ hn : 5 ≤ n, ∃ sF, BlockRunsCall polyTopProgAll s polyTopFuncAll 0 (.ret none) sF ∧
      sF.ro = s.ro ∧ sF.mem (call.c5 hn).kb = some (kFold (call.c5 hn).K (call.c5 hn).ko (n - 2)) ∧
      Memory.load sF.mem (.int IntTy.u32) (.ptr (call.c5 hn).kb (call.c5 hn).ko) =
        .ok (.int IntTy.u32 (n - 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn
    obtain ⟨sF, hrun, hmem, hro⟩ :=
      poly_top_lt3_gen polyTopFuncAll polyTopFuncAll_block0 polyTopFuncAll_block1
        polyTopFuncAll_block2 polyTopFuncAll_block4 polyTopFuncAll_block6 s n (call.c0 hn) hn
    refine ⟨sF, ?_, hmem, hro⟩
    have h := blockRunsCall_weaken_append (p := polyTopProg) (q := appendedN3b ++ appendedN4b) hrun
    simpa only [polyTopProgAll, ← Array.append_assoc] using h
  · intro hn3
    let c := call.c3 hn3
    exact poly_top_3_all s n c.ob c.oo c.kb c.ko c.wb c.wo c.rb c.rof c.O c.K c.R c.W c.k
        c.h30 hn3 c.h8 c.h9 c.h0 c.h1 c.hO c.hK c.hR c.hW c.hload c.hWlen
        c.hb0k c.hb1k c.hb2k c.hbk c.hRoff c.hne c.hneOR c.hneKR c.hro
  · intro hn4
    let c := call.c4 hn4
    exact poly_top_4_all s n c.ob c.oo c.kb c.ko c.rb c.rof c.O c.K c.R c.k c.eps
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
        c.h30 hn4 c.h6 c.h7 c.h0 c.h1
        c.hq10 c.hq11 c.hq12 c.hq13 c.hq14 c.hq15 c.hq16 c.hq17
        c.hp40 c.hp41 c.hp42 c.hp43 c.hp44 c.hp45 c.hp46 c.hp47 c.hp48 c.hp49 c.hp50 c.hp51
        c.hO c.hK c.hR c.hload c.hb0k c.hb1k c.hb2k c.hb0k' c.hb1k' c.hb2k'
        c.hbk c.hk1lt c.hRoff c.hd0 c.hd1 c.ht
        c.hne c.hneOR c.hneKR c.hro
  · intro hn5
    let c := call.c5 hn5
    obtain ⟨sF, hrun, hro, hk, hload, hob, hlen⟩ :=
      poly_top_ge5_gen polyTopFuncAll polyTopFuncAll_block0 polyTopFuncAll_block1
        polyTopFuncAll_block2 polyTopFuncAll_block4 polyTopFuncAll_block6 s n
        c hn5
    refine ⟨sF, ?_, hro, hk, hload⟩
    have h := blockRunsCall_weaken_append (p := polyTopProg) (q := appendedN3b ++ appendedN4b) hrun
    simpa only [polyTopProgAll, ← Array.append_assoc] using h

end Obj.C0
