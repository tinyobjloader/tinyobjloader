import Obj.C0.PolyTopTotal
import Obj.C0.PolyTopAll

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # Unified wired capstone (all n)

`polyTopWFuncAll` is `polyTopWFunc` with blocks 3/5 wired to the shifted n4/n3
callables (as `polyTopFuncAll` does for `polyTopFunc`), appended to
`polyTopWProg`.  This gives one entry theorem `poly_top_total` covering
`n < 3`, `n = 3`, `n = 4`, and `5 ≤ n ≤ 2^31`, with the n >= 5 branch using the
total wired run2d (`run2d_wired_total`). -/

def w3off : Nat := polyTopWProg.size

def appendedN3w : Prog := n3CallableProg.map (shiftFunc w3off)

def w4off : Nat := polyTopWProg.size + appendedN3w.size

def appendedN4w : Prog := n4CallableProg.map (shiftFunc w4off)

def polyTopWProgAll : Prog := polyTopWProg ++ appendedN3w ++ appendedN4w

def fid_n3W : Nat := w3off + n3FullProg.size
def fid_n4W : Nat := w4off + n4TopProg.size

def polyTopWFuncAll : Func where
  params := polyTopWFunc.params ++ #[7, 8, 9]
  entry := polyTopWFunc.entry
  blocks := (polyTopWFunc.blocks.set 3
    ([.mov 30 6, .mov 2 7, .call none fid_n4W n4TopFunc.params, .ret none].toArray)).set 5
    ([.mov 30 9, .mov 2 8, .call none fid_n3W n3FullFunc.params, .ret none].toArray)

def polyTopWProgAllF : Prog := polyTopWProgAll ++ #[polyTopWFuncAll]

theorem appendedN3w_getFunc (f : Nat) :
    Prog.getFunc appendedN3w f =
      (Prog.getFunc n3CallableProg f).map (shiftFunc w3off) := by
  simp [appendedN3w, Prog.getFunc, Array.getElem?_map]

theorem appendedN4w_getFunc (f : Nat) :
    Prog.getFunc appendedN4w f =
      (Prog.getFunc n4CallableProg f).map (shiftFunc w4off) := by
  simp [appendedN4w, Prog.getFunc, Array.getElem?_map]

theorem n3_call_shifted_w {s sF : State}
    (hstep : StepCall n3CallableProg s
      (.call none fid_n3Callable n3FullFunc.params) .normal sF) :
    StepCall polyTopWProgAll s
      (.call none (w3off + fid_n3Callable) n3FullFunc.params) .normal sF := by
  cases hstep with
  | lift hf => cases hf
  | callNone hargs hf hlen hbody =>
      have hnf : Prog.getFunc n3CallableProg fid_n3Callable = some n3FullFunc :=
        n3CallableProg_getFunc_n3Full
      rw [hnf] at hf
      cases hf
      exact StepCall.callNone hargs
        (by
          have hbase : Prog.getFunc appendedN3w fid_n3Callable =
              some (shiftFunc w3off n3FullFunc) := by
            rw [appendedN3w_getFunc, n3CallableProg_getFunc_n3Full]; rfl
          have hmid := getFunc_append_shift (p := polyTopWProg) (q := appendedN3w) hbase
          have hglob : Prog.getFunc polyTopWProgAll (w3off + fid_n3Callable) =
              some (shiftFunc w3off n3FullFunc) := by
            have hlt : w3off + fid_n3Callable < (polyTopWProg ++ appendedN3w).size := by
              unfold w3off fid_n3Callable appendedN3w n3CallableProg
              simp
            exact getFunc_append_left (p := polyTopWProg ++ appendedN3w) (q := appendedN4w) hlt
              (by simpa [w3off] using hmid)
          exact hglob)
        (by simpa [shiftFunc] using hlen)
        (by
          have := blockRunsCall_shiftAppend (p := n3CallableProg)
            (q := polyTopWProg) hp_n3 hpfn_n3 hbody
          apply blockRunsCall_weaken_append (p := polyTopWProg ++ appendedN3w) (q := appendedN4w)
          simpa [polyTopWProgAll, appendedN3w, shiftFunc, w3off] using this)

theorem n4_call_shifted_w {s sF : State}
    (hstep : StepCall n4CallableProg s
      (.call none fid_n4Callable n4TopFunc.params) .normal sF) :
    StepCall polyTopWProgAll s
      (.call none (w4off + fid_n4Callable) n4TopFunc.params) .normal sF := by
  cases hstep with
  | lift hf => cases hf
  | callNone hargs hf hlen hbody =>
      have hnf : Prog.getFunc n4CallableProg fid_n4Callable = some n4TopFunc := by
        simpa [fid_n4Callable] using n4CallableProg_getFunc_n4TopFunc
      rw [hnf] at hf
      cases hf
      exact StepCall.callNone hargs
        (by
          have := getFunc_shiftAppend n4CallableProg (polyTopWProg ++ appendedN3w)
            fid_n4Callable n4TopFunc hnf
          simpa [polyTopWProgAll, w4off, appendedN4w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (by simpa [shiftFunc] using hlen)
        (by
          have := blockRunsCall_shiftAppend (p := n4CallableProg)
            (q := polyTopWProg ++ appendedN3w) hp_n4 hpfn_n4 hbody
          simpa [polyTopWProgAll, w4off, appendedN4w, shiftFunc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)

theorem polyTopWFuncAll_block0 : Func.block polyTopWFuncAll 0 = Func.block polyTopWFunc 0 := by
  simp [polyTopWFuncAll, Func.block]
theorem polyTopWFuncAll_block1 : Func.block polyTopWFuncAll 1 = Func.block polyTopWFunc 1 := by
  simp [polyTopWFuncAll, Func.block]
theorem polyTopWFuncAll_block2 : Func.block polyTopWFuncAll 2 = Func.block polyTopWFunc 2 := by
  simp [polyTopWFuncAll, Func.block]
theorem polyTopWFuncAll_block4 : Func.block polyTopWFuncAll 4 = Func.block polyTopWFunc 4 := by
  simp [polyTopWFuncAll, Func.block]
theorem polyTopWFuncAll_block6 : Func.block polyTopWFuncAll 6 =
    [.call none fid_wired #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89],
     .ret none] := by
  simp [polyTopWFuncAll, polyTopWFunc, Func.block]
theorem polyTopWFuncAll_block3 :
    Func.block polyTopWFuncAll 3 =
      [.mov 30 6, .mov 2 7, .call none fid_n4W n4TopFunc.params, .ret none] := by
  simp [polyTopWFuncAll, Func.block]
theorem polyTopWFuncAll_block5 :
    Func.block polyTopWFuncAll 5 =
      [.mov 30 9, .mov 2 8, .call none fid_n3W n3FullFunc.params, .ret none] := by
  simp [polyTopWFuncAll, Func.block]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem polyW_ge3_w (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : 3 ≤ n) :
    ∃ sD, RunsCall polyTopWProgAll s (polyTopWFuncAll.block 0) (.jump 2) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  have hrunBase := polyW_ge3 s n h30 hn
  obtain ⟨sD, hrun, hmem, hro, h30D, hloc⟩ := hrunBase
  refine ⟨sD, ?_, hmem, hro, h30D, hloc⟩
  have h := runsCall_weaken_append (p := polyTopWProg) (q := appendedN3w ++ appendedN4w) hrun
  simpa only [polyTopWProgAll, ← Array.append_assoc, polyTopWFuncAll_block0] using h

theorem polyW_ne4_w (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n ≠ 4) :
    ∃ sD, RunsCall polyTopWProgAll s (polyTopWFuncAll.block 2) (.jump 4) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  obtain ⟨sD, hrun, hmem, hro, h30D, hloc⟩ := polyW_ne4 s n h30 hn
  refine ⟨sD, ?_, hmem, hro, h30D, hloc⟩
  have h := runsCall_weaken_append (p := polyTopWProg) (q := appendedN3w ++ appendedN4w) hrun
  simpa only [polyTopWProgAll, ← Array.append_assoc, polyTopWFuncAll_block2] using h

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_w_4_block3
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
    ∃ sF, RunsCall polyTopWProgAll s (Func.block polyTopWFuncAll 3) (.ret none) sF ∧
      sF.mem ob = some (n4OutO O oo k q0 q1 q2 q3 q4 q5 q6 q7 eps p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) ∧
      sF.mem kb = some (n4OutK K ko k) ∧
      sF.mem rb = some (n4OutR R rof q0 q1 q2 q3 q4 q5 q6 q7 eps) := by
  let u1 := { s with locals := s.locals.upd 30 (.f64 eps) }
  have hm1 : StepCall polyTopWProgAll s (.mov 30 6) .normal u1 :=
    StepCall.lift (StepF.mov h6)
  let u2 := { u1 with locals := u1.locals.upd 2 (.ptr rb rof) }
  have hm2 : StepCall polyTopWProgAll u1 (.mov 2 7) .normal u2 :=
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
  have hCall := n4_call_shifted_w hCallBase
  have hret : StepCall polyTopWProgAll sB (.ret none) (.ret none) sB :=
    StepCall.lift StepF.retNone
  refine ⟨sB, ?_, ?_, ?_, ?_⟩
  · rw [polyTopWFuncAll_block3]
    exact RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.step hCall (RunsCall.stop (rest := []) hret (by simp))))
  · simpa using hOf
  · simpa using hKf
  · simpa using hRf

theorem poly_top_w_3_block5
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
    ∃ sF, RunsCall polyTopWProgAll s (Func.block polyTopWFuncAll 5) (.ret none) sF ∧
      sF.mem ob = some (n3OutO O oo k) ∧ sF.mem kb = some (n3OutK K ko k) ∧
      sF.mem rb = some (n3OutR R W rof wo) := by
  let u1 := { s with locals := s.locals.upd 30 (.ptr rb rof) }
  have hm1 : StepCall polyTopWProgAll s (.mov 30 9) .normal u1 :=
    StepCall.lift (StepF.mov h9)
  let u2 := { u1 with locals := u1.locals.upd 2 (.ptr wb wo) }
  have hm2 : StepCall polyTopWProgAll u1 (.mov 2 8) .normal u2 :=
    StepCall.lift (StepF.mov h8)
  obtain ⟨sB, hCallBase, hOf, hKf, hRf⟩ :=
    n3_full_call_exact u2 ob oo kb ko wb wo rb rof O K R W k
      h0 h1 (by simpa [u2, u1, Locals.upd] using h8)
      (by simpa [u2, u1, Locals.upd] using h9)
      hO hK hR hW hload hWlen hb0 hb1 hb2 hbk hRoff hneOK hneOR hneKR
      (by simpa [u2, u1] using hro)
  have hCall := n3_call_shifted_w hCallBase
  have hret : StepCall polyTopWProgAll sB (.ret none) (.ret none) sB :=
    StepCall.lift StepF.retNone
  refine ⟨sB, ?_, ?_, ?_, ?_⟩
  · rw [polyTopWFuncAll_block5]
    exact RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.step hCall (RunsCall.stop (rest := []) hret (by simp))))
  · simpa using hOf
  · simpa using hKf
  · simpa using hRf

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_w_4_all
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
    ∃ sF, BlockRunsCall polyTopWProgAll s polyTopWFuncAll 0 (.ret none) sF ∧
      sF.mem ob = some (n4OutO O oo k q0 q1 q2 q3 q4 q5 q6 q7 eps p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) ∧
      sF.mem kb = some (n4OutK K ko k) ∧
      sF.mem rb = some (n4OutR R rof q0 q1 q2 q3 q4 q5 q6 q7 eps) := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, hloc1⟩ := polyW_ge3_w s n h30 (by omega)
  obtain ⟨sD, hD2, hmemD, hroD, h30D, hloc2⟩ : ∃ sD, RunsCall polyTopWProgAll sD1 (Func.block polyTopWFuncAll 2) (.jump 3) sD ∧
      sD.mem = sD1.mem ∧ sD.ro = sD1.ro ∧ sD.locals 30 = sD1.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → sD.locals r = sD1.locals r) := by
    have : n = 4 := hn
    subst this
    let u1 := { sD1 with locals := sD1.locals.upd 22 (.int IntTy.u32 4) }
    have hc : StepCall polyTopWProgAll sD1 (.const 22 (.int IntTy.u32 4)) .normal u1 :=
      StepCall.lift StepF.const
    let u2 := { u1 with locals := u1.locals.upd 23 (.int IntTy.i32 1) }
    have heq : StepCall polyTopWProgAll u1 (.bin 23 .eq (some IntTy.u32) 30 22) .normal u2 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 4) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 1)
      · simpa [u2, u1, Locals.upd] using (by rw [h30D1]; exact h30)
      · rfl
      · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
    have hbr : StepCall polyTopWProgAll u2 (.branch 23 3 4) (.jump 3) u2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · rfl
      · simp [Memory.truthy]
    let sD : State := u2
    exact ⟨sD, (by rw [polyTopWFuncAll_block2]; exact RunsCall.step hc (RunsCall.step heq
      (RunsCall.stop (rest := []) hbr (by simp)))), rfl, rfl, rfl,
      (by intro r h20 h21 h22 h23 h24 h25
          simp only [sD, u2, u1, Locals.upd]
          rw [hloc1 r h20 h21 h22 h23 h24 h25]
          simp only [h20, h21, h22, h23, h24, h25, if_false])⟩

  obtain ⟨sF, hrun3, hOf, hKf, hRf⟩ :=
    poly_top_w_4_block3 sD ob oo kb ko rb rof O K R k eps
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
  exact BlockRunsCall.jump hD1 (BlockRunsCall.jump hD2 (BlockRunsCall.ret hrun3))

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_w_3_all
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
    ∃ sF, BlockRunsCall polyTopWProgAll s polyTopWFuncAll 0 (.ret none) sF ∧
      sF.mem ob = some (n3OutO O oo k) ∧ sF.mem kb = some (n3OutK K ko k) ∧
      sF.mem rb = some (n3OutR R W rof wo) := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, hloc1⟩ := polyW_ge3_w s n h30 (by omega)
  obtain ⟨sD2, hD2, hmemD2, hroD2, h30D2, hloc2⟩ := polyW_ne4_w sD1 n (by rw [h30D1]; exact h30) (by omega : n ≠ 4)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc : StepCall polyTopWProgAll sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 1) }
  have heq : StepCall polyTopWProgAll u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · subst n
      simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall polyTopWProgAll u2 (.branch 25 5 6) (.jump 5) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall polyTopWProgAll sD2 (Func.block polyTopWFuncAll 4) (.jump 5) u2 := by
    rw [polyTopWFuncAll_block4]
    exact RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  obtain ⟨sF, hrun5, hOf, hKf, hRf⟩ :=
    poly_top_w_3_block5 u2 ob oo kb ko wb wo rb rof O K R W k
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8))
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9))
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0))
      (by simpa [u2, u1, Locals.upd] using (by rw [hloc2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hloc1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1))
      (by rw [hmemD2, hmemD1]; exact hO) (by rw [hmemD2, hmemD1]; exact hK)
      (by rw [hmemD2, hmemD1]; exact hR) (by rw [hmemD2, hmemD1]; exact hW)
      (by rw [show u2.mem = s.mem by simp [u2, u1, hmemD2, hmemD1]]; simpa [hmemD2, hmemD1] using hload) hWlen hb0 hb1 hb2 hbk hRoff
      hneOK hneOR hneKR (by rw [show u2.ro = s.ro by simp [u2, u1, hroD2, hroD1]]; exact hro)
  refine ⟨sF, ?_, hOf, hKf, hRf⟩
  exact BlockRunsCall.jump hD1 (BlockRunsCall.jump hD2
    (BlockRunsCall.jump hD3 (BlockRunsCall.ret hrun5)))

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

theorem poly_top_w_ge5 (s : State) (n : Nat)
    (ob oo kb ko nb no pb po p2b p2o rb ro flags mask : Nat) (O K N P P2 R : Block)
    (h30 : s.locals 30 = some (.int IntTy.u32 n))
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n)) (h3 : s.locals 3 = some (.int IntTy.u32 0))
    (h4 : s.locals 4 = some (.ptr nb no)) (h5 : s.locals 5 = some (.ptr pb po))
    (h6 : s.locals 6 = some (.ptr p2b p2o)) (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h13 : s.locals 13 = some (.int IntTy.u32 0)) (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h15 : s.locals 15 = some (.int IntTy.u32 0)) (h27 : s.locals 27 = some (.int IntTy.u32 0))
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (h60 : s.locals 60 = some (.int IntTy.u32 0)) (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 0)) (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h65 : s.locals 65 = some (.f64 0)) (h66 : s.locals 66 = some (.f64 0))
    (h67 : s.locals 67 = some (.f64 0)) (h68 : s.locals 68 = some (.int IntTy.i32 0))
    (a26 a28 : Nat) (h26 : s.locals 26 = some (.int IntTy.u32 a26)) (h28 : s.locals 28 = some (.int IntTy.u32 a28))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hN : s.mem nb = some N)
    (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2) (hR : s.mem rb = some R)
    (hflags : Nat.land flags mask = 0)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0) (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN j = j + 1)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hn5 : 5 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hreflex : ∃ i < n, reflexBitOf (run2dWind P2 p2o n) (run2dEps P2 p2o n)
      (orient2d (pf64d P2 p2o (((i + n - 1) % n) * 16)) (pf64d P2 p2o (((i + n - 1) % n) * 16 + 8))
        (pf64d P2 p2o (i * 16)) (pf64d P2 p2o (i * 16 + 8))
        (pf64d P2 p2o (((i + 1) % n) * 16)) (pf64d P2 p2o (((i + 1) % n) * 16 + 8))) = 1)
    (hd : ob ≠ kb ∧ nb ≠ pb ∧ ob ≠ nb ∧ ob ≠ pb ∧ kb ≠ nb ∧ kb ≠ pb ∧
      rb ≠ ob ∧ rb ≠ kb ∧ rb ≠ nb ∧ rb ≠ pb ∧ rb ≠ p2b ∧ nb ≠ p2b ∧ pb ≠ p2b ∧
      ob ≠ p2b ∧ kb ≠ p2b)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall polyTopWProgAll s polyTopWFuncAll 0 (.ret none) sF ∧
      sF.mem ob = some (scOut oo ko no po ro p2o (run2dWind P2 p2o n) (run2dEps P2 p2o n) P2
        (runAuto (earFuel n) n no po ro p2o N P R P2)
        ⟨ringFoldN N no n n, ringFoldP P po n n,
         fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n, n - 1, 0, n⟩ 0 O K).1 ∧
      sF.mem kb = some (kFold K ko (n - 2)) ∧
      sF.ro = s.ro := by
  obtain ⟨i, hi, hbit⟩ := hreflex
  have hreflexF : ∃ i < n, fillBit P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) i = 1 :=
    ⟨i, hi, by simpa [fillBit, fillPrev, fillNext] using hbit⟩
  obtain ⟨sD1, hD1, hmem1, hro1, h30D1, hloc1⟩ := polyW_ge3_w s n h30 (by omega)
  obtain ⟨sD2, hD2, hmem2, hro2, h30D2, hloc2⟩ :=
    polyW_ne4_w sD1 n (by rw [h30D1]; exact h30) (by omega)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc24 : StepCall polyTopWProgAll sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 0) }
  have heq : StepCall polyTopWProgAll u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall polyTopWProgAll u2 (.branch 25 5 6) (.jump 6) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  have hb4 : RunsCall polyTopWProgAll sD2 (polyTopWFuncAll.block 4) (.jump 6) u2 := by
    rw [polyTopWFuncAll_block4]
    exact RunsCall.step hc24 (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hu : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → u2.locals r = s.locals r := by
    intro r h20 h21 h22 h23 h24 h25
    simp [u2, u1, Locals.upd, h24, h25]
    rw [hloc2 r h20 h21 h22 h23 h24 h25, hloc1 r h20 h21 h22 h23 h24 h25]
  have hmemu : u2.mem = s.mem := by simp [u2, u1, hmem2, hmem1]
  have hrou : u2.ro = false := by simp [u2, u1, hro2, hro1, hro]
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n,
    .int IntTy.u32 0, .ptr nb no, .ptr pb po, .ptr p2b p2o,
    .int IntTy.u32 a26, .int IntTy.u32 0, .int IntTy.u32 a28,
    .int IntTy.u32 flags, .int IntTy.u32 mask,
    .int IntTy.u32 n, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
    .f64 0, .f64 0, .f64 0, .int IntTy.i32 0, .ptr rb ro]
  have hargs : readArgs u2.locals #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15,
      60, 61, 62, 63, 65, 66, 67, 68, 89] = some vs := by
    simp [readArgs, vs, hu 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0,
      hu 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1,
      hu 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2,
      hu 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3,
      hu 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4,
      hu 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5,
      hu 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6,
      hu 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h26,
      hu 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h27,
      hu 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h28,
      hu 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h31,
      hu 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h32,
      hu 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12,
      hu 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13,
      hu 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h14,
      hu 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15,
      hu 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h60,
      hu 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h61,
      hu 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h62,
      hu 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h63,
      hu 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h65,
      hu 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h66,
      hu 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h67,
      hu 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h68,
      hu 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h89]
  let F : State := ⟨frameLocals run2dWiredFunc.params vs, u2.mem, u2.ro⟩
  obtain ⟨sFc, hrun, hOF, hKF⟩ := run2d_wired_total F n ob oo kb ko nb no pb po p2b p2o rb ro flags mask
    O K N P P2 R
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by show u2.mem ob = some O; rw [hmemu]; exact hO)
    (by show u2.mem kb = some K; rw [hmemu]; exact hK)
    (by show u2.mem nb = some N; rw [hmemu]; exact hN)
    (by show u2.mem pb = some P; rw [hmemu]; exact hP)
    (by show u2.mem p2b = some P2; rw [hmemu]; exact hP2)
    (by show u2.mem rb = some R; rw [hmemu]; exact hR)
    hflags (by simpa [F, hmemu] using hcnt) (by simpa [F, hmemu] using hbk)
    hkn hb0 hb1 hb2 hn5 hn31 hnidx hpidx hp2 hRl hreflexF hd (by simpa [F] using hrou)
  have hf : polyTopWProgAll.getFunc fid_wired = some run2dWiredFunc := by
    have hw : run2dWiredProg.getFunc fid_wired = some run2dWiredFunc := wired_in_wired
    have h1 := getFunc_weaken_append (p := run2dWiredProg) (q := #[polyTopWFunc]) hw
    have hlt : fid_wired < polyTopWProg.size := by
      unfold fid_wired polyTopWProg run2dWiredProg reflexFillProg run2dScanProg
      simp
    have h2 := getFunc_append_left (p := polyTopWProg) (q := appendedN3w ++ appendedN4w) hlt h1
    simpa [polyTopWProgAll] using h2
  have hcall : StepCall polyTopWProgAll u2
      (.call none fid_wired #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15,
        60, 61, 62, 63, 65, 66, 67, 68, 89]) .normal { u2 with mem := sFc.mem } :=
    StepCall.callNone (p := polyTopWProgAll) (f := fid_wired)
      (args := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89])
      (vs := vs) (fn := run2dWiredFunc) (v := none) (s' := sFc) hargs hf rfl
      (by
        have h' : BlockRunsCall polyTopWProg F run2dWiredFunc 0 (.ret none) sFc :=
          blockRunsCall_weaken_append (p := run2dWiredProg) (q := #[polyTopWFunc]) hrun
        have h'' : BlockRunsCall (polyTopWProg ++ (appendedN3w ++ appendedN4w))
            ⟨frameLocals run2dWiredFunc.params vs, u2.mem, u2.ro⟩ run2dWiredFunc run2dWiredFunc.entry
            (.ret none) sFc :=
          blockRunsCall_weaken_append (p := polyTopWProg) (q := appendedN3w ++ appendedN4w) h'
        simpa [polyTopWProgAll, Array.append_assoc] using h'')
  have hret : StepCall polyTopWProgAll { u2 with mem := sFc.mem } (.ret none) (.ret none)
      { u2 with mem := sFc.mem } := StepCall.lift StepF.retNone
  have hbody6 : BlockRunsCall polyTopWProgAll u2 polyTopWFuncAll 6 (.ret none) { u2 with mem := sFc.mem } := by
    apply BlockRunsCall.ret
    show RunsCall polyTopWProgAll u2 (Func.block polyTopWFuncAll 6) (.ret none) { u2 with mem := sFc.mem }
    rw [polyTopWFuncAll_block6]
    exact (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp)))
  exact ⟨{ u2 with mem := sFc.mem },
    BlockRunsCall.jump hD1 (BlockRunsCall.jump hD2 (BlockRunsCall.jump hb4 hbody6)),
    by simpa [u2, u1, hmem2, hmem1] using hOF,
    by simpa [u2, u1, hmem2, hmem1] using hKF,
    by simp [u2, u1, hro2, hro1]⟩

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- The per-branch context of `poly_top_total`: `PolyCtxAll` plus the reflex
non-degeneracy of the n >= 5 projected polygon, which the wired `run2d`
(`run2d_wired_total`) needs and which the script-based `run2d_refines` does not. -/
structure PolyCtxAllW (s : State) (n : Nat) extends PolyCtxAll s n where
  c5reflex : (hn : 5 ≤ n) → ∃ i < n, reflexBitOf
    (run2dWind (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o n)
    (run2dEps (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o n)
    (orient2d (pf64d (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o (((i + n - 1) % n) * 16))
      (pf64d (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o (((i + n - 1) % n) * 16 + 8))
      (pf64d (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o (i * 16))
      (pf64d (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o (i * 16 + 8))
      (pf64d (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o (((i + 1) % n) * 16))
      (pf64d (toPolyCtxAll.c5 hn).P2 (toPolyCtxAll.c5 hn).p2o (((i + 1) % n) * 16 + 8))) = 1

/-- Single-entry total refinement over `polyTopWProgAll`: all ranges of `n`. -/
theorem poly_top_total (s : State) (n : Nat) (call : PolyCtxAllW s n) :
    (n < 3 → ∃ sF, BlockRunsCall polyTopWProgAll s polyTopWFuncAll 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro) ∧
    (∀ hn : n = 3, ∃ sF, BlockRunsCall polyTopWProgAll s polyTopWFuncAll 0 (.ret none) sF ∧
      sF.mem (call.c3 hn).ob = some (n3OutO (call.c3 hn).O (call.c3 hn).oo (call.c3 hn).k) ∧
      sF.mem (call.c3 hn).kb = some (n3OutK (call.c3 hn).K (call.c3 hn).ko (call.c3 hn).k) ∧
      sF.mem (call.c3 hn).rb = some (n3OutR (call.c3 hn).R (call.c3 hn).W (call.c3 hn).rof (call.c3 hn).wo)) ∧
    (∀ hn : n = 4, ∃ sF, BlockRunsCall polyTopWProgAll s polyTopWFuncAll 0 (.ret none) sF ∧
      sF.mem (call.c4 hn).ob = some (n4OutO (call.c4 hn).O (call.c4 hn).oo (call.c4 hn).k 0 0 0 0 0 0 0 0 (call.c4 hn).eps
        0 0 0 0 0 0 0 0 0 0 0 0) ∧
      sF.mem (call.c4 hn).kb = some (n4OutK (call.c4 hn).K (call.c4 hn).ko (call.c4 hn).k) ∧
      sF.mem (call.c4 hn).rb = some (n4OutR (call.c4 hn).R (call.c4 hn).rof 0 0 0 0 0 0 0 0 (call.c4 hn).eps)) ∧
    (∀ hn : 5 ≤ n, ∃ sF, BlockRunsCall polyTopWProgAll s polyTopWFuncAll 0 (.ret none) sF ∧
      sF.ro = s.ro ∧ sF.mem (call.c5 hn).kb = some (kFold (call.c5 hn).K (call.c5 hn).ko (n - 2)) ∧
      Memory.load sF.mem (.int IntTy.u32) (.ptr (call.c5 hn).kb (call.c5 hn).ko) =
        .ok (.int IntTy.u32 (n - 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn
    let v1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
    have hc20 : StepCall polyTopWProgAll s (.const 20 (.int IntTy.u32 3)) .normal v1 :=
      StepCall.lift StepF.const
    let v2 := { v1 with locals := v1.locals.upd 21 (.int IntTy.i32 1) }
    have hlt : StepCall polyTopWProgAll v1 (.bin 21 .lt (some IntTy.u32) 30 20) .normal v2 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
      · simpa [v2, v1, Locals.upd] using (call.c0 hn)
      · rfl
      · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega
    have hbr21 : StepCall polyTopWProgAll v2 (.branch 21 1 2) (.jump 1) v2 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · rfl
      · simp [Memory.truthy]
    have hrun0 : RunsCall polyTopWProgAll s (polyTopWFuncAll.block 0) (.jump 1) v2 := by
      rw [polyTopWFuncAll_block0]
      exact RunsCall.step hc20 (RunsCall.step hlt (RunsCall.stop (rest := []) hbr21 (by simp)))
    have hret : StepCall polyTopWProgAll v2 (.ret none) (.ret none) v2 := StepCall.lift StepF.retNone
    have hbody1 : BlockRunsCall polyTopWProgAll v2 polyTopWFuncAll 1 (.ret none) v2 := by
      apply BlockRunsCall.ret
      show RunsCall polyTopWProgAll v2 (Func.block polyTopWFuncAll 1) (.ret none) v2
      have hb : Func.block polyTopWFuncAll 1 = [.ret none] := by decide
      rw [hb]
      exact RunsCall.stop (rest := []) hret (by simp)
    exact ⟨v2, BlockRunsCall.jump hrun0 hbody1, rfl, rfl⟩
  · intro hn3
    let c := call.c3 hn3
    exact poly_top_w_3_all s n c.ob c.oo c.kb c.ko c.wb c.wo c.rb c.rof c.O c.K c.R c.W c.k
        c.h30 hn3 c.h8 c.h9 c.h0 c.h1 c.hO c.hK c.hR c.hW c.hload c.hWlen
        c.hb0k c.hb1k c.hb2k c.hbk c.hRoff c.hne c.hneOR c.hneKR c.hro
  · intro hn4
    let c := call.c4 hn4
    exact poly_top_w_4_all s n c.ob c.oo c.kb c.ko c.rb c.rof c.O c.K c.R c.k c.eps
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
        c.h30 hn4 c.h6 c.h7 c.h0 c.h1
        c.hq10 c.hq11 c.hq12 c.hq13 c.hq14 c.hq15 c.hq16 c.hq17
        c.hp40 c.hp41 c.hp42 c.hp43 c.hp44 c.hp45 c.hp46 c.hp47 c.hp48 c.hp49 c.hp50 c.hp51
        c.hO c.hK c.hR c.hload c.hb0k c.hb1k c.hb2k c.hb0k' c.hb1k' c.hb2k'
        c.hbk c.hk1lt c.hRoff c.hd0 c.hd1 c.ht
        c.hne c.hneOR c.hneKR c.hro
  · intro hn5
    let c := call.c5 hn5
    obtain ⟨sF, hrun, hOF, hKF, hroF⟩ :=
      poly_top_w_ge5 s n c.ob c.oo c.kb c.ko c.nb c.no c.pb c.po c.p2b c.p2o c.rxb c.rxo c.flags c.mask
        c.O c.K c.N c.P c.P2 c.RX
        c.h30 c.h0 c.h1 c.h2 c.h3s c.h4s c.h5s c.h6s c.h12 c.h13s c.h14s c.h15 c.h27s c.h31 c.h32
        c.h60s c.h61s c.h62s c.h63s c.h65s c.h66s c.h67s c.h68s c.prev c.d c.h26s c.h28s c.h89s
        c.hO c.hK c.hN c.hP c.hP2s c.hRXs c.hflags c.hcnt c.hbk c.hkn c.hb0 c.hb1 c.hb2 hn5 c.hn31
        c.hnidx c.hpidx c.hp2idxs c.hRlen (call.c5reflex hn5)
        ⟨c.hne, c.hneNP, c.hneON, c.hneOP, c.hneKN, c.hneKP, c.hneRO, c.hneRK, c.hneRN, c.hneRP, c.hneRP2, c.hneNP2s, c.hnePP2s, c.hneOP2s, c.hneKP2s⟩
        c.hro
    have hloadF : Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) = .ok (.int IntTy.u32 (n - 2)) := by
      have h := kFold_take c.K c.ko (n - 2) c.hbk c.hcnt
      have hklen : (kFold c.K c.ko (n - 2)).length = c.K.length := kFold_length c.K c.ko (n - 2) c.hbk
      have ho : c.ko + 4 ≤ (kFold c.K c.ko (n - 2)).length := by rw [hklen]; exact c.hbk
      have hbound : n - 2 < 2 ^ 32 := by have := c.hn32; omega
      simp [Memory.load, readBytes, hKF, ho, h, decodeLE_encodeLE, IntTy.bytes, IntTy.u32, hbound]
    exact ⟨sF, hrun, hroF, hKF, hloadF⟩

end Obj.C0
