import Obj.C0.PolyDispatch
import Obj.C0.N4Callable

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! n==4 branch: dispatch on count register 41, then call the proved
`n4_full_call` summary with the caller's registers. -/

def fid_polyTopN4Wire : Nat := n4CallableProg.size + 1

def polyTopN4WireFunc : Func where
  params := n4TopFunc.params ++ #[60]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3),
     .bin 21 .lt (some IntTy.u32) 60 20,
     .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.const 22 (.int IntTy.u32 4),
     .bin 23 .eq (some IntTy.u32) 60 22,
     .branch 23 3 4].toArray,
    [.call none fid_n4Callable n4TopFunc.params, .ret none].toArray,
    [.ret none].toArray
  ]

def polyTopN4WireProg : Prog := n4CallableProg ++ #[polyDispatchFunc, polyTopN4WireFunc]

theorem poly_n4wire_dispatch (s : State) (n : Nat)
    (h60 : s.locals 60 = some (.int IntTy.u32 n)) (hn : n = 4) :
    ∃ sD, RunsCall polyTopN4WireProg s (polyTopN4WireFunc.block 0) (.jump 2) sD ∧
      ∃ sE, RunsCall polyTopN4WireProg sD (polyTopN4WireFunc.block 2) (.jump 3) sE ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → sE.locals r = s.locals r) ∧
      sE.mem = s.mem ∧ sE.ro = s.ro := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc : StepCall polyTopN4WireProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 0) }
  have hlt : StepCall polyTopN4WireProg u1 (.bin 21 .lt (some IntTy.u32) 60 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h60
    · rfl
    · subst n
      simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32]
  have hbr : StepCall polyTopN4WireProg u2 (.branch 21 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  let v1 := { u2 with locals := u2.locals.upd 22 (.int IntTy.u32 4) }
  have hc22 : StepCall polyTopN4WireProg u2 (.const 22 (.int IntTy.u32 4)) .normal v1 :=
    StepCall.lift StepF.const
  let v2 := { v1 with locals := v1.locals.upd 23 (.int IntTy.i32 1) }
  have heq : StepCall polyTopN4WireProg v1 (.bin 23 .eq (some IntTy.u32) 60 22) .normal v2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 4) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 1)
    · have h := h60; rw [hn] at h; simpa [v2, v1, u2, u1, Locals.upd] using h
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr2 : StepCall polyTopN4WireProg v2 (.branch 23 3 4) (.jump 3) v2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hlocProof : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 →
      v2.locals r = s.locals r := by
    intro r h20 h21 h22 h23
    simp [v2, v1, u2, u1, Locals.upd, h20, h21, h22, h23]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hlt
      (RunsCall.stop (rest := []) hbr (by simp))),
    v2, RunsCall.step hc22 (RunsCall.step heq
      (RunsCall.stop (rest := []) hbr2 (by simp))),
    hlocProof, rfl, rfl⟩

theorem poly_n4wire_branch
    (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (k eps : Nat)
    (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (n : Nat) (h60 : s.locals 60 = some (.int IntTy.u32 n)) (hn : n = 4)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr rb rof))
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7))
    (h40 : s.locals 40 = some (.f64 p0)) (h41f : s.locals 41 = some (.f64 p1)) (h42 : s.locals 42 = some (.f64 p2)) (h43 : s.locals 43 = some (.f64 p3))
    (h44 : s.locals 44 = some (.f64 p4)) (h45 : s.locals 45 = some (.f64 p5))
    (h46 : s.locals 46 = some (.f64 p6)) (h47 : s.locals 47 = some (.f64 p7))
    (h48 : s.locals 48 = some (.f64 p8)) (h49 : s.locals 49 = some (.f64 p9))
    (h50 : s.locals 50 = some (.f64 p10)) (h51 : s.locals 51 = some (.f64 p11))
    (h30 : s.locals 30 = some (.f64 eps))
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
    ∃ sF, BlockRunsCall polyTopN4WireProg s polyTopN4WireFunc 0 (.ret none) sF ∧
      ∃ OB KB RB, sF.mem ob = some OB ∧ sF.mem kb = some KB ∧ sF.mem rb = some RB := by
  obtain ⟨sD, hD1, sE, hD2, hlocE, hmemE, hroE⟩ := poly_n4wire_dispatch s n h60 hn
  have hf : polyTopN4WireProg.getFunc fid_n4Callable = some n4TopFunc := by
    simp [polyTopN4WireProg, n4CallableProg, Prog.getFunc, fid_n4Callable]
  have hargs : readArgs sE.locals n4TopFunc.params =
      some #[.ptr ob oo, .ptr kb ko, .ptr rb rof,
        .f64 q0, .f64 q1, .f64 q2, .f64 q3, .f64 q4, .f64 q5, .f64 q6, .f64 q7,
        .f64 eps,
        .f64 p0, .f64 p1, .f64 p2, .f64 p3, .f64 p4, .f64 p5,
        .f64 p6, .f64 p7, .f64 p8, .f64 p9, .f64 p10, .f64 p11] := by
    simp [n4TopFunc, readArgs, hlocE, h0, h1, h2, h30, h10, h11, h12, h13,
      h14, h15, h16, h17, h40, h41f, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51]
  obtain ⟨sB, hCall, OB, KB, RB, hOf, hKf, hRf⟩ :=
    n4_full_call sE ob oo kb ko rb rof O K R k eps
      q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h0) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h1) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h2)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h10) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h11)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h12) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h13)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h14) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h15)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h16) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h17)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h40) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h41f) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h42)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h43) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h44)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h45) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h46)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h47) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h48)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h49) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h50)
      (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h51) (by rw [hlocE _ (by decide) (by decide) (by decide) (by decide)]; exact h30)
      (by rw [hmemE]; exact hO) (by rw [hmemE]; exact hK) (by rw [hmemE]; exact hR)
      (by simpa [hmemE] using hload) hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff hd0 hd1 ht
      hneOK hneOR hneKR (by rw [hroE]; exact hro)
  have hCall' : StepCall polyTopN4WireProg sE
      (.call none fid_n4Callable n4TopFunc.params) .normal sB := by
    change StepCall (n4CallableProg ++ #[polyDispatchFunc, polyTopN4WireFunc]) sE
      (.call none fid_n4Callable n4TopFunc.params) .normal sB
    exact stepCall_weaken_append (p := n4CallableProg)
      (q := #[polyDispatchFunc, polyTopN4WireFunc]) hCall
  have hret : StepCall polyTopN4WireProg sB (.ret none) (.ret none) sB :=
    StepCall.lift StepF.retNone
  have hbody3 : BlockRunsCall polyTopN4WireProg sE polyTopN4WireFunc 3 (.ret none) sB := by
    exact BlockRunsCall.ret (RunsCall.step hCall'
      (RunsCall.stop (rest := []) hret (by simp)))
  exact ⟨sB, BlockRunsCall.jump hD1 (BlockRunsCall.jump hD2 hbody3), OB, KB, RB, hOf, hKf, hRf⟩

end Obj.C0
