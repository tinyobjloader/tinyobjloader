import Obj.C0.N3Callable

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! n==3 branch: dispatch on a dedicated count register 40, then call the
proved `n3_full_call` summary with the caller's pointer registers. -/

def fid_polyTopN3Wire : Nat := n3CallableProg.size + 1

def polyTopN3WireFunc : Func where
  params := #[0, 1, 2, 30, 40]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3),
     .bin 21 .lt (some IntTy.u32) 40 20,
     .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.const 22 (.int IntTy.u32 4),
     .bin 23 .eq (some IntTy.u32) 40 22,
     .branch 23 3 4].toArray,
    [.ret none].toArray,
    [.const 24 (.int IntTy.u32 3),
     .bin 25 .eq (some IntTy.u32) 40 24,
     .branch 25 5 6].toArray,
    [.call none fid_n3Callable #[0, 1, 2, 30], .ret none].toArray,
    [.ret none].toArray
  ]

def polyTopN3WireProg : Prog := n3CallableProg ++ #[polyDispatchFunc, polyTopN3WireFunc]

theorem poly_n3wire_dispatch (s : State) (n : Nat)
    (h40 : s.locals 40 = some (.int IntTy.u32 n)) (hn : n = 3) :
    ∃ sD, RunsCall polyTopN3WireProg s (polyTopN3WireFunc.block 0) (.jump 2) sD ∧
      ∃ sE, RunsCall polyTopN3WireProg sD (polyTopN3WireFunc.block 2) (.jump 4) sE ∧
      ∃ sF, RunsCall polyTopN3WireProg sE (polyTopN3WireFunc.block 4) (.jump 5) sF ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sF.locals r = s.locals r) ∧ sF.mem = s.mem ∧ sF.ro = s.ro := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc20 : StepCall polyTopN3WireProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 0) }
  have hlt : StepCall polyTopN3WireProg u1 (.bin 21 .lt (some IntTy.u32) 40 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h40
    · rfl
    · subst n
      simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32]
  have hbr : StepCall polyTopN3WireProg u2 (.branch 21 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  let v1 := { u2 with locals := u2.locals.upd 22 (.int IntTy.u32 4) }
  have hc22 : StepCall polyTopN3WireProg u2 (.const 22 (.int IntTy.u32 4)) .normal v1 :=
    StepCall.lift StepF.const
  let v2 := { v1 with locals := v1.locals.upd 23 (.int IntTy.i32 0) }
  have heq4 : StepCall polyTopN3WireProg v1 (.bin 23 .eq (some IntTy.u32) 40 22) .normal v2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 3) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 0)
    · have h := h40; rw [hn] at h; simpa [v2, v1, u2, u1, Locals.upd] using h
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr2 : StepCall polyTopN3WireProg v2 (.branch 23 3 4) (.jump 4) v2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  let w1 := { v2 with locals := v2.locals.upd 24 (.int IntTy.u32 3) }
  have hc24 : StepCall polyTopN3WireProg v2 (.const 24 (.int IntTy.u32 3)) .normal w1 :=
    StepCall.lift StepF.const
  let w2 := { w1 with locals := w1.locals.upd 25 (.int IntTy.i32 1) }
  have heq3 : StepCall polyTopN3WireProg w1 (.bin 25 .eq (some IntTy.u32) 40 24) .normal w2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 3) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · have h := h40; rw [hn] at h; simpa [w2, w1, v2, v1, u2, u1, Locals.upd] using h
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr3 : StepCall polyTopN3WireProg w2 (.branch 25 5 6) (.jump 5) w2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hlocProof : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
      w2.locals r = s.locals r := by
    intro r h20 h21 h22 h23 h24 h25
    simp [w2, w1, v2, v1, u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25]
  exact ⟨u2, RunsCall.step hc20 (RunsCall.step hlt
      (RunsCall.stop (rest := []) hbr (by simp))),
    v2, RunsCall.step hc22 (RunsCall.step heq4
      (RunsCall.stop (rest := []) hbr2 (by simp))),
    w2, RunsCall.step hc24 (RunsCall.step heq3
      (RunsCall.stop (rest := []) hbr3 (by simp))),
    hlocProof, rfl, rfl⟩

theorem poly_n3wire_branch
    (s : State) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k n : Nat)
    (h40 : s.locals 40 = some (.int IntTy.u32 n)) (hn : n = 3)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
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
    ∃ sF, BlockRunsCall polyTopN3WireProg s polyTopN3WireFunc 0 (.ret none) sF ∧
      ∃ OB KB RB, sF.mem ob = some OB ∧ sF.mem kb = some KB ∧ sF.mem rb = some RB := by
  obtain ⟨sD, hD1, sE, hD2, sF1, hD3, hloc, hmem, hroD⟩ := poly_n3wire_dispatch s n h40 hn
  obtain ⟨sB, hCall, OB, KB, RB, hOf, hKf, hRf⟩ :=
    n3_full_call sF1 ob oo kb ko wb wo rb rof O K R W k
      (by rw [hloc 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
      (by rw [hloc 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
      (by rw [hloc 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2)
      (by rw [hloc 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30) (by rw [hmem]; exact hO) (by rw [hmem]; exact hK) (by rw [hmem]; exact hR) (by rw [hmem]; exact hW) (by simpa [hmem] using hload) hWlen
      hb0 hb1 hb2 hbk hRoff hneOK hneOR hneKR (by rw [hroD]; exact hro)
  have hCall' : StepCall polyTopN3WireProg sF1
      (.call none fid_n3Callable #[0, 1, 2, 30]) .normal sB := by
    change StepCall (n3CallableProg ++ #[polyDispatchFunc, polyTopN3WireFunc]) sF1
      (.call none fid_n3Callable #[0, 1, 2, 30]) .normal sB
    exact stepCall_weaken_append (p := n3CallableProg)
      (q := #[polyDispatchFunc, polyTopN3WireFunc]) hCall
  have hret : StepCall polyTopN3WireProg sB (.ret none) (.ret none) sB :=
    StepCall.lift StepF.retNone
  have hbody5 : BlockRunsCall polyTopN3WireProg sF1 polyTopN3WireFunc 5 (.ret none) sB := by
    exact BlockRunsCall.ret (RunsCall.step hCall'
      (RunsCall.stop (rest := []) hret (by simp)))
  exact ⟨sB, BlockRunsCall.jump hD1
    (BlockRunsCall.jump hD2 (BlockRunsCall.jump hD3 hbody5)), OB, KB, RB, hOf, hKf, hRf⟩

end Obj.C0
