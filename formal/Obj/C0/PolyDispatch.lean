import Obj.C0.Run2dScanPublic

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# polygon core n-dispatch control

`tobj_tess_polygon_core` selects its continuation by vertex count:
`n < 3` -> early return, `n == 3` -> the n3 path, `n == 4` -> the n4 path,
`n >= 5` -> `tobj_tess_run2d`. This module refines the comparison chain; the
branch bodies are the already-proved `n3_full_refines`, `n4_full_refines` and
`run2d_refines`.
-/

def polyDispatchFunc : Func where
  params := #[30]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3),
     .bin 21 .lt (some IntTy.u32) 30 20,
     .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.const 22 (.int IntTy.u32 4),
     .bin 23 .eq (some IntTy.u32) 30 22,
     .branch 23 3 4].toArray,
    [.ret none].toArray,
    [.const 24 (.int IntTy.u32 5),
     .bin 25 .le (some IntTy.u32) 24 30,
     .branch 25 5 6].toArray,
    [.ret none].toArray,
    [.ret none].toArray
  ]

def polyDispatchProg : Prog := run2dFullProg ++ #[polyDispatchFunc]
def fid_polyDispatch : Nat := run2dFullProg.size
theorem fid_polyDispatch_correct :
    polyDispatchProg.getFunc fid_polyDispatch = some polyDispatchFunc := by
  simp [polyDispatchProg, fid_polyDispatch, Prog.getFunc]


theorem poly_dispatch_lt3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n < 3) :
    ∃ sD, RunsCall polyDispatchProg s (polyDispatchFunc.block 0) (.jump 1) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc : StepCall polyDispatchProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 1) }
  have hlt : StepCall polyDispatchProg u1 (.bin 21 .lt (some IntTy.u32) 30 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega
  have hbr : StepCall polyDispatchProg u2 (.branch 21 1 2) (.jump 1) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hlt
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

theorem poly_dispatch_ge3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : 3 ≤ n) :
    ∃ sD, RunsCall polyDispatchProg s (polyDispatchFunc.block 0) (.jump 2) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc : StepCall polyDispatchProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 0) }
  have hlt : StepCall polyDispatchProg u1 (.bin 21 .lt (some IntTy.u32) 30 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega <;> omega
  have hbr : StepCall polyDispatchProg u2 (.branch 21 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hlt
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

theorem poly_dispatch_4 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 4) :
    ∃ sD, RunsCall polyDispatchProg s (polyDispatchFunc.block 2) (.jump 3) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 22 (.int IntTy.u32 4) }
  have hc : StepCall polyDispatchProg s (.const 22 (.int IntTy.u32 4)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 23 (.int IntTy.i32 1) }
  have heq : StepCall polyDispatchProg u1 (.bin 23 .eq (some IntTy.u32) 30 22) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · subst n
      simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall polyDispatchProg u2 (.branch 23 3 4) (.jump 3) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step heq
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

theorem poly_dispatch_ge5 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : 5 ≤ n) :
    ∃ sD, RunsCall polyDispatchProg s (polyDispatchFunc.block 4) (.jump 5) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 24 (.int IntTy.u32 5) }
  have hc : StepCall polyDispatchProg s (.const 24 (.int IntTy.u32 5)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 1) }
  have hlt : StepCall polyDispatchProg u1 (.bin 25 .le (some IntTy.u32) 24 30) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 5) (vb := .int IntTy.u32 n) (v := .int IntTy.i32 1)
    · rfl
    · simpa [u2, u1, Locals.upd] using h30
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega <;> omega
  have hbr : StepCall polyDispatchProg u2 (.branch 25 5 6) (.jump 5) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hlt
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

theorem poly_dispatch_ne4 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n ≠ 4) :
    ∃ sD, RunsCall polyDispatchProg s (polyDispatchFunc.block 2) (.jump 4) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 22 (.int IntTy.u32 4) }
  have hc : StepCall polyDispatchProg s (.const 22 (.int IntTy.u32 4)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 23 (.int IntTy.i32 0) }
  have heq : StepCall polyDispatchProg u1 (.bin 23 .eq (some IntTy.u32) 30 22) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall polyDispatchProg u2 (.branch 23 3 4) (.jump 4) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step heq
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

end Obj.C0
