import Obj.C0.N4Split

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Polygon core n==4: diagonal-length tiebreak

`s02 = |q[6..8]-q[0..2]|²`, `s13 = |q[9..11]-q[3..5]|²`,
`tie = 1` iff `s02 <= s13`.
-/

def diagTie (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : Nat) : Nat :=
  let e02x := nwSub q6 q0
  let e02y := nwSub q7 q1
  let e02z := nwSub q8 q2
  let e13x := nwSub q9 q3
  let e13y := nwSub q10 q4
  let e13z := nwSub q11 q5
  let s02 := nwAdd (nwAdd (nwMul e02x e02x) (nwMul e02y e02y)) (nwMul e02z e02z)
  let s13 := nwAdd (nwAdd (nwMul e13x e13x) (nwMul e13y e13y)) (nwMul e13z e13z)
  if Float.lt (Memory.f64Of s13) (Memory.f64Of s02) = true then 0 else 1

def diagTieFunc : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  entry := 0
  blocks := #[
    [.fbin 12 .sub .f64 6 0,
     .fbin 13 .sub .f64 7 1,
     .fbin 14 .sub .f64 8 2,
     .fbin 15 .sub .f64 9 3,
     .fbin 16 .sub .f64 10 4,
     .fbin 17 .sub .f64 11 5,
     .fbin 18 .mul .f64 12 12,
     .fbin 19 .mul .f64 13 13,
     .fbin 20 .mul .f64 14 14,
     .fbin 21 .add .f64 18 19,
     .fbin 21 .add .f64 21 20,
     .fbin 22 .mul .f64 15 15,
     .fbin 23 .mul .f64 16 16,
     .fbin 24 .mul .f64 17 17,
     .fbin 25 .add .f64 22 23,
     .fbin 25 .add .f64 25 24,
     .fbin 26 .lt .f64 25 21,
     .branch 26 1 2].toArray,
    [.const 27 (.int IntTy.u32 0), .ret (some 27)].toArray,
    [.const 27 (.int IntTy.u32 1), .ret (some 27)].toArray
  ]

def diagTieProg : Prog := n4SplitProg ++ #[diagTieFunc]
def fid_diagTie : Nat := n4SplitProg.size

theorem diag_tie_refines (s : State) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : Nat)
    (h0 : s.locals 0 = some (.f64 q0)) (h1 : s.locals 1 = some (.f64 q1))
    (h2 : s.locals 2 = some (.f64 q2)) (h3 : s.locals 3 = some (.f64 q3))
    (h4 : s.locals 4 = some (.f64 q4)) (h5 : s.locals 5 = some (.f64 q5))
    (h6 : s.locals 6 = some (.f64 q6)) (h7 : s.locals 7 = some (.f64 q7))
    (h8 : s.locals 8 = some (.f64 q8)) (h9 : s.locals 9 = some (.f64 q9))
    (h10 : s.locals 10 = some (.f64 q10)) (h11 : s.locals 11 = some (.f64 q11)) :
    ∃ sF, BlockRunsCall diagTieProg s diagTieFunc 0
      (.ret (some (.int IntTy.u32 (diagTie q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11)))) sF ∧
      sF.mem = s.mem := by
  dsimp [diagTie]
  let S02 := nwAdd (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1))) (nwMul (nwSub q8 q2) (nwSub q8 q2))
  let S13 := nwAdd (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4))) (nwMul (nwSub q11 q5) (nwSub q11 q5))
  by_cases hlt : Float.lt (Memory.f64Of S13) (Memory.f64Of S02) = true
  · let u12 := { s with locals := s.locals.upd 12 (.f64 (nwSub q6 q0)) }
    let u13 := { u12 with locals := u12.locals.upd 13 (.f64 (nwSub q7 q1)) }
    let u14 := { u13 with locals := u13.locals.upd 14 (.f64 (nwSub q8 q2)) }
    let u15 := { u14 with locals := u14.locals.upd 15 (.f64 (nwSub q9 q3)) }
    let u16 := { u15 with locals := u15.locals.upd 16 (.f64 (nwSub q10 q4)) }
    let u17 := { u16 with locals := u16.locals.upd 17 (.f64 (nwSub q11 q5)) }
    let u18 := { u17 with locals := u17.locals.upd 18 (.f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) }
    let u19 := { u18 with locals := u18.locals.upd 19 (.f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) }
    let u20 := { u19 with locals := u19.locals.upd 20 (.f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) }
    let u21 := { u20 with locals := u20.locals.upd 21 (.f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) }
    let u22 := { u21 with locals := u21.locals.upd 21 (.f64 S02) }
    let u23 := { u22 with locals := u22.locals.upd 22 (.f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) }
    let u24 := { u23 with locals := u23.locals.upd 23 (.f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) }
    let u25 := { u24 with locals := u24.locals.upd 24 (.f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) }
    let u26 := { u25 with locals := u25.locals.upd 25 (.f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) }
    let u27 := { u26 with locals := u26.locals.upd 25 (.f64 S13) }
    let u28 := { u27 with locals := u27.locals.upd 26 (.int IntTy.i32 1) }
    have hs12 : StepCall diagTieProg s (.fbin 12 .sub .f64 6 0) .normal u12 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q6) (vb := .f64 q0) (v := .f64 (nwSub q6 q0))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h6
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h0
      · simp [Memory.evalFBin, nwSub]
    have hs13 : StepCall diagTieProg u12 (.fbin 13 .sub .f64 7 1) .normal u13 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q7) (vb := .f64 q1) (v := .f64 (nwSub q7 q1))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h7
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h1
      · simp [Memory.evalFBin, nwSub]
    have hs14 : StepCall diagTieProg u13 (.fbin 14 .sub .f64 8 2) .normal u14 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q8) (vb := .f64 q2) (v := .f64 (nwSub q8 q2))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h8
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h2
      · simp [Memory.evalFBin, nwSub]
    have hs15 : StepCall diagTieProg u14 (.fbin 15 .sub .f64 9 3) .normal u15 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q9) (vb := .f64 q3) (v := .f64 (nwSub q9 q3))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h9
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h3
      · simp [Memory.evalFBin, nwSub]
    have hs16 : StepCall diagTieProg u15 (.fbin 16 .sub .f64 10 4) .normal u16 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q10) (vb := .f64 q4) (v := .f64 (nwSub q10 q4))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h10
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h4
      · simp [Memory.evalFBin, nwSub]
    have hs17 : StepCall diagTieProg u16 (.fbin 17 .sub .f64 11 5) .normal u17 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q11) (vb := .f64 q5) (v := .f64 (nwSub q11 q5))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h11
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h5
      · simp [Memory.evalFBin, nwSub]
    have hs18 : StepCall diagTieProg u17 (.fbin 18 .mul .f64 12 12) .normal u18 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q6 q0)) (vb := .f64 (nwSub q6 q0)) (v := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs19 : StepCall diagTieProg u18 (.fbin 19 .mul .f64 13 13) .normal u19 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q7 q1)) (vb := .f64 (nwSub q7 q1)) (v := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs20 : StepCall diagTieProg u19 (.fbin 20 .mul .f64 14 14) .normal u20 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q8 q2)) (vb := .f64 (nwSub q8 q2)) (v := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs21 : StepCall diagTieProg u20 (.fbin 21 .add .f64 18 19) .normal u21 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) (vb := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) (v := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs22 : StepCall diagTieProg u21 (.fbin 21 .add .f64 21 20) .normal u22 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) (vb := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) (v := .f64 S02)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S02]
    have hs23 : StepCall diagTieProg u22 (.fbin 22 .mul .f64 15 15) .normal u23 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q9 q3)) (vb := .f64 (nwSub q9 q3)) (v := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs24 : StepCall diagTieProg u23 (.fbin 23 .mul .f64 16 16) .normal u24 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q10 q4)) (vb := .f64 (nwSub q10 q4)) (v := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs25 : StepCall diagTieProg u24 (.fbin 24 .mul .f64 17 17) .normal u25 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q11 q5)) (vb := .f64 (nwSub q11 q5)) (v := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs26 : StepCall diagTieProg u25 (.fbin 25 .add .f64 22 23) .normal u26 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) (vb := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) (v := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs27 : StepCall diagTieProg u26 (.fbin 25 .add .f64 25 24) .normal u27 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) (vb := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) (v := .f64 S13)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S13]
    have hs28 : StepCall diagTieProg u27 (.fbin 26 .lt .f64 25 21) .normal u28 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 S13) (vb := .f64 S02) (v := .int IntTy.i32 1)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, S02, S13] at hlt ⊢; exact hlt
    have hbr : StepCall diagTieProg u28 (.branch 26 1 2) (.jump 1) u28 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.truthy]
    let u29 := { u28 with locals := u28.locals.upd 27 (.int IntTy.u32 0) }
    have hc29 : StepCall diagTieProg u28 (.const 27 (.int IntTy.u32 0)) .normal u29 := StepCall.lift StepF.const
    have hret : StepCall diagTieProg u29 (.ret (some 27)) (.ret (some (.int IntTy.u32 0))) u29 := by
      apply StepCall.lift; apply StepF.retSome; rfl
    have hrun : BlockRunsCall diagTieProg s diagTieFunc 0 (.ret (some (.int IntTy.u32 0))) u29 := by
      unfold diagTieFunc
      exact BlockRunsCall.jump (RunsCall.step hs12 <| RunsCall.step hs13 <| RunsCall.step hs14 <|
        RunsCall.step hs15 <| RunsCall.step hs16 <| RunsCall.step hs17 <|
        RunsCall.step hs18 <| RunsCall.step hs19 <| RunsCall.step hs20 <|
        RunsCall.step hs21 <| RunsCall.step hs22 <| RunsCall.step hs23 <|
        RunsCall.step hs24 <| RunsCall.step hs25 <| RunsCall.step hs26 <|
        RunsCall.step hs27 <| RunsCall.step hs28 (RunsCall.stop hbr (by simp)))
        (BlockRunsCall.ret (RunsCall.step hc29 (RunsCall.stop hret (by simp))))
    have hdiag : diagTie q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 = 0 := by
      simp [diagTie, S02, S13, hlt]
    refine ⟨u29, ?_, ?_⟩
    · simpa [S02, S13, hlt] using hrun
    · rfl
  · let u12 := { s with locals := s.locals.upd 12 (.f64 (nwSub q6 q0)) }
    let u13 := { u12 with locals := u12.locals.upd 13 (.f64 (nwSub q7 q1)) }
    let u14 := { u13 with locals := u13.locals.upd 14 (.f64 (nwSub q8 q2)) }
    let u15 := { u14 with locals := u14.locals.upd 15 (.f64 (nwSub q9 q3)) }
    let u16 := { u15 with locals := u15.locals.upd 16 (.f64 (nwSub q10 q4)) }
    let u17 := { u16 with locals := u16.locals.upd 17 (.f64 (nwSub q11 q5)) }
    let u18 := { u17 with locals := u17.locals.upd 18 (.f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) }
    let u19 := { u18 with locals := u18.locals.upd 19 (.f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) }
    let u20 := { u19 with locals := u19.locals.upd 20 (.f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) }
    let u21 := { u20 with locals := u20.locals.upd 21 (.f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) }
    let u22 := { u21 with locals := u21.locals.upd 21 (.f64 S02) }
    let u23 := { u22 with locals := u22.locals.upd 22 (.f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) }
    let u24 := { u23 with locals := u23.locals.upd 23 (.f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) }
    let u25 := { u24 with locals := u24.locals.upd 24 (.f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) }
    let u26 := { u25 with locals := u25.locals.upd 25 (.f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) }
    let u27 := { u26 with locals := u26.locals.upd 25 (.f64 S13) }
    let u28 := { u27 with locals := u27.locals.upd 26 (.int IntTy.i32 0) }
    have hs12 : StepCall diagTieProg s (.fbin 12 .sub .f64 6 0) .normal u12 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q6) (vb := .f64 q0) (v := .f64 (nwSub q6 q0))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h6
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h0
      · simp [Memory.evalFBin, nwSub]
    have hs13 : StepCall diagTieProg u12 (.fbin 13 .sub .f64 7 1) .normal u13 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q7) (vb := .f64 q1) (v := .f64 (nwSub q7 q1))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h7
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h1
      · simp [Memory.evalFBin, nwSub]
    have hs14 : StepCall diagTieProg u13 (.fbin 14 .sub .f64 8 2) .normal u14 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q8) (vb := .f64 q2) (v := .f64 (nwSub q8 q2))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h8
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h2
      · simp [Memory.evalFBin, nwSub]
    have hs15 : StepCall diagTieProg u14 (.fbin 15 .sub .f64 9 3) .normal u15 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q9) (vb := .f64 q3) (v := .f64 (nwSub q9 q3))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h9
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h3
      · simp [Memory.evalFBin, nwSub]
    have hs16 : StepCall diagTieProg u15 (.fbin 16 .sub .f64 10 4) .normal u16 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q10) (vb := .f64 q4) (v := .f64 (nwSub q10 q4))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h10
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h4
      · simp [Memory.evalFBin, nwSub]
    have hs17 : StepCall diagTieProg u16 (.fbin 17 .sub .f64 11 5) .normal u17 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q11) (vb := .f64 q5) (v := .f64 (nwSub q11 q5))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h11
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h5
      · simp [Memory.evalFBin, nwSub]
    have hs18 : StepCall diagTieProg u17 (.fbin 18 .mul .f64 12 12) .normal u18 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q6 q0)) (vb := .f64 (nwSub q6 q0)) (v := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs19 : StepCall diagTieProg u18 (.fbin 19 .mul .f64 13 13) .normal u19 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q7 q1)) (vb := .f64 (nwSub q7 q1)) (v := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs20 : StepCall diagTieProg u19 (.fbin 20 .mul .f64 14 14) .normal u20 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q8 q2)) (vb := .f64 (nwSub q8 q2)) (v := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs21 : StepCall diagTieProg u20 (.fbin 21 .add .f64 18 19) .normal u21 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) (vb := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) (v := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs22 : StepCall diagTieProg u21 (.fbin 21 .add .f64 21 20) .normal u22 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) (vb := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) (v := .f64 S02)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S02]
    have hs23 : StepCall diagTieProg u22 (.fbin 22 .mul .f64 15 15) .normal u23 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q9 q3)) (vb := .f64 (nwSub q9 q3)) (v := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs24 : StepCall diagTieProg u23 (.fbin 23 .mul .f64 16 16) .normal u24 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q10 q4)) (vb := .f64 (nwSub q10 q4)) (v := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs25 : StepCall diagTieProg u24 (.fbin 24 .mul .f64 17 17) .normal u25 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q11 q5)) (vb := .f64 (nwSub q11 q5)) (v := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs26 : StepCall diagTieProg u25 (.fbin 25 .add .f64 22 23) .normal u26 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) (vb := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) (v := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs27 : StepCall diagTieProg u26 (.fbin 25 .add .f64 25 24) .normal u27 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) (vb := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) (v := .f64 S13)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S13]
    have hs28 : StepCall diagTieProg u27 (.fbin 26 .lt .f64 25 21) .normal u28 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 S13) (vb := .f64 S02) (v := .int IntTy.i32 0)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, S02, S13] at hlt ⊢; exact hlt
    have hbr : StepCall diagTieProg u28 (.branch 26 1 2) (.jump 2) u28 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.truthy]
    let u29 := { u28 with locals := u28.locals.upd 27 (.int IntTy.u32 1) }
    have hc29 : StepCall diagTieProg u28 (.const 27 (.int IntTy.u32 1)) .normal u29 := StepCall.lift StepF.const
    have hret : StepCall diagTieProg u29 (.ret (some 27)) (.ret (some (.int IntTy.u32 1))) u29 := by
      apply StepCall.lift; apply StepF.retSome; rfl
    have hrun : BlockRunsCall diagTieProg s diagTieFunc 0 (.ret (some (.int IntTy.u32 1))) u29 := by
      unfold diagTieFunc
      exact BlockRunsCall.jump (RunsCall.step hs12 <| RunsCall.step hs13 <| RunsCall.step hs14 <|
        RunsCall.step hs15 <| RunsCall.step hs16 <| RunsCall.step hs17 <|
        RunsCall.step hs18 <| RunsCall.step hs19 <| RunsCall.step hs20 <|
        RunsCall.step hs21 <| RunsCall.step hs22 <| RunsCall.step hs23 <|
        RunsCall.step hs24 <| RunsCall.step hs25 <| RunsCall.step hs26 <|
        RunsCall.step hs27 <| RunsCall.step hs28 (RunsCall.stop hbr (by simp)))
        (BlockRunsCall.ret (RunsCall.step hc29 (RunsCall.stop hret (by simp))))
    have hdiag : diagTie q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 = 1 := by
      simp [diagTie, S02, S13, hlt]
    refine ⟨u29, ?_, ?_⟩
    · simpa [S02, S13, hlt] using hrun
    · rfl

theorem diag_tie_refines_gen (p : Prog) (s : State) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : Nat)
    (h0 : s.locals 0 = some (.f64 q0)) (h1 : s.locals 1 = some (.f64 q1))
    (h2 : s.locals 2 = some (.f64 q2)) (h3 : s.locals 3 = some (.f64 q3))
    (h4 : s.locals 4 = some (.f64 q4)) (h5 : s.locals 5 = some (.f64 q5))
    (h6 : s.locals 6 = some (.f64 q6)) (h7 : s.locals 7 = some (.f64 q7))
    (h8 : s.locals 8 = some (.f64 q8)) (h9 : s.locals 9 = some (.f64 q9))
    (h10 : s.locals 10 = some (.f64 q10)) (h11 : s.locals 11 = some (.f64 q11)) :
    ∃ sF, BlockRunsCall p s diagTieFunc 0
      (.ret (some (.int IntTy.u32 (diagTie q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11)))) sF ∧
      sF.mem = s.mem := by
  dsimp [diagTie]
  let S02 := nwAdd (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1))) (nwMul (nwSub q8 q2) (nwSub q8 q2))
  let S13 := nwAdd (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4))) (nwMul (nwSub q11 q5) (nwSub q11 q5))
  by_cases hlt : Float.lt (Memory.f64Of S13) (Memory.f64Of S02) = true
  · let u12 := { s with locals := s.locals.upd 12 (.f64 (nwSub q6 q0)) }
    let u13 := { u12 with locals := u12.locals.upd 13 (.f64 (nwSub q7 q1)) }
    let u14 := { u13 with locals := u13.locals.upd 14 (.f64 (nwSub q8 q2)) }
    let u15 := { u14 with locals := u14.locals.upd 15 (.f64 (nwSub q9 q3)) }
    let u16 := { u15 with locals := u15.locals.upd 16 (.f64 (nwSub q10 q4)) }
    let u17 := { u16 with locals := u16.locals.upd 17 (.f64 (nwSub q11 q5)) }
    let u18 := { u17 with locals := u17.locals.upd 18 (.f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) }
    let u19 := { u18 with locals := u18.locals.upd 19 (.f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) }
    let u20 := { u19 with locals := u19.locals.upd 20 (.f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) }
    let u21 := { u20 with locals := u20.locals.upd 21 (.f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) }
    let u22 := { u21 with locals := u21.locals.upd 21 (.f64 S02) }
    let u23 := { u22 with locals := u22.locals.upd 22 (.f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) }
    let u24 := { u23 with locals := u23.locals.upd 23 (.f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) }
    let u25 := { u24 with locals := u24.locals.upd 24 (.f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) }
    let u26 := { u25 with locals := u25.locals.upd 25 (.f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) }
    let u27 := { u26 with locals := u26.locals.upd 25 (.f64 S13) }
    let u28 := { u27 with locals := u27.locals.upd 26 (.int IntTy.i32 1) }
    have hs12 : StepCall p s (.fbin 12 .sub .f64 6 0) .normal u12 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q6) (vb := .f64 q0) (v := .f64 (nwSub q6 q0))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h6
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h0
      · simp [Memory.evalFBin, nwSub]
    have hs13 : StepCall p u12 (.fbin 13 .sub .f64 7 1) .normal u13 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q7) (vb := .f64 q1) (v := .f64 (nwSub q7 q1))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h7
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h1
      · simp [Memory.evalFBin, nwSub]
    have hs14 : StepCall p u13 (.fbin 14 .sub .f64 8 2) .normal u14 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q8) (vb := .f64 q2) (v := .f64 (nwSub q8 q2))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h8
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h2
      · simp [Memory.evalFBin, nwSub]
    have hs15 : StepCall p u14 (.fbin 15 .sub .f64 9 3) .normal u15 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q9) (vb := .f64 q3) (v := .f64 (nwSub q9 q3))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h9
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h3
      · simp [Memory.evalFBin, nwSub]
    have hs16 : StepCall p u15 (.fbin 16 .sub .f64 10 4) .normal u16 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q10) (vb := .f64 q4) (v := .f64 (nwSub q10 q4))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h10
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h4
      · simp [Memory.evalFBin, nwSub]
    have hs17 : StepCall p u16 (.fbin 17 .sub .f64 11 5) .normal u17 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q11) (vb := .f64 q5) (v := .f64 (nwSub q11 q5))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h11
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h5
      · simp [Memory.evalFBin, nwSub]
    have hs18 : StepCall p u17 (.fbin 18 .mul .f64 12 12) .normal u18 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q6 q0)) (vb := .f64 (nwSub q6 q0)) (v := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs19 : StepCall p u18 (.fbin 19 .mul .f64 13 13) .normal u19 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q7 q1)) (vb := .f64 (nwSub q7 q1)) (v := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs20 : StepCall p u19 (.fbin 20 .mul .f64 14 14) .normal u20 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q8 q2)) (vb := .f64 (nwSub q8 q2)) (v := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs21 : StepCall p u20 (.fbin 21 .add .f64 18 19) .normal u21 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) (vb := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) (v := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs22 : StepCall p u21 (.fbin 21 .add .f64 21 20) .normal u22 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) (vb := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) (v := .f64 S02)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S02]
    have hs23 : StepCall p u22 (.fbin 22 .mul .f64 15 15) .normal u23 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q9 q3)) (vb := .f64 (nwSub q9 q3)) (v := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs24 : StepCall p u23 (.fbin 23 .mul .f64 16 16) .normal u24 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q10 q4)) (vb := .f64 (nwSub q10 q4)) (v := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs25 : StepCall p u24 (.fbin 24 .mul .f64 17 17) .normal u25 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q11 q5)) (vb := .f64 (nwSub q11 q5)) (v := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs26 : StepCall p u25 (.fbin 25 .add .f64 22 23) .normal u26 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) (vb := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) (v := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs27 : StepCall p u26 (.fbin 25 .add .f64 25 24) .normal u27 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) (vb := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) (v := .f64 S13)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S13]
    have hs28 : StepCall p u27 (.fbin 26 .lt .f64 25 21) .normal u28 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 S13) (vb := .f64 S02) (v := .int IntTy.i32 1)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, S02, S13] at hlt ⊢; exact hlt
    have hbr : StepCall p u28 (.branch 26 1 2) (.jump 1) u28 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.truthy]
    let u29 := { u28 with locals := u28.locals.upd 27 (.int IntTy.u32 0) }
    have hc29 : StepCall p u28 (.const 27 (.int IntTy.u32 0)) .normal u29 := StepCall.lift StepF.const
    have hret : StepCall p u29 (.ret (some 27)) (.ret (some (.int IntTy.u32 0))) u29 := by
      apply StepCall.lift; apply StepF.retSome; rfl
    have hrun : BlockRunsCall p s diagTieFunc 0 (.ret (some (.int IntTy.u32 0))) u29 := by
      unfold diagTieFunc
      exact BlockRunsCall.jump (RunsCall.step hs12 <| RunsCall.step hs13 <| RunsCall.step hs14 <|
        RunsCall.step hs15 <| RunsCall.step hs16 <| RunsCall.step hs17 <|
        RunsCall.step hs18 <| RunsCall.step hs19 <| RunsCall.step hs20 <|
        RunsCall.step hs21 <| RunsCall.step hs22 <| RunsCall.step hs23 <|
        RunsCall.step hs24 <| RunsCall.step hs25 <| RunsCall.step hs26 <|
        RunsCall.step hs27 <| RunsCall.step hs28 (RunsCall.stop hbr (by simp)))
        (BlockRunsCall.ret (RunsCall.step hc29 (RunsCall.stop hret (by simp))))
    have hdiag : diagTie q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 = 0 := by
      simp [diagTie, S02, S13, hlt]
    refine ⟨u29, ?_, ?_⟩
    · simpa [S02, S13, hlt] using hrun
    · rfl
  · let u12 := { s with locals := s.locals.upd 12 (.f64 (nwSub q6 q0)) }
    let u13 := { u12 with locals := u12.locals.upd 13 (.f64 (nwSub q7 q1)) }
    let u14 := { u13 with locals := u13.locals.upd 14 (.f64 (nwSub q8 q2)) }
    let u15 := { u14 with locals := u14.locals.upd 15 (.f64 (nwSub q9 q3)) }
    let u16 := { u15 with locals := u15.locals.upd 16 (.f64 (nwSub q10 q4)) }
    let u17 := { u16 with locals := u16.locals.upd 17 (.f64 (nwSub q11 q5)) }
    let u18 := { u17 with locals := u17.locals.upd 18 (.f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) }
    let u19 := { u18 with locals := u18.locals.upd 19 (.f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) }
    let u20 := { u19 with locals := u19.locals.upd 20 (.f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) }
    let u21 := { u20 with locals := u20.locals.upd 21 (.f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) }
    let u22 := { u21 with locals := u21.locals.upd 21 (.f64 S02) }
    let u23 := { u22 with locals := u22.locals.upd 22 (.f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) }
    let u24 := { u23 with locals := u23.locals.upd 23 (.f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) }
    let u25 := { u24 with locals := u24.locals.upd 24 (.f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) }
    let u26 := { u25 with locals := u25.locals.upd 25 (.f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) }
    let u27 := { u26 with locals := u26.locals.upd 25 (.f64 S13) }
    let u28 := { u27 with locals := u27.locals.upd 26 (.int IntTy.i32 0) }
    have hs12 : StepCall p s (.fbin 12 .sub .f64 6 0) .normal u12 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q6) (vb := .f64 q0) (v := .f64 (nwSub q6 q0))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h6
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h0
      · simp [Memory.evalFBin, nwSub]
    have hs13 : StepCall p u12 (.fbin 13 .sub .f64 7 1) .normal u13 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q7) (vb := .f64 q1) (v := .f64 (nwSub q7 q1))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h7
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h1
      · simp [Memory.evalFBin, nwSub]
    have hs14 : StepCall p u13 (.fbin 14 .sub .f64 8 2) .normal u14 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q8) (vb := .f64 q2) (v := .f64 (nwSub q8 q2))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h8
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h2
      · simp [Memory.evalFBin, nwSub]
    have hs15 : StepCall p u14 (.fbin 15 .sub .f64 9 3) .normal u15 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q9) (vb := .f64 q3) (v := .f64 (nwSub q9 q3))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h9
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h3
      · simp [Memory.evalFBin, nwSub]
    have hs16 : StepCall p u15 (.fbin 16 .sub .f64 10 4) .normal u16 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q10) (vb := .f64 q4) (v := .f64 (nwSub q10 q4))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h10
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h4
      · simp [Memory.evalFBin, nwSub]
    have hs17 : StepCall p u16 (.fbin 17 .sub .f64 11 5) .normal u17 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 q11) (vb := .f64 q5) (v := .f64 (nwSub q11 q5))
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h11
      · simpa [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd] using h5
      · simp [Memory.evalFBin, nwSub]
    have hs18 : StepCall p u17 (.fbin 18 .mul .f64 12 12) .normal u18 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q6 q0)) (vb := .f64 (nwSub q6 q0)) (v := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs19 : StepCall p u18 (.fbin 19 .mul .f64 13 13) .normal u19 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q7 q1)) (vb := .f64 (nwSub q7 q1)) (v := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs20 : StepCall p u19 (.fbin 20 .mul .f64 14 14) .normal u20 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q8 q2)) (vb := .f64 (nwSub q8 q2)) (v := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs21 : StepCall p u20 (.fbin 21 .add .f64 18 19) .normal u21 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q6 q0) (nwSub q6 q0))) (vb := .f64 (nwMul (nwSub q7 q1) (nwSub q7 q1))) (v := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs22 : StepCall p u21 (.fbin 21 .add .f64 21 20) .normal u22 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q6 q0) (nwSub q6 q0)) (nwMul (nwSub q7 q1) (nwSub q7 q1)))) (vb := .f64 (nwMul (nwSub q8 q2) (nwSub q8 q2))) (v := .f64 S02)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S02]
    have hs23 : StepCall p u22 (.fbin 22 .mul .f64 15 15) .normal u23 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q9 q3)) (vb := .f64 (nwSub q9 q3)) (v := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs24 : StepCall p u23 (.fbin 23 .mul .f64 16 16) .normal u24 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q10 q4)) (vb := .f64 (nwSub q10 q4)) (v := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs25 : StepCall p u24 (.fbin 24 .mul .f64 17 17) .normal u25 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwSub q11 q5)) (vb := .f64 (nwSub q11 q5)) (v := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5)))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwMul]
    have hs26 : StepCall p u25 (.fbin 25 .add .f64 22 23) .normal u26 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwMul (nwSub q9 q3) (nwSub q9 q3))) (vb := .f64 (nwMul (nwSub q10 q4) (nwSub q10 q4))) (v := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4))))
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd]
    have hs27 : StepCall p u26 (.fbin 25 .add .f64 25 24) .normal u27 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 (nwAdd (nwMul (nwSub q9 q3) (nwSub q9 q3)) (nwMul (nwSub q10 q4) (nwSub q10 q4)))) (vb := .f64 (nwMul (nwSub q11 q5) (nwSub q11 q5))) (v := .f64 S13)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, nwAdd, S13]
    have hs28 : StepCall p u27 (.fbin 26 .lt .f64 25 21) .normal u28 := by
      apply StepCall.lift; apply StepF.fbin (va := .f64 S13) (vb := .f64 S02) (v := .int IntTy.i32 0)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, S02, S13] at hlt ⊢; exact hlt
    have hbr : StepCall p u28 (.branch 26 1 2) (.jump 2) u28 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, Locals.upd]
      · simp [Memory.truthy]
    let u29 := { u28 with locals := u28.locals.upd 27 (.int IntTy.u32 1) }
    have hc29 : StepCall p u28 (.const 27 (.int IntTy.u32 1)) .normal u29 := StepCall.lift StepF.const
    have hret : StepCall p u29 (.ret (some 27)) (.ret (some (.int IntTy.u32 1))) u29 := by
      apply StepCall.lift; apply StepF.retSome; rfl
    have hrun : BlockRunsCall p s diagTieFunc 0 (.ret (some (.int IntTy.u32 1))) u29 := by
      unfold diagTieFunc
      exact BlockRunsCall.jump (RunsCall.step hs12 <| RunsCall.step hs13 <| RunsCall.step hs14 <|
        RunsCall.step hs15 <| RunsCall.step hs16 <| RunsCall.step hs17 <|
        RunsCall.step hs18 <| RunsCall.step hs19 <| RunsCall.step hs20 <|
        RunsCall.step hs21 <| RunsCall.step hs22 <| RunsCall.step hs23 <|
        RunsCall.step hs24 <| RunsCall.step hs25 <| RunsCall.step hs26 <|
        RunsCall.step hs27 <| RunsCall.step hs28 (RunsCall.stop hbr (by simp)))
        (BlockRunsCall.ret (RunsCall.step hc29 (RunsCall.stop hret (by simp))))
    have hdiag : diagTie q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 = 1 := by
      simp [diagTie, S02, S13, hlt]
    refine ⟨u29, ?_, ?_⟩
    · simpa [S02, S13, hlt] using hrun
    · rfl

end Obj.C0
