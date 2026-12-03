import Obj.C0.EarGuardCanon

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! The geometry block (label 6) reloads the three p2d points for the current
`prev`/`cur`/`next`, computes `orient2d`, and writes the raw value into the
decision input register 65. Pointer registers 0-3 are saved and restored so
the clip body can still use them. -/

theorem ear_geometry_step (s : State)
    (ob oo kb ko nb no pb po p2b p2o : Nat) (O K N P P2 : Block)
    (prev cur next : Nat) (a0 a1 b0 b1 c0 c1 raw : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hP2 : s.mem p2b = some P2)
    (hbprev : p2o + prev * 16 + 16 ≤ P2.length)
    (hbcur : p2o + cur * 16 + 16 ≤ P2.length)
    (hbnext : p2o + next * 16 + 16 ≤ P2.length)
    (ha0 : pf64d P2 p2o (prev * 16) = a0)
    (ha1 : pf64d P2 p2o (prev * 16 + 8) = a1)
    (hb0 : pf64d P2 p2o (cur * 16) = b0)
    (hb1 : pf64d P2 p2o (cur * 16 + 8) = b1)
    (hc0 : pf64d P2 p2o (next * 16) = c0)
    (hc1 : pf64d P2 p2o (next * 16 + 8) = c1)
    (hraw : raw = orient2d a0 a1 b0 b1 c0 c1)
    (hro : s.ro = false)
    (v : Val) (b : Bool) (h89 : s.locals 89 = some v)
    (htruthy : Memory.truthy v = .ok b) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 5) (.jump (if b then 7 else 1)) sF ∧
      sF.locals 65 = some (.f64 raw) ∧
      sF.locals 0 = some (.ptr ob oo) ∧ sF.locals 1 = some (.ptr kb ko) ∧
      sF.locals 2 = some (.ptr nb no) ∧ sF.locals 3 = some (.ptr pb po) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 65 → r ≠ 82 → r ≠ 83 → r ≠ 84 → r ≠ 85 → r ≠ 86 → r ≠ 87 → r ≠ 88 →
        sF.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 82 (.ptr ob oo) }
  have hm82 : StepCall earMemLoopProg s (.mov 82 0) .normal u1 :=
    StepCall.lift (StepF.mov h0)
  let u2 := { u1 with locals := u1.locals.upd 83 (.ptr kb ko) }
  have hm83 : StepCall earMemLoopProg u1 (.mov 83 1) .normal u2 := by
    exact StepCall.lift (StepF.mov (by simpa [u1, Locals.upd] using h1))
  let u3 := { u2 with locals := u2.locals.upd 84 (.ptr nb no) }
  have hm84 : StepCall earMemLoopProg u2 (.mov 84 2) .normal u3 := by
    exact StepCall.lift (StepF.mov (by simpa [u2, u1, Locals.upd] using h2))
  let u4 := { u3 with locals := u3.locals.upd 85 (.ptr pb po) }
  have hm85 : StepCall earMemLoopProg u3 (.mov 85 3) .normal u4 := by
    exact StepCall.lift (StepF.mov (by simpa [u3, u2, u1, Locals.upd] using h3))
  -- prev point
  have hptra : Memory.ptrAddN u4.mem (.ptr p2b p2o) (prev * 16) =
      .ok (.ptr p2b (p2o + prev * 16)) := by
    simpa [u4, u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := p2b) (o := p2o) (R := P2)
      (q := prev * 16) hP2 (by omega)
  let u5 := { u4 with locals := u4.locals.upd 86 (.ptr p2b (p2o + prev * 16)) }
  have hixa : StepCall earMemLoopProg u4 (.index 86 81 20 16) .normal u5 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr p2b p2o) (t := IntTy.u32) (n := prev)
      (p' := .ptr p2b (p2o + prev * 16))
    · simpa [u5, u4, u3, u2, u1, Locals.upd] using h81
    · simpa [u5, u4, u3, u2, u1, Locals.upd] using h20
    · simpa [u5, Locals.upd] using hptra
  have hloada0 : Memory.load u5.mem (.f64) (.ptr p2b (p2o + prev * 16)) =
      .ok (.f64 a0) := by
    have hb : p2o + prev * 16 + 8 ≤ P2.length := by omega
    have hb' : p2o + (prev * 16 + 8) ≤ P2.length := by omega
    simp [Memory.load, readBytes, hP2, hb, hb', u5, u4, u3, u2, u1]
    simpa [pf64d, Nat.add_assoc] using ha0
  let u6 := { u5 with locals := u5.locals.upd 0 (.f64 a0) }
  have hlda0 : StepCall earMemLoopProg u5 (.load 0 (.f64) 86) .normal u6 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + prev * 16)) (v := .f64 a0)
    · rfl
    · simpa [u6, Locals.upd] using hloada0
  have hflda : Memory.ptrAddN u6.mem (.ptr p2b (p2o + prev * 16)) 8 =
      .ok (.ptr p2b (p2o + prev * 16 + 8)) := by
    simpa [u6, u5, u4, u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := p2b)
      (o := p2o + prev * 16) (R := P2) (q := 8) (by simpa [u6, u5, u4, u3, u2, u1] using hP2) (by omega)
  let u7 := { u6 with locals := u6.locals.upd 87 (.ptr p2b (p2o + prev * 16 + 8)) }
  have hfa : StepCall earMemLoopProg u6 (.field 87 86 8) .normal u7 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr p2b (p2o + prev * 16)) (p' := .ptr p2b (p2o + prev * 16 + 8))
    · rfl
    · simpa [u7, Locals.upd] using hflda
  have hloada1 : Memory.load u7.mem (.f64) (.ptr p2b (p2o + prev * 16 + 8)) =
      .ok (.f64 a1) := by
    have hb : p2o + prev * 16 + 8 + 8 ≤ P2.length := by omega
    have hb' : p2o + (prev * 16 + 8 + 8) ≤ P2.length := by omega
    simp [Memory.load, readBytes, hP2, hb, hb', u7, u6, u5, u4, u3, u2, u1]
    simpa [pf64d, Nat.add_assoc] using ha1
  let u8 := { u7 with locals := u7.locals.upd 1 (.f64 a1) }
  have hlda1 : StepCall earMemLoopProg u7 (.load 1 (.f64) 87) .normal u8 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + prev * 16 + 8)) (v := .f64 a1)
    · rfl
    · simpa [u8, Locals.upd] using hloada1
  -- cur point
  have hptra2 : Memory.ptrAddN u8.mem (.ptr p2b p2o) (cur * 16) =
      .ok (.ptr p2b (p2o + cur * 16)) := by
    simpa [u8, u7, u6, u5, u4, u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := p2b) (o := p2o) (R := P2)
      (q := cur * 16) hP2 (by omega)
  let u9 := { u8 with locals := u8.locals.upd 86 (.ptr p2b (p2o + cur * 16)) }
  have hixb : StepCall earMemLoopProg u8 (.index 86 81 21 16) .normal u9 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr p2b p2o) (t := IntTy.u32) (n := cur)
      (p' := .ptr p2b (p2o + cur * 16))
    · simpa [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h81
    · simpa [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h21
    · simpa [u9, Locals.upd] using hptra2
  have hloadb0 : Memory.load u9.mem (.f64) (.ptr p2b (p2o + cur * 16)) =
      .ok (.f64 b0) := by
    have hb : p2o + cur * 16 + 8 ≤ P2.length := by omega
    have hb' : p2o + (cur * 16 + 8) ≤ P2.length := by omega
    simp [Memory.load, readBytes, hP2, hb, hb', u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simpa [pf64d, Nat.add_assoc] using hb0
  let u10 := { u9 with locals := u9.locals.upd 2 (.f64 b0) }
  have hldb0 : StepCall earMemLoopProg u9 (.load 2 (.f64) 86) .normal u10 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + cur * 16)) (v := .f64 b0)
    · rfl
    · simpa [u10, Locals.upd] using hloadb0
  have hfldb : Memory.ptrAddN u10.mem (.ptr p2b (p2o + cur * 16)) 8 =
      .ok (.ptr p2b (p2o + cur * 16 + 8)) := by
    simpa [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := p2b)
      (o := p2o + cur * 16) (R := P2) (q := 8) (by simpa [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using hP2) (by omega)
  let u11 := { u10 with locals := u10.locals.upd 87 (.ptr p2b (p2o + cur * 16 + 8)) }
  have hfb : StepCall earMemLoopProg u10 (.field 87 86 8) .normal u11 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr p2b (p2o + cur * 16)) (p' := .ptr p2b (p2o + cur * 16 + 8))
    · rfl
    · simpa [u11, Locals.upd] using hfldb
  have hloadb1 : Memory.load u11.mem (.f64) (.ptr p2b (p2o + cur * 16 + 8)) =
      .ok (.f64 b1) := by
    have hb : p2o + cur * 16 + 8 + 8 ≤ P2.length := by omega
    have hb' : p2o + (cur * 16 + 8 + 8) ≤ P2.length := by omega
    simp [Memory.load, readBytes, hP2, hb, hb', u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simpa [pf64d, Nat.add_assoc] using hb1
  let u12 := { u11 with locals := u11.locals.upd 3 (.f64 b1) }
  have hldb1 : StepCall earMemLoopProg u11 (.load 3 (.f64) 87) .normal u12 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + cur * 16 + 8)) (v := .f64 b1)
    · rfl
    · simpa [u12, Locals.upd] using hloadb1
  -- next point
  have hptra3 : Memory.ptrAddN u12.mem (.ptr p2b p2o) (next * 16) =
      .ok (.ptr p2b (p2o + next * 16)) := by
    simpa [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := p2b) (o := p2o) (R := P2)
      (q := next * 16) hP2 (by omega)
  let u13 := { u12 with locals := u12.locals.upd 86 (.ptr p2b (p2o + next * 16)) }
  have hixc : StepCall earMemLoopProg u12 (.index 86 81 22 16) .normal u13 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr p2b p2o) (t := IntTy.u32) (n := next)
      (p' := .ptr p2b (p2o + next * 16))
    · simpa [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h81
    · simpa [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h22
    · simpa [u13, Locals.upd] using hptra3
  have hloadc0 : Memory.load u13.mem (.f64) (.ptr p2b (p2o + next * 16)) =
      .ok (.f64 c0) := by
    have hb : p2o + next * 16 + 8 ≤ P2.length := by omega
    have hb' : p2o + (next * 16 + 8) ≤ P2.length := by omega
    simp [Memory.load, readBytes, hP2, hb, hb', u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simpa [pf64d, Nat.add_assoc] using hc0
  let u14 := { u13 with locals := u13.locals.upd 4 (.f64 c0) }
  have hldc0 : StepCall earMemLoopProg u13 (.load 4 (.f64) 86) .normal u14 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + next * 16)) (v := .f64 c0)
    · rfl
    · simpa [u14, Locals.upd] using hloadc0
  have hfldc : Memory.ptrAddN u14.mem (.ptr p2b (p2o + next * 16)) 8 =
      .ok (.ptr p2b (p2o + next * 16 + 8)) := by
    simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := p2b)
      (o := p2o + next * 16) (R := P2) (q := 8) (by simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using hP2) (by omega)
  let u15 := { u14 with locals := u14.locals.upd 87 (.ptr p2b (p2o + next * 16 + 8)) }
  have hfc : StepCall earMemLoopProg u14 (.field 87 86 8) .normal u15 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr p2b (p2o + next * 16)) (p' := .ptr p2b (p2o + next * 16 + 8))
    · rfl
    · simpa [u15, Locals.upd] using hfldc
  have hloadc1 : Memory.load u15.mem (.f64) (.ptr p2b (p2o + next * 16 + 8)) =
      .ok (.f64 c1) := by
    have hb : p2o + next * 16 + 8 + 8 ≤ P2.length := by omega
    have hb' : p2o + (next * 16 + 8 + 8) ≤ P2.length := by omega
    simp [Memory.load, readBytes, hP2, hb, hb', u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simpa [pf64d, Nat.add_assoc] using hc1
  let u16 := { u15 with locals := u15.locals.upd 5 (.f64 c1) }
  have hldc1 : StepCall earMemLoopProg u15 (.load 5 (.f64) 87) .normal u16 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + next * 16 + 8)) (v := .f64 c1)
    · rfl
    · simpa [u16, Locals.upd] using hloadc1
  -- orient2d call
  obtain ⟨sO, hOCall, hOraw, hOmem, hOro, hOloc⟩ :=
    ear_orient2d_call 88 u16 a0 a1 b0 b1 c0 c1
      rfl rfl rfl rfl rfl rfl  -- restore pointer registers and write raw
  let u17 := { sO with locals := sO.locals.upd 0 (.ptr ob oo) }
  have hs82 : sO.locals 82 = some (.ptr ob oo) := by
    rw [hOloc 82 (by decide)]
    simp [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
  have hm0 : StepCall earMemLoopProg sO (.mov 0 82) .normal u17 := by
    exact StepCall.lift (StepF.mov hs82)
  let u18 := { u17 with locals := u17.locals.upd 1 (.ptr kb ko) }
  have hs83 : u17.locals 83 = some (.ptr kb ko) := by
    simp [u17, Locals.upd]
    rw [hOloc 83 (by decide)]
    simp [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, Locals.upd]
  have hm1 : StepCall earMemLoopProg u17 (.mov 1 83) .normal u18 := by
    exact StepCall.lift (StepF.mov hs83)
  let u19 := { u18 with locals := u18.locals.upd 2 (.ptr nb no) }
  have hs84 : u18.locals 84 = some (.ptr nb no) := by
    simp [u18, u17, Locals.upd]
    rw [hOloc 84 (by decide)]
    simp [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, Locals.upd]
  have hm2 : StepCall earMemLoopProg u18 (.mov 2 84) .normal u19 := by
    exact StepCall.lift (StepF.mov hs84)
  let u20 := { u19 with locals := u19.locals.upd 3 (.ptr pb po) }
  have hs85 : u19.locals 85 = some (.ptr pb po) := by
    simp [u19, u18, u17, Locals.upd]
    rw [hOloc 85 (by decide)]
    simp [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd]
  have hm3 : StepCall earMemLoopProg u19 (.mov 3 85) .normal u20 := by
    exact StepCall.lift (StepF.mov hs85)
  let u21 := { u20 with locals := u20.locals.upd 65 (.f64 raw) }
  have hm65 : StepCall earMemLoopProg u20 (.mov 65 88) .normal u21 := by
    apply StepCall.lift
    apply StepF.mov
    simpa [u20, u19, u18, u17, Locals.upd, hraw] using hOraw
  have hs89 : sO.locals 89 = some v := by
    rw [hOloc 89 (by decide)]
    simp [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    exact h89
  have hj : StepCall earMemLoopProg u21 (.branch 89 7 1) (.jump (if b then 7 else 1)) u21 :=
    StepCall.lift (StepF.branch (v := v) (b := b)
      (by simpa [u21, u20, u19, u18, u17, Locals.upd] using hs89)
      htruthy)
  refine ⟨u21, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [earMemLoopFunc_block5]
    exact RunsCall.step hm82 <| RunsCall.step hm83 <| RunsCall.step hm84 <|
      RunsCall.step hm85 <| RunsCall.step hixa <| RunsCall.step hlda0 <|
      RunsCall.step hfa <| RunsCall.step hlda1 <| RunsCall.step hixb <|
      RunsCall.step hldb0 <| RunsCall.step hfb <| RunsCall.step hldb1 <|
      RunsCall.step hixc <| RunsCall.step hldc0 <| RunsCall.step hfc <|
      RunsCall.step hldc1 <| RunsCall.step hOCall <| RunsCall.step hm0 <|
      RunsCall.step hm1 <| RunsCall.step hm2 <| RunsCall.step hm3 <|
      RunsCall.step hm65 <| RunsCall.stop (rest := []) hj (by simp)
  · rfl
  · simp [u21, u20, u19, u18, u17, Locals.upd]
  · simp [u21, u20, u19, u18, Locals.upd]
  · simp [u21, u20, u19, Locals.upd]
  · simp [u21, u20, Locals.upd]
  · simpa [u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using hOmem
  · constructor
    · simpa [u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using hOro
    · intro r h4 h5 h65 h82 h83 h84 h85 h86 h87 h88
      by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;> by_cases hr2 : r = 2 <;>
        by_cases hr3 : r = 3 <;>
        simp [u21, u20, u19, u18, u17, Locals.upd, h4, h5, h65, h82, h83, h84, h85, h86,
          h87, h88, hr0, hr1, hr2, hr3, h0, h1, h2, h3]
      rw [hOloc r (by omega)]
      simp [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1,
        Locals.upd, h4, h5, h65, h82, h83, h84, h85, h86, h87, h88,
        hr0, hr1, hr2, hr3]

end Obj.C0
