import Obj.C0.EarScanCallStep

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-- Load one 2D point pair into `dst0`/`dst1` using index register `ireg`. -/
theorem p2Load_runs {p : Prog}
    (s0 : State) (p2b p2o ireg i dst0 dst1 x y : Nat) (P2 : Block)
    (h81 : s0.locals 81 = some (.ptr p2b p2o))
    (hi : s0.locals ireg = some (.int IntTy.u32 i))
    (hP2 : s0.mem p2b = some P2)
    (hx : Cell P2 (p2o + i * 16) 8 x)
    (hy : Cell P2 (p2o + i * 16 + 8) 8 y)
    (h030 : dst0 ≠ 30) (h031 : dst0 ≠ 31)
    (h130 : dst1 ≠ 30) (h131 : dst1 ≠ 31) (h01 : dst0 ≠ dst1)
    (h810 : dst0 ≠ 81) (h811 : dst1 ≠ 81) :
    ∃ sF, RunsCall p s0
      [.index 30 81 ireg 16, .load dst0 (.f64) 30, .field 31 30 8, .load dst1 (.f64) 31]
      .normal sF ∧
      sF.locals dst0 = some (.f64 x) ∧ sF.locals dst1 = some (.f64 y) ∧
      sF.locals 81 = some (.ptr p2b p2o) ∧ sF.mem = s0.mem ∧ sF.ro = s0.ro ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ dst0 → r ≠ dst1 → sF.locals r = s0.locals r) := by
  have hb : p2o + i * 16 + 8 ≤ P2.length := hx.1
  have hptr : Memory.ptrAddN s0.mem (.ptr p2b p2o) (i * 16) =
      .ok (.ptr p2b (p2o + i * 16)) := by
    simpa using ptrAddN_eq (m := s0.mem) (b := p2b) (o := p2o) (R := P2)
      (q := i * 16) hP2 (by omega)
  let b1 := { s0 with locals := s0.locals.upd 30 (.ptr p2b (p2o + i * 16)) }
  have hix : StepCall p s0 (.index 30 81 ireg 16) .normal b1 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr p2b p2o) (t := IntTy.u32) (n := i)
      (p' := .ptr p2b (p2o + i * 16))
    · simpa [b1, Locals.upd] using h81
    · simpa [b1, Locals.upd] using hi
    · simpa [b1, Locals.upd] using hptr
  have hlx : Memory.load b1.mem (.f64) (.ptr p2b (p2o + i * 16)) = .ok (.f64 x) :=
    load_f64_cell b1.mem p2b p2b (p2o + i * 16) x P2
      (by simpa [b1] using hP2) hx
  let b2 := { b1 with locals := b1.locals.upd dst0 (.f64 x) }
  have hld0 : StepCall p b1 (.load dst0 (.f64) 30) .normal b2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + i * 16)) (v := .f64 x)
    · rfl
    · simpa [b2, Locals.upd] using hlx
  have hptr2 : Memory.ptrAddN b2.mem (.ptr p2b (p2o + i * 16)) 8 =
      .ok (.ptr p2b (p2o + i * 16 + 8)) := by
    simpa [b2, b1] using ptrAddN_eq (m := b1.mem) (b := p2b) (o := p2o + i * 16)
      (R := P2) (q := 8) (by simpa [b2, b1] using hP2) (by omega)
  let b3 := { b2 with locals := b2.locals.upd 31 (.ptr p2b (p2o + i * 16 + 8)) }
  have hfld : StepCall p b2 (.field 31 30 8) .normal b3 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr p2b (p2o + i * 16)) (p' := .ptr p2b (p2o + i * 16 + 8))
    · simp [b2, b1, Locals.upd, h030, h030.symm]
    · simpa [b3, Locals.upd] using hptr2
  have hly : Memory.load b3.mem (.f64) (.ptr p2b (p2o + i * 16 + 8)) = .ok (.f64 y) :=
    load_f64_cell b3.mem p2b p2b (p2o + i * 16 + 8) y P2
      (by simpa [b3, b2, b1] using hP2) hy
  let b4 := { b3 with locals := b3.locals.upd dst1 (.f64 y) }
  have hld1 : StepCall p b3 (.load dst1 (.f64) 31) .normal b4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + i * 16 + 8)) (v := .f64 y)
    · rfl
    · simpa [b4, Locals.upd] using hly
  refine ⟨b4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hix (RunsCall.step hld0 (RunsCall.step hfld
      (RunsCall.step hld1 RunsCall.nil)))
  · simp [b4, b3, b2, b1, Locals.upd, h030, h030.symm, h031, h031.symm,
      h01, h01.symm]
  · simp [b4, b3, b2, b1, Locals.upd, h130, h130.symm, h131, h131.symm,
      h01, h01.symm]
  · simp [b4, b3, b2, b1, Locals.upd, h81, h810, h810.symm, h811, h811.symm]
  · simp [b4, b3, b2, b1]
  · simp [b4, b3, b2, b1]
  · intro r h30 h31 hd0 hd1
    simp [b4, b3, b2, b1, Locals.upd, h30, h31, hd0, hd1, h81,
      h030, h030.symm, h031, h031.symm, h130, h130.symm, h131, h131.symm,
      h01, h01.symm, h810, h810.symm, h811, h811.symm]

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- Instructions that fill the 15 scan argument registers from the loop state. -/
theorem scanPrologue_runs
    (s : State) (nb no rb ro p2b p2o prev cur next start : Nat)
    (N R P2 : Block)
    (x0 x1 x2 x3 x4 x5 wind eps : Nat)
    (h84 : s.locals 84 = some (.ptr nb no))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 96 = some (.f64 eps))
    (hN : s.mem nb = some N)
    (hcellN : Cell N (no + next * 4) 4 start)
    (hP2 : s.mem p2b = some P2)
    (hx0 : Cell P2 (p2o + prev * 16) 8 x0) (hx1 : Cell P2 (p2o + prev * 16 + 8) 8 x1)
    (hx2 : Cell P2 (p2o + cur * 16) 8 x2) (hx3 : Cell P2 (p2o + cur * 16 + 8) 8 x3)
    (hx4 : Cell P2 (p2o + next * 16) 8 x4) (hx5 : Cell P2 (p2o + next * 16 + 8) 8 x5) :
    ∃ sF, RunsCall blockedScanProg s scanPrologue .normal sF ∧
      sF.locals 0 = some (.f64 x0) ∧ sF.locals 1 = some (.f64 x1) ∧
      sF.locals 2 = some (.f64 x2) ∧ sF.locals 3 = some (.f64 x3) ∧
      sF.locals 4 = some (.f64 x4) ∧ sF.locals 5 = some (.f64 x5) ∧
      sF.locals 6 = some (.int IntTy.u32 0) ∧ sF.locals 7 = some (.int IntTy.u32 0) ∧
      sF.locals 8 = some (.f64 wind) ∧ sF.locals 9 = some (.f64 eps) ∧
      sF.locals 10 = some (.ptr nb no) ∧ sF.locals 11 = some (.ptr rb ro) ∧
      sF.locals 12 = some (.int IntTy.u32 start) ∧
      sF.locals 13 = some (.int IntTy.u32 prev) ∧
      sF.locals 14 = some (.ptr p2b p2o) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      sF.locals 82 = s.locals 82 ∧ sF.locals 83 = s.locals 83 ∧
      sF.locals 84 = s.locals 84 ∧ sF.locals 85 = s.locals 85 ∧
      sF.locals 20 = s.locals 20 ∧
      sF.locals 21 = s.locals 21 ∧
      sF.locals 22 = s.locals 22 ∧
      sF.locals 60 = s.locals 60 ∧
      sF.locals 61 = s.locals 61 ∧
      sF.locals 62 = s.locals 62 ∧
      sF.locals 63 = s.locals 63 ∧
      sF.locals 65 = s.locals 65 ∧
      sF.locals 66 = s.locals 66 ∧
      sF.locals 67 = s.locals 67 ∧
      sF.locals 81 = s.locals 81 ∧
      sF.locals 90 = s.locals 90 ∧
      sF.locals 91 = s.locals 91 ∧
      sF.locals 92 = s.locals 92 ∧
      sF.locals 15 = s.locals 15 ∧
      sF.locals 89 = s.locals 89 ∧ sF.locals 93 = s.locals 93 ∧
      sF.locals 94 = s.locals 94 := by
  let a1 := { s with locals := s.locals.upd 10 (.ptr nb no) }
  have hm10 : StepCall blockedScanProg s (.mov 10 84) .normal a1 :=
    StepCall.lift (StepF.mov h84)
  let a2 := { a1 with locals := a1.locals.upd 11 (.ptr rb ro) }
  have hm11 : StepCall blockedScanProg a1 (.mov 11 89) .normal a2 :=
    StepCall.lift (StepF.mov (by simpa [a1, Locals.upd] using h89))
  let a3 := { a2 with locals := a2.locals.upd 13 (.int IntTy.u32 prev) }
  have hm13 : StepCall blockedScanProg a2 (.mov 13 20) .normal a3 :=
    StepCall.lift (StepF.mov (by simpa [a2, a1, Locals.upd] using h20))
  let a4 := { a3 with locals := a3.locals.upd 14 (.ptr p2b p2o) }
  have hm14 : StepCall blockedScanProg a3 (.mov 14 81) .normal a4 :=
    StepCall.lift (StepF.mov (by simpa [a3, a2, a1, Locals.upd] using h81))
  let a5 := { a4 with locals := a4.locals.upd 8 (.f64 wind) }
  have hm8 : StepCall blockedScanProg a4 (.mov 8 66) .normal a5 :=
    StepCall.lift (StepF.mov (by simpa [a4, a3, a2, a1, Locals.upd] using h66))
  let a6 := { a5 with locals := a5.locals.upd 9 (.f64 eps) }
  have hm9 : StepCall blockedScanProg a5 (.mov 9 96) .normal a6 :=
    StepCall.lift (StepF.mov (by simpa [a5, a4, a3, a2, a1, Locals.upd] using h67))
  let a7 := { a6 with locals := a6.locals.upd 6 (.int IntTy.u32 0) }
  have hc6 : StepCall blockedScanProg a6 (.const 6 (.int IntTy.u32 0)) .normal a7 :=
    StepCall.lift StepF.const
  let a8 := { a7 with locals := a7.locals.upd 7 (.int IntTy.u32 0) }
  have hc7 : StepCall blockedScanProg a7 (.const 7 (.int IntTy.u32 0)) .normal a8 :=
    StepCall.lift StepF.const
  have hptrN : Memory.ptrAddN a8.mem (.ptr nb no) (next * 4) =
      .ok (.ptr nb (no + next * 4)) := by
    have hb : no + next * 4 + 4 ≤ N.length := hcellN.1
    simpa [a8, a7, a6, a5, a4, a3, a2, a1] using
      ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N) (q := next * 4) hN (by omega)
  let a9 := { a8 with locals := a8.locals.upd 12 (.ptr nb (no + next * 4)) }
  have hix12 : StepCall blockedScanProg a8 (.index 12 84 22 4) .normal a9 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := next)
      (p' := .ptr nb (no + next * 4))
    · simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd] using h84
    · simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd] using h22
    · simpa [a9, Locals.upd] using hptrN
  have hld12 : Memory.load a9.mem (.int IntTy.u32) (.ptr nb (no + next * 4)) =
      .ok (.int IntTy.u32 start) := by
    have hrb : readBytes a9.mem nb (no + next * 4) IntTy.u32.bytes =
        .ok (encodeLE IntTy.u32.bytes start) := by
      simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, IntTy.u32, IntTy.bytes] using
        readBytes_cell a9.mem nb (no + next * 4) 4 start N
          (by simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1] using hN) hcellN
    rw [Memory.load, hrb]
    simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
    simpa using hcellN.2.2
  let a10 := { a9 with locals := a9.locals.upd 12 (.int IntTy.u32 start) }
  have hlds : StepCall blockedScanProg a9 (.load 12 (.int IntTy.u32) 12) .normal a10 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr nb (no + next * 4)) (v := .int IntTy.u32 start)
    · simp [a9, a10, Locals.upd]
    · simpa [a10, a9] using hld12
  obtain ⟨p1, hrun1, hp10, hp11, hp81, hm1, hr1, hp1⟩ :=
    p2Load_runs a10 p2b p2o 20 prev 0 1 x0 x1 P2
      (by simpa [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1] using h81)
      h20 (by simpa [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1] using hP2) hx0 hx1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨p2, hrun2, hp22, hp23, hp81', hm2, hr2, hp2⟩ :=
    p2Load_runs p1 p2b p2o 21 cur 2 3 x2 x3 P2 hp81
      (by rw [hp1 21 (by decide) (by decide) (by decide) (by decide)]; exact h21)
      (by rw [hm1]; simpa [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1] using hP2) hx2 hx3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨p3, hrun3, hp34, hp35, hp81'', hm3, hr3, hp3⟩ :=
    p2Load_runs p2 p2b p2o 22 next 4 5 x4 x5 P2 hp81'
      (by rw [hp2 22 (by decide) (by decide) (by decide) (by decide),
              hp1 22 (by decide) (by decide) (by decide) (by decide)]; exact h22)
      (by rw [hm2, hm1]; simpa [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1] using hP2) hx4 hx5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ha10 : ∀ r, r ≠ 10 → r ≠ 11 → r ≠ 13 → r ≠ 14 → r ≠ 8 → r ≠ 9 →
      r ≠ 6 → r ≠ 7 → r ≠ 12 → a10.locals r = s.locals r := by
    intro r h10 h11 h13 h14 h8 h9 h6 h7 h12
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd,
      h10, h11, h13, h14, h8, h9, h6, h7, h12]
  refine ⟨p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scanPrologue]
    exact RunsCall.step hm10 (RunsCall.step hm11 (RunsCall.step hm13
      (RunsCall.step hm14 (RunsCall.step hm8 (RunsCall.step hm9
        (RunsCall.step hc6 (RunsCall.step hc7 (RunsCall.step hix12
          (RunsCall.step hlds (RunsCall.append_normal hrun1
            (RunsCall.append_normal hrun2 hrun3)))))))))))
  · have := hp3 0 (by decide) (by decide) (by decide) (by decide)
    rw [this, hp2 0 (by decide) (by decide) (by decide) (by decide)]
    exact hp10
  · have := hp3 1 (by decide) (by decide) (by decide) (by decide)
    rw [this, hp2 1 (by decide) (by decide) (by decide) (by decide)]
    exact hp11
  · rw [hp3 2 (by decide) (by decide) (by decide) (by decide)]; exact hp22
  · rw [hp3 3 (by decide) (by decide) (by decide) (by decide)]; exact hp23
  · exact hp34
  · exact hp35
  · rw [hp3 6 (by decide) (by decide) (by decide) (by decide),
        hp2 6 (by decide) (by decide) (by decide) (by decide),
        hp1 6 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 7 (by decide) (by decide) (by decide) (by decide),
        hp2 7 (by decide) (by decide) (by decide) (by decide),
        hp1 7 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 8 (by decide) (by decide) (by decide) (by decide),
        hp2 8 (by decide) (by decide) (by decide) (by decide),
        hp1 8 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 9 (by decide) (by decide) (by decide) (by decide),
        hp2 9 (by decide) (by decide) (by decide) (by decide),
        hp1 9 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 10 (by decide) (by decide) (by decide) (by decide),
        hp2 10 (by decide) (by decide) (by decide) (by decide),
        hp1 10 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 11 (by decide) (by decide) (by decide) (by decide),
        hp2 11 (by decide) (by decide) (by decide) (by decide),
        hp1 11 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 12 (by decide) (by decide) (by decide) (by decide),
        hp2 12 (by decide) (by decide) (by decide) (by decide),
        hp1 12 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 13 (by decide) (by decide) (by decide) (by decide),
        hp2 13 (by decide) (by decide) (by decide) (by decide),
        hp1 13 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hp3 14 (by decide) (by decide) (by decide) (by decide),
        hp2 14 (by decide) (by decide) (by decide) (by decide),
        hp1 14 (by decide) (by decide) (by decide) (by decide)]
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]
  · rw [hp3 82 (by decide) (by decide) (by decide) (by decide),
        hp2 82 (by decide) (by decide) (by decide) (by decide),
        hp1 82 (by decide) (by decide) (by decide) (by decide),
        ha10 82 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 83 (by decide) (by decide) (by decide) (by decide),
        hp2 83 (by decide) (by decide) (by decide) (by decide),
        hp1 83 (by decide) (by decide) (by decide) (by decide),
        ha10 83 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 84 (by decide) (by decide) (by decide) (by decide),
        hp2 84 (by decide) (by decide) (by decide) (by decide),
        hp1 84 (by decide) (by decide) (by decide) (by decide),
        ha10 84 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 85 (by decide) (by decide) (by decide) (by decide),
        hp2 85 (by decide) (by decide) (by decide) (by decide),
        hp1 85 (by decide) (by decide) (by decide) (by decide),
        ha10 85 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 20 (by decide) (by decide) (by decide) (by decide),
        hp2 20 (by decide) (by decide) (by decide) (by decide),
        hp1 20 (by decide) (by decide) (by decide) (by decide),
        ha10 20 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 21 (by decide) (by decide) (by decide) (by decide),
        hp2 21 (by decide) (by decide) (by decide) (by decide),
        hp1 21 (by decide) (by decide) (by decide) (by decide),
        ha10 21 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 22 (by decide) (by decide) (by decide) (by decide),
        hp2 22 (by decide) (by decide) (by decide) (by decide),
        hp1 22 (by decide) (by decide) (by decide) (by decide),
        ha10 22 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 60 (by decide) (by decide) (by decide) (by decide),
        hp2 60 (by decide) (by decide) (by decide) (by decide),
        hp1 60 (by decide) (by decide) (by decide) (by decide),
        ha10 60 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 61 (by decide) (by decide) (by decide) (by decide),
        hp2 61 (by decide) (by decide) (by decide) (by decide),
        hp1 61 (by decide) (by decide) (by decide) (by decide),
        ha10 61 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 62 (by decide) (by decide) (by decide) (by decide),
        hp2 62 (by decide) (by decide) (by decide) (by decide),
        hp1 62 (by decide) (by decide) (by decide) (by decide),
        ha10 62 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 63 (by decide) (by decide) (by decide) (by decide),
        hp2 63 (by decide) (by decide) (by decide) (by decide),
        hp1 63 (by decide) (by decide) (by decide) (by decide),
        ha10 63 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 65 (by decide) (by decide) (by decide) (by decide),
        hp2 65 (by decide) (by decide) (by decide) (by decide),
        hp1 65 (by decide) (by decide) (by decide) (by decide),
        ha10 65 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 66 (by decide) (by decide) (by decide) (by decide),
        hp2 66 (by decide) (by decide) (by decide) (by decide),
        hp1 66 (by decide) (by decide) (by decide) (by decide),
        ha10 66 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 67 (by decide) (by decide) (by decide) (by decide),
        hp2 67 (by decide) (by decide) (by decide) (by decide),
        hp1 67 (by decide) (by decide) (by decide) (by decide),
        ha10 67 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 81 (by decide) (by decide) (by decide) (by decide),
        hp2 81 (by decide) (by decide) (by decide) (by decide),
        hp1 81 (by decide) (by decide) (by decide) (by decide),
        ha10 81 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 90 (by decide) (by decide) (by decide) (by decide),
        hp2 90 (by decide) (by decide) (by decide) (by decide),
        hp1 90 (by decide) (by decide) (by decide) (by decide),
        ha10 90 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 91 (by decide) (by decide) (by decide) (by decide),
        hp2 91 (by decide) (by decide) (by decide) (by decide),
        hp1 91 (by decide) (by decide) (by decide) (by decide),
        ha10 91 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 92 (by decide) (by decide) (by decide) (by decide),
        hp2 92 (by decide) (by decide) (by decide) (by decide),
        hp1 92 (by decide) (by decide) (by decide) (by decide),
        ha10 92 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 15 (by decide) (by decide) (by decide) (by decide),
        hp2 15 (by decide) (by decide) (by decide) (by decide),
        hp1 15 (by decide) (by decide) (by decide) (by decide),
        ha10 15 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 89 (by decide) (by decide) (by decide) (by decide),
        hp2 89 (by decide) (by decide) (by decide) (by decide),
        hp1 89 (by decide) (by decide) (by decide) (by decide),
        ha10 89 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 93 (by decide) (by decide) (by decide) (by decide),
        hp2 93 (by decide) (by decide) (by decide) (by decide),
        hp1 93 (by decide) (by decide) (by decide) (by decide),
        ha10 93 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
  · rw [hp3 94 (by decide) (by decide) (by decide) (by decide),
        hp2 94 (by decide) (by decide) (by decide) (by decide),
        hp1 94 (by decide) (by decide) (by decide) (by decide),
        ha10 94 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- Postcondition of the scan prefix, bundled so it can be projected instead of
positionally destructed. -/
structure ScanBlockOut (s sF : State) (val : Nat) where
  h68 : sF.locals 68 = some (.int IntTy.i32 val)
  mem : sF.mem = s.mem
  ro : sF.ro = s.ro
  p82 : sF.locals 82 = s.locals 82
  p83 : sF.locals 83 = s.locals 83
  p84 : sF.locals 84 = s.locals 84
  p85 : sF.locals 85 = s.locals 85
  p20 : sF.locals 20 = s.locals 20
  p21 : sF.locals 21 = s.locals 21
  p22 : sF.locals 22 = s.locals 22
  p60 : sF.locals 60 = s.locals 60
  p61 : sF.locals 61 = s.locals 61
  p62 : sF.locals 62 = s.locals 62
  p63 : sF.locals 63 = s.locals 63
  p65 : sF.locals 65 = s.locals 65
  p66 : sF.locals 66 = s.locals 66
  p67 : sF.locals 67 = s.locals 67
  p81 : sF.locals 81 = s.locals 81
  p90 : sF.locals 90 = s.locals 90
  p91 : sF.locals 91 = s.locals 91
  p92 : sF.locals 92 = s.locals 92
  p15 : sF.locals 15 = s.locals 15
  p89 : sF.locals 89 = s.locals 89
  p93 : sF.locals 93 = s.locals 93
  p94 : sF.locals 94 = s.locals 94

theorem scanBlock_step_reach
    (s : State) (nb no rb ro p2b p2o prev cur next start : Nat)
    (N R P2 : Block)
    (x0 x1 x2 x3 x4 x5 wind eps : Nat)
    (h84 : s.locals 84 = some (.ptr nb no))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 96 = some (.f64 eps))
    (hN : s.mem nb = some N) (hR : s.mem rb = some R) (hP2 : s.mem p2b = some P2)
    (hro : s.ro = false)
    (hcellN : Cell N (no + next * 4) 4 start)
    (hx0 : Cell P2 (p2o + prev * 16) 8 x0) (hx1 : Cell P2 (p2o + prev * 16 + 8) 8 x1)
    (hx2 : Cell P2 (p2o + cur * 16) 8 x2) (hx3 : Cell P2 (p2o + cur * 16 + 8) 8 x3)
    (hx4 : Cell P2 (p2o + next * 16) 8 x4) (hx5 : Cell P2 (p2o + next * 16 + 8) 8 x5)
    (ks : Nat) (hfirst : FirstHit N no n start prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hrange : ∀ q < n, ScanRange N R P2 no ro p2o q) :
    ∃ sF, RunsCall blockedScanProg s
      (scanPrologue ++
        [.call (some 16) fid_blockedScan
          #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
         .cast 68 IntTy.i32 16]) .normal sF ∧
      ScanBlockOut s sF
        (scanRingC N R P2 no ro p2o prev (x0,x1) (x2,x3) (x4,x5) wind eps
          ks start 0) := by
  obtain ⟨s1, hpro, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, hmP, hrP, h82P, h83P, h84P, h85P,
    h20P, h21P, h22P, h60P, h61P, h62P, h63P, h65P, h66P, h67P, h81P,
    h90P, h91P, h92P, h15P, h89P, h93P, h94P⟩ :=
    scanPrologue_runs s nb no rb ro p2b p2o prev cur next start N R P2
      x0 x1 x2 x3 x4 x5 wind eps h84 h89 h20 h21 h22 h81 h66 h67 hN hcellN hP2
      hx0 hx1 hx2 hx3 hx4 hx5
  have hm1 : s1.mem nb = some N := by rw [hmP]; exact hN
  have hmR : s1.mem rb = some R := by rw [hmP]; exact hR
  have hmP2 : s1.mem p2b = some P2 := by rw [hmP]; exact hP2
  have hro1 : s1.ro = false := by rw [hrP]; exact hro
  obtain ⟨s2, hcall, h68, hm2, hr2, hpC⟩ :=
    scanCall_step_reach s1 nb no rb ro p2b p2o start prev N R P2
      x0 x1 x2 x3 x4 x5 wind eps ks
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      hm1 hmR hmP2 hro1 hfirst hbit01
      hrange
  refine ⟨s2, ?_, ?_⟩
  · exact RunsCall.append_normal hpro hcall
  · exact ScanBlockOut.mk h68 (by rw [hm2, hmP]) (by rw [hr2, hrP]) (by rw [hpC 82 (by decide) (by decide), h82P]) (by rw [hpC 83 (by decide) (by decide), h83P]) (by rw [hpC 84 (by decide) (by decide), h84P]) (by rw [hpC 85 (by decide) (by decide), h85P]) (by rw [hpC 20 (by decide) (by decide), h20P]) (by rw [hpC 21 (by decide) (by decide), h21P]) (by rw [hpC 22 (by decide) (by decide), h22P]) (by rw [hpC 60 (by decide) (by decide), h60P]) (by rw [hpC 61 (by decide) (by decide), h61P]) (by rw [hpC 62 (by decide) (by decide), h62P]) (by rw [hpC 63 (by decide) (by decide), h63P]) (by rw [hpC 65 (by decide) (by decide), h65P]) (by rw [hpC 66 (by decide) (by decide), h66P]) (by rw [hpC 67 (by decide) (by decide), h67P]) (by rw [hpC 81 (by decide) (by decide), h81P]) (by rw [hpC 90 (by decide) (by decide), h90P]) (by rw [hpC 91 (by decide) (by decide), h91P]) (by rw [hpC 92 (by decide) (by decide), h92P]) (by rw [hpC 15 (by decide) (by decide), h15P]) (by rw [hpC 89 (by decide) (by decide), h89P]) (by rw [hpC 93 (by decide) (by decide), h93P]) (by rw [hpC 94 (by decide) (by decide), h94P])

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

theorem fid_blockedScanCanon_eq : fid_blockedScanCanon = fid_blockedScan := by
  simp [fid_blockedScanCanon, fid_blockedScan, pointInTriProg, earMemLoopProg]

theorem restore4_runs (s : State) (v0 v1 v2 v3 : Val)
    (h82 : s.locals 82 = some v0) (h83 : s.locals 83 = some v1)
    (h84 : s.locals 84 = some v2) (h85 : s.locals 85 = some v3) :
    ∃ sF, RunsCall blockedScanProg s
      [.mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85, .jump 1] (.jump 1) sF ∧
      sF.locals 0 = some v0 ∧ sF.locals 1 = some v1 ∧
      sF.locals 2 = some v2 ∧ sF.locals 3 = some v3 ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → sF.locals r = s.locals r) := by
  let b1 := { s with locals := s.locals.upd 0 v0 }
  have hm0 : StepCall blockedScanProg s (.mov 0 82) .normal b1 :=
    StepCall.lift (StepF.mov h82)
  let b2 := { b1 with locals := b1.locals.upd 1 v1 }
  have hm1 : StepCall blockedScanProg b1 (.mov 1 83) .normal b2 := by
    exact StepCall.lift (StepF.mov (by simpa [b1, Locals.upd] using h83))
  let b3 := { b2 with locals := b2.locals.upd 2 v2 }
  have hm2 : StepCall blockedScanProg b2 (.mov 2 84) .normal b3 := by
    exact StepCall.lift (StepF.mov (by simpa [b2, b1, Locals.upd] using h84))
  let b4 := { b3 with locals := b3.locals.upd 3 v3 }
  have hm3 : StepCall blockedScanProg b3 (.mov 3 85) .normal b4 := by
    exact StepCall.lift (StepF.mov (by simpa [b3, b2, b1, Locals.upd] using h85))
  have hj : StepCall blockedScanProg b4 (.jump 1) (.jump 1) b4 :=
    StepCall.lift (StepF.jump (target := 1))
  refine ⟨b4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hm0 (RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.step hm3 (RunsCall.stop (rest := []) hj (by simp)))))
  · simp [b4, b3, b2, b1, Locals.upd]
  · simp [b4, b3, b2, b1, Locals.upd]
  · simp [b4, b3, b2, b1, Locals.upd]
  · simp [b4, b3, b2, b1, Locals.upd]
  · simp [b4, b3, b2, b1]
  · simp [b4, b3, b2, b1]
  · intro r h0 h1 h2 h3
    simp [b4, b3, b2, b1, Locals.upd, h0, h1, h2, h3]


end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

theorem save3_runs (s : State) (v12 v13 v14 : Val)
    (h12 : s.locals 12 = some v12) (h13 : s.locals 13 = some v13)
    (h14 : s.locals 14 = some v14) :
    ∃ sF, RunsCall blockedScanProg s [.mov 90 12, .mov 91 13, .mov 92 14] .normal sF ∧
      sF.locals 90 = some v12 ∧ sF.locals 91 = some v13 ∧ sF.locals 92 = some v14 ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 90 → r ≠ 91 → r ≠ 92 → sF.locals r = s.locals r) := by
  let a1 := { s with locals := s.locals.upd 90 v12 }
  have h1 : StepCall blockedScanProg s (.mov 90 12) .normal a1 :=
    StepCall.lift (StepF.mov h12)
  let a2 := { a1 with locals := a1.locals.upd 91 v13 }
  have h2 : StepCall blockedScanProg a1 (.mov 91 13) .normal a2 :=
    StepCall.lift (StepF.mov (by simpa [a1, Locals.upd] using h13))
  let a3 := { a2 with locals := a2.locals.upd 92 v14 }
  have h3 : StepCall blockedScanProg a2 (.mov 92 14) .normal a3 :=
    StepCall.lift (StepF.mov (by simpa [a2, a1, Locals.upd] using h14))
  refine ⟨a3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step h1 (RunsCall.step h2 (RunsCall.step h3 RunsCall.nil))
  · simp [a3, a2, a1, Locals.upd]
  · simp [a3, a2, a1, Locals.upd]
  · simp [a3, a2, a1, Locals.upd]
  · simp [a3, a2, a1]
  · simp [a3, a2, a1]
  · intro r h90 h91 h92
    simp [a3, a2, a1, Locals.upd, h90, h91, h92]

theorem restore7_runs (s : State) (v0 v1 v2 v3 v12 v13 v14 : Val)
    (h82 : s.locals 82 = some v0) (h83 : s.locals 83 = some v1)
    (h84 : s.locals 84 = some v2) (h85 : s.locals 85 = some v3)
    (h90 : s.locals 90 = some v12) (h91 : s.locals 91 = some v13)
    (h92 : s.locals 92 = some v14) :
    ∃ sF, RunsCall blockedScanProg s
      [.mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
       .mov 12 90, .mov 13 91, .mov 14 92, .jump 1] (.jump 1) sF ∧
      sF.locals 0 = some v0 ∧ sF.locals 1 = some v1 ∧
      sF.locals 2 = some v2 ∧ sF.locals 3 = some v3 ∧
      sF.locals 12 = some v12 ∧ sF.locals 13 = some v13 ∧ sF.locals 14 = some v14 ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 12 → r ≠ 13 → r ≠ 14 →
        sF.locals r = s.locals r) := by
  let b1 := { s with locals := s.locals.upd 0 v0 }
  have hm0 : StepCall blockedScanProg s (.mov 0 82) .normal b1 :=
    StepCall.lift (StepF.mov h82)
  let b2 := { b1 with locals := b1.locals.upd 1 v1 }
  have hm1 : StepCall blockedScanProg b1 (.mov 1 83) .normal b2 :=
    StepCall.lift (StepF.mov (by simpa [b1, Locals.upd] using h83))
  let b3 := { b2 with locals := b2.locals.upd 2 v2 }
  have hm2 : StepCall blockedScanProg b2 (.mov 2 84) .normal b3 :=
    StepCall.lift (StepF.mov (by simpa [b2, b1, Locals.upd] using h84))
  let b4 := { b3 with locals := b3.locals.upd 3 v3 }
  have hm3 : StepCall blockedScanProg b3 (.mov 3 85) .normal b4 :=
    StepCall.lift (StepF.mov (by simpa [b3, b2, b1, Locals.upd] using h85))
  let b5 := { b4 with locals := b4.locals.upd 12 v12 }
  have hm4 : StepCall blockedScanProg b4 (.mov 12 90) .normal b5 :=
    StepCall.lift (StepF.mov (by simpa [b4, b3, b2, b1, Locals.upd] using h90))
  let b6 := { b5 with locals := b5.locals.upd 13 v13 }
  have hm5 : StepCall blockedScanProg b5 (.mov 13 91) .normal b6 :=
    StepCall.lift (StepF.mov (by simpa [b5, b4, b3, b2, b1, Locals.upd] using h91))
  let b7 := { b6 with locals := b6.locals.upd 14 v14 }
  have hm6 : StepCall blockedScanProg b6 (.mov 14 92) .normal b7 :=
    StepCall.lift (StepF.mov (by simpa [b6, b5, b4, b3, b2, b1, Locals.upd] using h92))
  have hj : StepCall blockedScanProg b7 (.jump 1) (.jump 1) b7 :=
    StepCall.lift (StepF.jump (target := 1))
  refine ⟨b7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hm0 (RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.step hm3 (RunsCall.step hm4 (RunsCall.step hm5
        (RunsCall.step hm6 (RunsCall.stop (rest := []) hj (by simp))))))))
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1]
  · simp [b7, b6, b5, b4, b3, b2, b1]
  · intro r h0 h1 h2 h3 h12 h13 h14
    simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd, h0, h1, h2, h3, h12, h13, h14]

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

theorem restore7_runs0 (s : State) (v0 v1 v2 v3 v12 v13 v14 : Val)
    (h82 : s.locals 82 = some v0) (h83 : s.locals 83 = some v1)
    (h84 : s.locals 84 = some v2) (h85 : s.locals 85 = some v3)
    (h90 : s.locals 90 = some v12) (h91 : s.locals 91 = some v13)
    (h92 : s.locals 92 = some v14) :
    ∃ sF, RunsCall blockedScanProg s
      [.mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
       .mov 12 90, .mov 13 91, .mov 14 92, .jump 0] (.jump 0) sF ∧
      sF.locals 0 = some v0 ∧ sF.locals 1 = some v1 ∧
      sF.locals 2 = some v2 ∧ sF.locals 3 = some v3 ∧
      sF.locals 12 = some v12 ∧ sF.locals 13 = some v13 ∧ sF.locals 14 = some v14 ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 12 → r ≠ 13 → r ≠ 14 →
        sF.locals r = s.locals r) := by
  let b1 := { s with locals := s.locals.upd 0 v0 }
  have hm0 : StepCall blockedScanProg s (.mov 0 82) .normal b1 :=
    StepCall.lift (StepF.mov h82)
  let b2 := { b1 with locals := b1.locals.upd 1 v1 }
  have hm1 : StepCall blockedScanProg b1 (.mov 1 83) .normal b2 :=
    StepCall.lift (StepF.mov (by simpa [b1, Locals.upd] using h83))
  let b3 := { b2 with locals := b2.locals.upd 2 v2 }
  have hm2 : StepCall blockedScanProg b2 (.mov 2 84) .normal b3 :=
    StepCall.lift (StepF.mov (by simpa [b2, b1, Locals.upd] using h84))
  let b4 := { b3 with locals := b3.locals.upd 3 v3 }
  have hm3 : StepCall blockedScanProg b3 (.mov 3 85) .normal b4 :=
    StepCall.lift (StepF.mov (by simpa [b3, b2, b1, Locals.upd] using h85))
  let b5 := { b4 with locals := b4.locals.upd 12 v12 }
  have hm4 : StepCall blockedScanProg b4 (.mov 12 90) .normal b5 :=
    StepCall.lift (StepF.mov (by simpa [b4, b3, b2, b1, Locals.upd] using h90))
  let b6 := { b5 with locals := b5.locals.upd 13 v13 }
  have hm5 : StepCall blockedScanProg b5 (.mov 13 91) .normal b6 :=
    StepCall.lift (StepF.mov (by simpa [b5, b4, b3, b2, b1, Locals.upd] using h91))
  let b7 := { b6 with locals := b6.locals.upd 14 v14 }
  have hm6 : StepCall blockedScanProg b6 (.mov 14 92) .normal b7 :=
    StepCall.lift (StepF.mov (by simpa [b6, b5, b4, b3, b2, b1, Locals.upd] using h92))
  have hj : StepCall blockedScanProg b7 (.jump 0) (.jump 0) b7 :=
    StepCall.lift (StepF.jump (target := 0))
  refine ⟨b7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hm0 (RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.step hm3 (RunsCall.step hm4 (RunsCall.step hm5
        (RunsCall.step hm6 (RunsCall.stop (rest := []) hj (by simp))))))))
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd]
  · simp [b7, b6, b5, b4, b3, b2, b1]
  · simp [b7, b6, b5, b4, b3, b2, b1]
  · intro r h0 h1 h2 h3 h12 h13 h14
    simp [b7, b6, b5, b4, b3, b2, b1, Locals.upd, h0, h1, h2, h3, h12, h13, h14]

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

theorem ear_scan_block6_step_reach
    (s : State) (nb no rb ro p2b p2o prev cur next start : Nat)
    (N R P2 : Block)
    (x0 x1 x2 x3 x4 x5 wind eps : Nat)
    (v0 v1 v3 v12 v13 v14 : Val)
    (h82 : s.locals 82 = some v0)
    (h83 : s.locals 83 = some v1)
    (h84 : s.locals 84 = some (.ptr nb no))
    (h85 : s.locals 85 = some v3)
    (h89 : s.locals 89 = some (.ptr rb ro))
    (h12 : s.locals 12 = some v12)
    (h13 : s.locals 13 = some v13)
    (h14 : s.locals 14 = some v14)
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 96 = some (.f64 eps))
    (hN : s.mem nb = some N) (hR : s.mem rb = some R) (hP2 : s.mem p2b = some P2)
    (hro : s.ro = false)
    (hcellN : Cell N (no + next * 4) 4 start)
    (hx0 : Cell P2 (p2o + prev * 16) 8 x0) (hx1 : Cell P2 (p2o + prev * 16 + 8) 8 x1)
    (hx2 : Cell P2 (p2o + cur * 16) 8 x2) (hx3 : Cell P2 (p2o + cur * 16 + 8) 8 x3)
    (hx4 : Cell P2 (p2o + next * 16) 8 x4) (hx5 : Cell P2 (p2o + next * 16 + 8) 8 x5)
    (ks : Nat) (hfirst : FirstHit N no n start prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hrange : ∀ q < n, ScanRange N R P2 no ro p2o q) :
    ∃ sF, RunsCall blockedScanProg s scanBlock6 (.jump 1) sF ∧
      sF.locals 68 = some (.int IntTy.i32
        (scanRingC N R P2 no ro p2o prev (x0,x1) (x2,x3) (x4,x5) wind eps
          ks start 0)) ∧
      sF.locals 0 = some v0 ∧ sF.locals 1 = some v1 ∧
      sF.locals 2 = some (.ptr nb no) ∧ sF.locals 3 = some v3 ∧
      sF.locals 12 = some v12 ∧ sF.locals 13 = some v13 ∧ sF.locals 14 = some v14 ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      sF.locals 20 = s.locals 20 ∧ sF.locals 21 = s.locals 21 ∧
      sF.locals 22 = s.locals 22 ∧ sF.locals 60 = s.locals 60 ∧
      sF.locals 61 = s.locals 61 ∧ sF.locals 62 = s.locals 62 ∧
      sF.locals 63 = s.locals 63 ∧ sF.locals 65 = s.locals 65 ∧
      sF.locals 66 = s.locals 66 ∧ sF.locals 67 = s.locals 67 ∧
      sF.locals 81 = s.locals 81 ∧
      sF.locals 15 = s.locals 15 ∧ sF.locals 89 = s.locals 89 ∧
      sF.locals 93 = s.locals 93 ∧ sF.locals 94 = s.locals 94 := by
  obtain ⟨sA, hsave, h90s, h91s, h92s, hmS, hrS, hpS⟩ :=
    save3_runs s v12 v13 v14 h12 h13 h14
  have h82A : sA.locals 82 = some v0 := by rw [hpS 82 (by decide) (by decide) (by decide)]; exact h82
  have h83A : sA.locals 83 = some v1 := by rw [hpS 83 (by decide) (by decide) (by decide)]; exact h83
  have h84A : sA.locals 84 = some (.ptr nb no) := by rw [hpS 84 (by decide) (by decide) (by decide)]; exact h84
  have h85A : sA.locals 85 = some v3 := by rw [hpS 85 (by decide) (by decide) (by decide)]; exact h85
  have h89A : sA.locals 89 = some (.ptr rb ro) := by rw [hpS 89 (by decide) (by decide) (by decide)]; exact h89
  have h20A : sA.locals 20 = some (.int IntTy.u32 prev) := by rw [hpS 20 (by decide) (by decide) (by decide)]; exact h20
  have h21A : sA.locals 21 = some (.int IntTy.u32 cur) := by rw [hpS 21 (by decide) (by decide) (by decide)]; exact h21
  have h22A : sA.locals 22 = some (.int IntTy.u32 next) := by rw [hpS 22 (by decide) (by decide) (by decide)]; exact h22
  have h81A : sA.locals 81 = some (.ptr p2b p2o) := by rw [hpS 81 (by decide) (by decide) (by decide)]; exact h81
  have h66A : sA.locals 66 = some (.f64 wind) := by rw [hpS 66 (by decide) (by decide) (by decide)]; exact h66
  have h67A : sA.locals 96 = some (.f64 eps) := by rw [hpS 96 (by decide) (by decide) (by decide)]; exact h67
  have hNA : sA.mem nb = some N := by rw [hmS]; exact hN
  have hRA : sA.mem rb = some R := by rw [hmS]; exact hR
  have hP2A : sA.mem p2b = some P2 := by rw [hmS]; exact hP2
  have hroA : sA.ro = false := by rw [hrS]; exact hro
  obtain ⟨s2, hscan, out.h68, out.mem, out.ro, out.p82, out.p83, out.p84, out.p85,
    out.p20, out.p21, out.p22, out.p60, out.p61, out.p62, out.p63, out.p65, out.p66, out.p67, out.p81,
    out.p90, out.p91, out.p92, out.p15, out.p89, out.p93, out.p94⟩ :=
    scanBlock_step_reach sA nb no rb ro p2b p2o prev cur next start N R P2
      x0 x1 x2 x3 x4 x5 wind eps h84A h89A h20A h21A h22A h81A h66A h67A hNA hRA hP2A hroA
      hcellN hx0 hx1 hx2 hx3 hx4 hx5 ks hfirst hbit01
      hrange
  have h82r : s2.locals 82 = some v0 := by rw [out.p82]; exact h82A
  have h83r : s2.locals 83 = some v1 := by rw [out.p83]; exact h83A
  have h84r : s2.locals 84 = some (.ptr nb no) := by rw [out.p84]; exact h84A
  have h85r : s2.locals 85 = some v3 := by rw [out.p85]; exact h85A
  have h90r : s2.locals 90 = some v12 := by rw [out.p90]; exact h90s
  have h91r : s2.locals 91 = some v13 := by rw [out.p91]; exact h91s
  have h92r : s2.locals 92 = some v14 := by rw [out.p92]; exact h92s
  obtain ⟨s3, hrest, hr0, hr1, out.rov, hr3, hr12, hr13, hr14, hmem3, hro3, hpres3⟩ :=
    restore7_runs s2 v0 v1 (.ptr nb no) v3 v12 v13 v14
      h82r h83r h84r h85r h90r h91r h92r
  refine ⟨s3, ?_, ?_, hr0, hr1, out.rov, hr3, hr12, hr13, hr14, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show scanBlock6 =
        [.mov 90 12, .mov 91 13, .mov 92 14] ++
        scanPrologue ++
          [.call (some 16) fid_blockedScanCanon
             #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
           .cast 68 IntTy.i32 16, .mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
           .mov 12 90, .mov 13 91, .mov 14 92, .jump 1]
        by simp [scanBlock6]]
    rw [fid_blockedScanCanon_eq]
    exact RunsCall.append_normal hsave (RunsCall.append_normal hscan hrest)
  · rw [hpres3 68 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    exact out.h68
  · rw [hmem3, out.mem, hmS]
  · rw [hro3, out.ro, hrS]
  · rw [hpres3 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p20, hpS 20 (by decide) (by decide) (by decide)]
  · rw [hpres3 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p21, hpS 21 (by decide) (by decide) (by decide)]
  · rw [hpres3 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p22, hpS 22 (by decide) (by decide) (by decide)]
  · rw [hpres3 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p60, hpS 60 (by decide) (by decide) (by decide)]
  · rw [hpres3 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p61, hpS 61 (by decide) (by decide) (by decide)]
  · rw [hpres3 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p62, hpS 62 (by decide) (by decide) (by decide)]
  · rw [hpres3 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p63, hpS 63 (by decide) (by decide) (by decide)]
  · rw [hpres3 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p65, hpS 65 (by decide) (by decide) (by decide)]
  · rw [hpres3 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p66, hpS 66 (by decide) (by decide) (by decide)]
  · rw [hpres3 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p67, hpS 67 (by decide) (by decide) (by decide)]
  · rw [hpres3 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p81, hpS 81 (by decide) (by decide) (by decide)]
  · rw [hpres3 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p15, hpS 15 (by decide) (by decide) (by decide)]
  · rw [hpres3 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p89, hpS 89 (by decide) (by decide) (by decide)]
  · rw [hpres3 93 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p93, hpS 93 (by decide) (by decide) (by decide)]
  · rw [hpres3 94 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), out.p94, hpS 94 (by decide) (by decide) (by decide)]

/-- Executed scan step: saves locals 0-3, runs the self-contained scan block,
and restores the ring pointers.  This is the form used on the loop path. -/
theorem ear_scan_exec_step_reach
    (s : State) (ob oo kb ko nb no rb ro p2b p2o prev cur next start : Nat)
    (N R P2 : Block)
    (x0 x1 x2 x3 x4 x5 wind eps : Nat)
    (v12 v13 v14 : Val)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (h12 : s.locals 12 = some v12)
    (h13 : s.locals 13 = some v13)
    (h14 : s.locals 14 = some v14)
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 96 = some (.f64 eps))
    (hN : s.mem nb = some N) (hR : s.mem rb = some R) (hP2 : s.mem p2b = some P2)
    (hro : s.ro = false)
    (hcellN : Cell N (no + next * 4) 4 start)
    (hx0 : Cell P2 (p2o + prev * 16) 8 x0) (hx1 : Cell P2 (p2o + prev * 16 + 8) 8 x1)
    (hx2 : Cell P2 (p2o + cur * 16) 8 x2) (hx3 : Cell P2 (p2o + cur * 16 + 8) 8 x3)
    (hx4 : Cell P2 (p2o + next * 16) 8 x4) (hx5 : Cell P2 (p2o + next * 16 + 8) 8 x5)
    (ks : Nat) (hfirst : FirstHit N no n start prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hrange : ∀ q < n, ScanRange N R P2 no ro p2o q) :
    ∃ sF, RunsCall blockedScanProg s scanExec (.jump 1) sF ∧
      sF.locals 68 = some (.int IntTy.i32
        (scanRingC N R P2 no ro p2o prev (x0,x1) (x2,x3) (x4,x5) wind eps
          ks start 0)) ∧
      sF.locals 0 = some (.ptr ob oo) ∧ sF.locals 1 = some (.ptr kb ko) ∧
      sF.locals 2 = some (.ptr nb no) ∧ sF.locals 3 = some (.ptr pb po) ∧
      sF.locals 12 = some v12 ∧ sF.locals 13 = some v13 ∧ sF.locals 14 = some v14 ∧
      sF.locals 20 = s.locals 20 ∧ sF.locals 21 = s.locals 21 ∧
      sF.locals 22 = s.locals 22 ∧ sF.locals 60 = s.locals 60 ∧
      sF.locals 61 = s.locals 61 ∧ sF.locals 62 = s.locals 62 ∧
      sF.locals 63 = s.locals 63 ∧ sF.locals 65 = s.locals 65 ∧
      sF.locals 66 = s.locals 66 ∧ sF.locals 67 = s.locals 67 ∧
      sF.locals 81 = s.locals 81 ∧ sF.locals 15 = s.locals 15 ∧
      sF.locals 89 = s.locals 89 ∧ sF.locals 93 = s.locals 93 ∧
      sF.locals 94 = s.locals 94 ∧ sF.mem = s.mem ∧ sF.ro = s.ro := by
  let u1 := { s with locals := s.locals.upd 82 (.ptr ob oo) }
  have hm82 : StepCall blockedScanProg s (.mov 82 0) .normal u1 :=
    StepCall.lift (StepF.mov h0)
  let u2 := { u1 with locals := u1.locals.upd 83 (.ptr kb ko) }
  have hm83 : StepCall blockedScanProg u1 (.mov 83 1) .normal u2 :=
    StepCall.lift (StepF.mov (by simpa [u1, Locals.upd] using h1))
  let u3 := { u2 with locals := u2.locals.upd 84 (.ptr nb no) }
  have hm84 : StepCall blockedScanProg u2 (.mov 84 2) .normal u3 :=
    StepCall.lift (StepF.mov (by simpa [u2, u1, Locals.upd] using h2))
  let u4 := { u3 with locals := u3.locals.upd 85 (.ptr pb po) }
  have hm85 : StepCall blockedScanProg u3 (.mov 85 3) .normal u4 :=
    StepCall.lift (StepF.mov (by simpa [u3, u2, u1, Locals.upd] using h3))
  have hsave4 : RunsCall blockedScanProg s
      [.mov 82 0, .mov 83 1, .mov 84 2, .mov 85 3] .normal u4 :=
    RunsCall.step hm82 (RunsCall.step hm83 (RunsCall.step hm84
      (RunsCall.step hm85 RunsCall.nil)))
  have h82u : u4.locals 82 = some (.ptr ob oo) := by simp [u4, u3, u2, u1, Locals.upd]
  have h83u : u4.locals 83 = some (.ptr kb ko) := by simp [u4, u3, u2, u1, Locals.upd]
  have h84u : u4.locals 84 = some (.ptr nb no) := by simp [u4, u3, u2, Locals.upd]
  have h85u : u4.locals 85 = some (.ptr pb po) := by simp [u4, Locals.upd]
  have h12u : u4.locals 12 = some v12 := by simp [u4, u3, u2, u1, Locals.upd]; exact h12
  have h13u : u4.locals 13 = some v13 := by simp [u4, u3, u2, u1, Locals.upd]; exact h13
  have h14u : u4.locals 14 = some v14 := by simp [u4, u3, u2, u1, Locals.upd]; exact h14
  have h89u : u4.locals 89 = some (.ptr rb ro) := by simp [u4, u3, u2, u1, Locals.upd]; exact h89
  have h20u : u4.locals 20 = some (.int IntTy.u32 prev) := by simp [u4, u3, u2, u1, Locals.upd]; exact h20
  have h21u : u4.locals 21 = some (.int IntTy.u32 cur) := by simp [u4, u3, u2, u1, Locals.upd]; exact h21
  have h22u : u4.locals 22 = some (.int IntTy.u32 next) := by simp [u4, u3, u2, u1, Locals.upd]; exact h22
  have h81u : u4.locals 81 = some (.ptr p2b p2o) := by simp [u4, u3, u2, u1, Locals.upd]; exact h81
  have h66u : u4.locals 66 = some (.f64 wind) := by simp [u4, u3, u2, u1, Locals.upd]; exact h66
  have h67u : u4.locals 96 = some (.f64 eps) := by simp [u4, u3, u2, u1, Locals.upd]; exact h67
  obtain ⟨s2, hscan, h68, hr0, hr1, hr2, hr3, hr12, hr13, hr14,
    out.mem, out.ro, out.p20, out.p21, out.p22, out.p60, out.p61, out.p62, out.p63, out.p65, out.p66, out.p67, out.p81,
    out.p15, out.p89, out.p93, out.p94⟩ :=
    ear_scan_block6_step_reach u4 nb no rb ro p2b p2o prev cur next start N R P2
      x0 x1 x2 x3 x4 x5 wind eps (.ptr ob oo) (.ptr kb ko) (.ptr pb po) v12 v13 v14
      h82u h83u h84u h85u h89u h12u h13u h14u h20u h21u h22u h81u h66u h67u
      hN hR hP2 hro hcellN hx0 hx1 hx2 hx3 hx4 hx5 ks hfirst hbit01
      hrange
  refine ⟨s2, ?_, h68, hr0, hr1, hr2, hr3, hr12, hr13, hr14, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show scanExec = [.mov 82 0, .mov 83 1, .mov 84 2, .mov 85 3] ++ scanBlock6
        from rfl]
    exact RunsCall.append_normal hsave4 hscan
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p20
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p21
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p22
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p60
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p61
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p62
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p63
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p65
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p66
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p67
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p81
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p15
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p89
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p93
  · simpa [u4, u3, u2, u1, Locals.upd] using out.p94
  · simpa [u4, u3, u2, u1] using out.mem
  · simpa [u4, u3, u2, u1] using out.ro

/-- Gate step when local 89 is the dummy zero: skip the scan (jump to the
decision block 1) and leave the state unchanged. -/
theorem scanGate_zero_skip (p : Prog) (s : State)
    (h89 : s.locals 89 = some (.int IntTy.u32 0)) :
    ∃ sF, RunsCall p s scanGate (.jump 1) sF ∧ sF = s := by
  have hb : StepCall p s (.branch 89 7 1) (.jump 1) s :=
    StepCall.lift (StepF.branch (v := .int IntTy.u32 0) (b := false) h89
      (by simp [Memory.truthy]))
  refine ⟨s, ?_, rfl⟩
  rw [show scanGate = [.branch 89 7 1] from rfl]
  exact RunsCall.stop (rest := []) hb (by simp)

/-- Gate step when local 89 is the reflex pointer: run the scan (jump to the
scan block 7) and leave the state unchanged. -/
theorem scanGate_ptr_run (p : Prog) (s : State) (rb ro : Nat)
    (h89 : s.locals 89 = some (.ptr rb ro)) :
    ∃ sF, RunsCall p s scanGate (.jump 7) sF ∧ sF = s := by
  have hb : StepCall p s (.branch 89 7 1) (.jump 7) s :=
    StepCall.lift (StepF.branch (v := .ptr rb ro) (b := true) h89
      (by simp [Memory.truthy]))
  refine ⟨s, ?_, rfl⟩
  rw [show scanGate = [.branch 89 7 1] from rfl]
  exact RunsCall.stop (rest := []) hb (by simp)

/-- On a clear reflex array the executed scan step leaves local 68 at zero,
matching the legacy `blocked = 0` instantiation. -/
theorem ear_scan_exec_step_reach_zero
    (s : State) (ob oo kb ko nb no rb ro p2b p2o prev cur next start : Nat)
    (N R P2 : Block)
    (x0 x1 x2 x3 x4 x5 wind eps : Nat)
    (v12 v13 v14 : Val)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (h12 : s.locals 12 = some v12) (h13 : s.locals 13 = some v13)
    (h14 : s.locals 14 = some v14)
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 96 = some (.f64 eps))
    (hN : s.mem nb = some N) (hR : s.mem rb = some R) (hP2 : s.mem p2b = some P2)
    (hro : s.ro = false)
    (hcellN : Cell N (no + next * 4) 4 start)
    (hx0 : Cell P2 (p2o + prev * 16) 8 x0) (hx1 : Cell P2 (p2o + prev * 16 + 8) 8 x1)
    (hx2 : Cell P2 (p2o + cur * 16) 8 x2) (hx3 : Cell P2 (p2o + cur * 16 + 8) 8 x3)
    (hx4 : Cell P2 (p2o + next * 16) 8 x4) (hx5 : Cell P2 (p2o + next * 16 + 8) 8 x5)
    (ks : Nat) (hfirst : FirstHit N no n start prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hrange : ∀ q < n, ScanRange N R P2 no ro p2o q)
    (hR0 : ∀ q, reflexByte R ro q = 0) :
    ∃ sF, RunsCall blockedScanProg s scanExec (.jump 1) sF ∧
      sF.locals 68 = some (.int IntTy.i32 0) := by
  obtain ⟨sF, hrun, h68, _⟩ :=
    ear_scan_exec_step_reach s ob oo kb ko nb no rb ro p2b p2o prev cur next start N R P2
      x0 x1 x2 x3 x4 x5 wind eps v12 v13 v14 h0 h1 h2 h3 h89 h12 h13 h14
      h20 h21 h22 h81 h66 h67 hN hR hP2 hro hcellN hx0 hx1 hx2 hx3 hx4 hx5
      ks hfirst hbit01 hrange
  refine ⟨sF, hrun, ?_⟩
  rw [h68, scanRingC_of_reflex_zero N R P2 no ro p2o prev (x0,x1) (x2,x3) (x4,x5)
    wind eps hR0 ks start 0]

end Obj.C0
