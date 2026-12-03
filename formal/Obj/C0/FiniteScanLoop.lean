import Obj.C0.FiniteScan

set_option linter.unusedSimpArgs false

/-!
# Fuel-free scan loop runner

A dedicated inductive relation records one successful scan iteration at a time.
Its soundness proof applies `scan_step_cons` once per constructor instead of
re-elaborating a deeply nested `BlockRunsCall` term.
-/
namespace Obj.C0

open Obj.C0.Gen

def scanLimit (n : Nat) : Nat := IntTy.wrap IntTy.u32 ((n : Int) * 3)

def scanB1 : List Instr :=
  [.bin 5 .lt (some IntTy.u32) 4 3, .branch 5 2 3]
def scanB2 : List Instr :=
  [.index 6 0 4 4, .load 7 .f32 6, .fcast 8 .f64 7,
   .call (some 9) 10 #[8], .branch 9 5 4]
def scanB3 : List Instr :=
  [.const 11 (.int IntTy.i32 1), .ret (some 11)]
def scanB5 : List Instr :=
  [.const 10 (.int IntTy.u32 1), .bin 4 .add (some IntTy.u32) 4 10, .jump 1]

theorem scanB1_eq : tobj_tess_finite_scan.block 1 = scanB1 := rfl
theorem scanB2_eq : tobj_tess_finite_scan.block 2 = scanB2 := rfl
theorem scanB3_eq : tobj_tess_finite_scan.block 3 = scanB3 := rfl
theorem scanB5_eq : tobj_tess_finite_scan.block 5 = scanB5 := rfl

abbrev scanU1 (s : State) : State :=
  { locals := s.locals.upd 5 (.int IntTy.i32 1), mem := s.mem, ro := s.ro }

abbrev scanU2 (s : State) (pb po k : Nat) : State :=
  { locals := (scanU1 s).locals.upd 6 (.ptr pb (po + k * 4))
    mem := s.mem, ro := s.ro }

abbrev scanU3 (s : State) (pb po k : Nat) (P : Block) : State :=
  { locals := (scanU2 s pb po k).locals.upd 7 (.f32 (pointF32 P po k))
    mem := s.mem, ro := s.ro }

abbrev scanU4 (s : State) (pb po k : Nat) (P : Block) : State :=
  { locals := (scanU3 s pb po k P).locals.upd 8 (.f64 (pointF64 P po k))
    mem := s.mem, ro := s.ro }

abbrev scanU5 (s : State) (pb po k : Nat) (P : Block) : State :=
  { locals := (scanU4 s pb po k P).locals.upd 9 (.int IntTy.i32 1)
    mem := s.mem, ro := s.ro }

abbrev scanU6 (s : State) : State :=
  { locals := s.locals.upd 10 (.int IntTy.u32 1), mem := s.mem, ro := s.ro }

abbrev scanU7 (s : State) (pb po k : Nat) (P : Block) : State :=
  { locals := (((scanU5 s pb po k P).locals.upd 10 (.int IntTy.u32 1)).upd 4
      (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))))
    mem := s.mem, ro := s.ro }

theorem scan_step_cons
    (s : State) (pb po k limit : Nat) (P : Block) (o : Outcome) (sF : State)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h3 : s.locals 3 = some (.int IntTy.u32 limit))
    (h4 : s.locals 4 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hlen : po + k * 4 + 4 ≤ P.length)
    (hk : k < limit)
    (hfin : pointFinite P po k = true)
    (hro : s.ro = false)
    (rest : BlockRunsCall prog (scanU7 s pb po k P) tobj_tess_finite_scan 1 o sF) :
    BlockRunsCall prog s tobj_tess_finite_scan 1 o sF := by
  have h1 : RunsCall prog s scanB1 (.jump 2) (scanU1 s) := by
    simpa [scanU1, scanB1_eq] using scan_block1_jump2 s k limit h3 h4 hk
  have h2 : RunsCall prog (scanU1 s) scanB2 (.jump 5) (scanU5 s pb po k P) := by
    have := scan_block2_jump5 (scanU1 s) pb po k P
      (by simpa [scanU1, Locals.upd] using h0)
      (by simpa [scanU1, Locals.upd] using h4)
      (by simpa [scanU1] using hP)
      (by omega) hfin (by simpa [scanU1] using hro)
    simpa [scanU5, scanU4, scanU3, scanU2, scanB2_eq] using this
  have h5 : RunsCall prog (scanU5 s pb po k P) scanB5 (.jump 1)
      (scanU7 s pb po k P) := by
    have := scan_block5_jump1 (scanU5 s pb po k P) k
      (by simp [scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd, h4])
    simpa [scanU7, scanU6, scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd, scanB5_eq] using this
  exact BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := scanU1 s)
    (by simpa [scanB1_eq] using h1)
    (BlockRunsCall.jump (s := scanU1 s) (l := 2) (l' := 5) (s' := scanU5 s pb po k P)
      (by simpa [scanB2_eq] using h2)
      (BlockRunsCall.jump (s := scanU5 s pb po k P) (l := 5) (l' := 1)
        (s' := scanU7 s pb po k P) (by simpa [scanB5_eq] using h5)
        rest))

inductive ScanLoop (P : Block) (pb po limit : Nat) : Nat → State → Prop where
  | done {k s} (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h4 : s.locals 4 = some (.int IntTy.u32 k)) (hk : k = limit) :
      ScanLoop P pb po limit k s
  | step {k s}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h4 : s.locals 4 = some (.int IntTy.u32 k))
      (hP : s.mem pb = some P)
      (hlen : po + k * 4 + 4 ≤ P.length)
      (hk : k < limit)
      (hfin : pointFinite P po k = true)
      (hro : s.ro = false)
      (next : ScanLoop P pb po limit (k + 1) (scanU7 s pb po k P)) :
      ScanLoop P pb po limit k s

theorem scan_loop_sound {P : Block} {pb po limit k : Nat} {s : State}
    (h : ScanLoop P pb po limit k s) :
    ∃ sF, BlockRunsCall prog s tobj_tess_finite_scan 1
      (.ret (some (.int IntTy.i32 1))) sF ∧ sF.mem = s.mem := by
  induction h with
  | @done k s h3 h4 hk =>
      let u1 : State := { locals := s.locals.upd 5 (.int IntTy.i32 0), mem := s.mem, ro := s.ro }
      let u2 : State := { locals := u1.locals.upd 11 (.int IntTy.i32 1), mem := s.mem, ro := s.ro }
      have hlt : StepCall prog s (.bin 5 .lt (some IntTy.u32) 4 3) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 limit)
          (v := .int IntTy.i32 0)
        · simpa [u1, Locals.upd] using h4
        · simpa [u1, Locals.upd] using h3
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
          omega
      have hbr : StepCall prog u1 (.branch 5 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have hc : StepCall prog u1 (.const 11 (.int IntTy.i32 1)) .normal u2 :=
        StepCall.lift StepF.const
      have hret : StepCall prog u2 (.ret (some 11)) (.ret (some (.int IntTy.i32 1))) u2 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [u2, u1, Locals.upd]
      have hrun1 : RunsCall prog s scanB1 (.jump 3) u1 := by
        unfold scanB1
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hrun3 : RunsCall prog u1 scanB3 (.ret (some (.int IntTy.i32 1))) u2 := by
        unfold scanB3
        exact RunsCall.step hc (RunsCall.stop hret (by simp))
      refine ⟨u2, BlockRunsCall.jump (s := s) (l := 1) (l' := 3) (s' := u1)
        (by simpa [scanB1_eq] using hrun1)
        (BlockRunsCall.ret (s := u1) (l := 3) (by simpa [scanB3_eq] using hrun3)), ?_⟩
      simp [u2, u1]
  | @step k s h0 h3 h4 hP hlen hk hfin hro next ih =>
      obtain ⟨sF, hF, hmem⟩ := ih
      refine ⟨sF, scan_step_cons s pb po k limit P _ sF h0 h3 h4 hP hlen hk hfin hro hF, ?_⟩
      simpa [scanU7] using hmem


def scanB0 : List Instr :=
  [.const 2 (.int IntTy.u32 3),
   .bin 3 .mul (some IntTy.u32) 1 2,
   .const 4 (.int IntTy.u32 0),
   .jump 1]
theorem scanB0_eq : tobj_tess_finite_scan.block 0 = scanB0 := rfl

theorem wrap_u32_succ (k : Nat) (h : k + 1 < 2 ^ 32) :
    IntTy.wrap IntTy.u32 ((k : Int) + 1) = k + 1 := by
  have h0 : (0 : Int) ≤ (k : Int) + 1 := by omega
  have h1 : (k : Int) + 1 < (IntTy.u32.modulus : Int) := by
    dsimp [IntTy.modulus, IntTy.u32]; omega
  simp [IntTy.wrap, Int.emod_eq_of_lt h0 h1]

theorem scan_loop_build (m : Nat) :
    ∀ (k limit : Nat) (s : State) (pb po : Nat) (P : Block),
      limit - k = m →
      limit < 2 ^ 32 →
      s.locals 0 = some (.ptr pb po) →
      s.locals 3 = some (.int IntTy.u32 limit) →
      s.locals 4 = some (.int IntTy.u32 k) →
      s.mem pb = some P →
      po + 4 * limit ≤ P.length →
      k ≤ limit →
      (∀ j, k ≤ j → j < limit → pointFinite P po j = true) →
      s.ro = false →
      ScanLoop P pb po limit k s := by
  induction m with
  | zero =>
      intro k limit s pb po P hm hlim32 h0 h3 h4 hP hlen hk hall hro
      have hklim : k = limit := by omega
      exact ScanLoop.done h3 h4 hklim
  | succ m ih =>
      intro k limit s pb po P hm hlim32 h0 h3 h4 hP hlen hk hall hro
      by_cases hklt : k < limit
      · have hklt32 : k + 1 < 2 ^ 32 := by omega
        have hfin : pointFinite P po k = true := hall k (by omega) hklt
        have h0' : (scanU7 s pb po k P).locals 0 = some (.ptr pb po) := by
          simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd, h0]
        have h3' : (scanU7 s pb po k P).locals 3 = some (.int IntTy.u32 limit) := by
          simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd, h3]
        have h4' : (scanU7 s pb po k P).locals 4 = some (.int IntTy.u32 (k + 1)) := by
          simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd,
            h4, wrap_u32_succ k hklt32]
        have hP' : (scanU7 s pb po k P).mem pb = some P := by
          simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, hP]
        have hro' : (scanU7 s pb po k P).ro = false := by
          simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, hro]
        exact ScanLoop.step h0 h3 h4 hP (by omega) hklt hfin hro
          (ih (k + 1) limit (scanU7 s pb po k P) pb po P (by omega) hlim32
            h0' h3' h4' hP' hlen (by omega)
            (by intro j hj hjl; exact hall j (by omega) hjl) hro')
      · have hklim : k = limit := by omega
        exact ScanLoop.done h3 h4 hklim

theorem tobj_tess_finite_scan_refines
    (s : State) (pb po n : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hall : ∀ j, j < scanLimit n → pointFinite P po j = true)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s tobj_tess_finite_scan 0
      (.ret (some (.int IntTy.i32 1))) sF ∧ sF.mem = s.mem := by
  let s1 : State := { locals := s.locals.upd 2 (.int IntTy.u32 3), mem := s.mem, ro := s.ro }
  let s2 : State := { locals := s1.locals.upd 3 (.int IntTy.u32 (scanLimit n)), mem := s.mem, ro := s.ro }
  let s3 : State := { locals := s2.locals.upd 4 (.int IntTy.u32 0), mem := s.mem, ro := s.ro }
  have hlim32 : scanLimit n < 2 ^ 32 := by
    dsimp [scanLimit, IntTy.wrap, IntTy.u32, IntTy.modulus]
    have hp : (0 : Int) < 4294967296 := by decide
    have hnn : 0 ≤ (n : Int) * 3 % 4294967296 := Int.emod_nonneg _ (by decide)
    have hlt : (n : Int) * 3 % 4294967296 < 4294967296 := Int.emod_lt_of_pos _ hp
    exact (Int.toNat_lt hnn).mpr hlt
  have hc2 : StepCall prog s (.const 2 (.int IntTy.u32 3)) .normal s1 :=
    StepCall.lift StepF.const
  have hmul : StepCall prog s1 (.bin 3 .mul (some IntTy.u32) 1 2) .normal s2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (scanLimit n))
    · simp [s1, Locals.upd, h1]
    · simp [s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, scanLimit]
  have hc4 : StepCall prog s2 (.const 4 (.int IntTy.u32 0)) .normal s3 :=
    StepCall.lift StepF.const
  have hrun0 : RunsCall prog s scanB0 (.jump 1) s3 := by
    unfold scanB0
    exact RunsCall.step hc2 (RunsCall.step hmul (RunsCall.step hc4
      (RunsCall.stop (StepCall.lift (StepF.jump (target := 1))) (by simp))))
  have hloop : ScanLoop P pb po (scanLimit n) 0 s3 :=
    scan_loop_build (scanLimit n) 0 (scanLimit n) s3 pb po P rfl hlim32
      (by simp [s3, s2, s1, Locals.upd, h0])
      (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, hP])
      (by simpa [s3, s2, s1] using hlen)
      (by omega)
      (by intro j hj hjl; exact hall j hjl)
      (by simp [s3, s2, s1, hro])
  obtain ⟨sF, hF, hmem⟩ := scan_loop_sound hloop
  refine ⟨sF, BlockRunsCall.jump (s := s) (l := 0) (l' := 1) (s' := s3)
    (by simpa [scanB0_eq] using hrun0) hF, ?_⟩
  simpa [s3, s2, s1] using hmem


theorem tobj_tess_finite_scan_call_summary
    (s : State) (dst ptre nreg : Reg) (pb po n : Nat) (P : Block)
    (hargs : readArgs s.locals #[ptre, nreg] =
      some #[.ptr pb po, .int IntTy.u32 n])
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hall : ∀ j, j < scanLimit n → pointFinite P po j = true)
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 11 #[ptre, nreg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 1) } := by
  let vs : Array Val := #[.ptr pb po, .int IntTy.u32 n]
  let frame : State := ⟨frameLocals tobj_tess_finite_scan.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.ptr pb po) := by
    simp [frame, vs, frameLocals, tobj_tess_finite_scan, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have h1 : frame.locals 1 = some (.int IntTy.u32 n) := by
    simp [frame, vs, frameLocals, tobj_tess_finite_scan, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  obtain ⟨sF, hF, hmem⟩ := tobj_tess_finite_scan_refines frame pb po n P
    h0 h1 hn32 (by simp [frame, hP]) (by simpa [frame] using hlen)
    (by simpa [frame] using hall) (by simp [frame, hro])
  have hstep := StepCall.callSome (dst := dst) (f := 11) (args := #[ptre, nreg])
    (vs := vs) (fn := tobj_tess_finite_scan) (v := .int IntTy.i32 1)
    (s' := sF) hargs rfl rfl hF
  simpa [frame, hmem] using hstep

end Obj.C0
