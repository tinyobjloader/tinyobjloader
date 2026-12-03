import Obj.C0.FiniteScanLoop

set_option linter.unusedSimpArgs false

namespace Obj.C0

open Obj.C0.Gen

def scanB4 : List Instr :=
  [.const 12 (.int IntTy.i32 0), .ret (some 12)]
theorem scanB4_eq : tobj_tess_finite_scan.block 4 = scanB4 := rfl

theorem scan_block2_fail
    (s : State) (pb po k : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h4 : s.locals 4 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hlen : po + k * 4 + 4 ≤ P.length)
    (hfin : pointFinite P po k = false)
    (hro : s.ro = false) :
    let u2 := { s with locals := s.locals.upd 6 (.ptr pb (po + k * 4)) }
    let u3 := { u2 with locals := u2.locals.upd 7 (.f32 (pointF32 P po k)) }
    let u4 := { u3 with locals := u3.locals.upd 8 (.f64 (pointF64 P po k)) }
    let u5 := { u4 with locals := u4.locals.upd 9 (.int IntTy.i32 0) }
    RunsCall prog s (tobj_tess_finite_scan.block 2) (.jump 4) u5 := by
  dsimp only
  let u2 : State := { s with locals := s.locals.upd 6 (.ptr pb (po + k * 4)) }
  let u3 : State := { u2 with locals := u2.locals.upd 7 (.f32 (pointF32 P po k)) }
  let u4 : State := { u3 with locals := u3.locals.upd 8 (.f64 (pointF64 P po k)) }
  let u5 : State := { u4 with locals := u4.locals.upd 9 (.int IntTy.i32 0) }
  have hidx : StepCall prog s (.index 6 0 4 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := k)
      (p' := .ptr pb (po + k * 4))
    · simpa [u2, Locals.upd] using h0
    · simpa [u2, Locals.upd] using h4
    · simp [u2, Memory.ptrAddN, hP, hlen]
      omega
  have hload : StepCall prog u2 (.load 7 .f32 6) .normal u3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + k * 4)) (v := .f32 (pointF32 P po k))
    · simp [u3, u2, Locals.upd]
    · simp [Memory.load, readBytes, pointF32, u2, hP, hlen]
  have hcast : StepCall prog u3 (.fcast 8 .f64 7) .normal u4 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pointF32 P po k)) (v := .f64 (pointF64 P po k))
    · simp [u4, u3, Locals.upd]
    · simp [Memory.evalFCast, pointF64]
  have hfin' : finB (pointF64 P po k) = false := by simpa [pointFinite] using hfin
  have hcall : StepCall prog u4 (.call (some 9) 10 #[8]) .normal u5 := by
    simpa [u5, finVal, hfin'] using
      tobj_is_finite_call_summary u4 9 8 (pointF64 P po k)
        (by simp [u4, u3, u2, Locals.upd]) (by simp [u4, u3, u2, hro])
  have hbr : StepCall prog u5 (.branch 9 5 4) (.jump 4) u5 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [u5, u4, u3, u2, Locals.upd]
    · simp [Memory.truthy]
  simp [tobj_tess_finite_scan, Func.block]
  exact RunsCall.step hidx (RunsCall.step hload (RunsCall.step hcast
    (RunsCall.step hcall (RunsCall.stop hbr (by simp)))))

theorem scan_block4_ret0
    (s : State) :
    let u := { s with locals := s.locals.upd 12 (.int IntTy.i32 0) }
    RunsCall prog s scanB4 (.ret (some (.int IntTy.i32 0))) u := by
  dsimp only
  let u : State := { s with locals := s.locals.upd 12 (.int IntTy.i32 0) }
  have hc : StepCall prog s (.const 12 (.int IntTy.i32 0)) .normal u :=
    StepCall.lift StepF.const
  have hret : StepCall prog u (.ret (some 12)) (.ret (some (.int IntTy.i32 0))) u := by
    apply StepCall.lift
    apply StepF.retSome
    simp [u, Locals.upd]
  unfold scanB4
  exact RunsCall.step hc (RunsCall.stop hret (by simp))


inductive ScanFail (P : Block) (pb po limit : Nat) : Nat → State → Prop where
  | hit {k s}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h4 : s.locals 4 = some (.int IntTy.u32 k))
      (hP : s.mem pb = some P)
      (hlen : po + k * 4 + 4 ≤ P.length)
      (hk : k < limit)
      (hfin : pointFinite P po k = false)
      (hro : s.ro = false) :
      ScanFail P pb po limit k s
  | skip {k s}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h4 : s.locals 4 = some (.int IntTy.u32 k))
      (hP : s.mem pb = some P)
      (hlen : po + k * 4 + 4 ≤ P.length)
      (hk : k < limit)
      (hfin : pointFinite P po k = true)
      (hro : s.ro = false)
      (next : ScanFail P pb po limit (k + 1) (scanU7 s pb po k P)) :
      ScanFail P pb po limit k s

theorem scan_fail_sound {P : Block} {pb po limit k : Nat} {s : State}
    (h : ScanFail P pb po limit k s) :
    ∃ sF, BlockRunsCall prog s tobj_tess_finite_scan 1
      (.ret (some (.int IntTy.i32 0))) sF ∧ sF.mem = s.mem := by
  induction h with
  | @hit k s h0 h3 h4 hP hlen hk hfin hro =>
      let u1 : State := { s with locals := s.locals.upd 5 (.int IntTy.i32 1) }
      let u2 : State := { u1 with locals := u1.locals.upd 6 (.ptr pb (po + k * 4)) }
      let u3 : State := { u2 with locals := u2.locals.upd 7 (.f32 (pointF32 P po k)) }
      let u4 : State := { u3 with locals := u3.locals.upd 8 (.f64 (pointF64 P po k)) }
      let u5 : State := { u4 with locals := u4.locals.upd 9 (.int IntTy.i32 0) }
      let ur : State := { u5 with locals := u5.locals.upd 12 (.int IntTy.i32 0) }
      have h1 : RunsCall prog s scanB1 (.jump 2) u1 := by
        simpa [u1, scanB1_eq] using scan_block1_jump2 s k limit h3 h4 hk
      have h2 : RunsCall prog u1 (tobj_tess_finite_scan.block 2) (.jump 4) u5 := by
        have := scan_block2_fail u1 pb po k P
          (by simp [u1, Locals.upd, h0])
          (by simp [u1, Locals.upd, h4])
          (by simp [u1, hP])
          (by omega) hfin (by simp [u1, hro])
        simpa [u5, u4, u3, u2, u1] using this
      have h4r : RunsCall prog u5 scanB4 (.ret (some (.int IntTy.i32 0))) ur := by
        simpa [ur] using scan_block4_ret0 u5
      refine ⟨ur, BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := u1)
        (by simpa [scanB1_eq] using h1)
        (BlockRunsCall.jump (s := u1) (l := 2) (l' := 4) (s' := u5)
          (by simpa [scanB2_eq] using h2)
          (BlockRunsCall.ret (s := u5) (l := 4)
            (by simpa [scanB4_eq] using h4r))), ?_⟩
      simp [ur, u5, u4, u3, u2, u1]
  | @skip k s h0 h3 h4 hP hlen hk hfin hro next ih =>
      obtain ⟨sF, hF, hmem⟩ := ih
      refine ⟨sF, scan_step_cons s pb po k limit P _ sF h0 h3 h4 hP hlen hk hfin hro hF, ?_⟩
      simpa [scanU7] using hmem


theorem scan_fail_build (limit : Nat) (d : Nat) :
    ∀ (j k : Nat) (s : State) (pb po : Nat) (P : Block),
      j - k = d →
      k ≤ j →
      j < limit →
      limit < 2 ^ 32 →
      s.locals 0 = some (.ptr pb po) →
      s.locals 3 = some (.int IntTy.u32 limit) →
      s.locals 4 = some (.int IntTy.u32 k) →
      s.mem pb = some P →
      po + 4 * limit ≤ P.length →
      pointFinite P po j = false →
      (∀ i, k ≤ i → i < j → pointFinite P po i = true) →
      s.ro = false →
      ScanFail P pb po limit k s := by
  induction d with
  | zero =>
      intro j k s pb po P hd hk hj hlim32 h0 h3 h4 hP hlen hfinj hall hro
      have hkj : k = j := by omega
      subst k
      exact ScanFail.hit h0 h3 h4 hP (by omega) (by omega) hfinj hro
  | succ d ih =>
      intro j k s pb po P hd hk hj hlim32 h0 h3 h4 hP hlen hfinj hall hro
      by_cases hkj : k = j
      · subst k
        exact ScanFail.hit h0 h3 h4 hP (by omega) (by omega) hfinj hro
      · have hklt : k < j := by omega
        have hfin_k : pointFinite P po k = true := hall k (by omega) (by omega)
        have next := ih j (k + 1) (scanU7 s pb po k P) pb po P (by omega)
          (by omega) hj hlim32
          (by simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd, h0])
          (by simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd, h3])
          (by simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, Locals.upd, h4,
            wrap_u32_succ k (by omega)])
          (by simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, hP])
          hlen hfinj
          (by intro i hi hij; exact hall i (by omega) hij)
          (by simp [scanU7, scanU5, scanU4, scanU3, scanU2, scanU1, hro])
        exact ScanFail.skip h0 h3 h4 hP (by omega) (by omega) hfin_k hro next

theorem tobj_tess_finite_scan_fail_refines
    (s : State) (pb po n : Nat) (P : Block) (j : Nat)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hj : j < scanLimit n)
    (hfinj : pointFinite P po j = false)
    (hall : ∀ i, i < j → pointFinite P po i = true)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s tobj_tess_finite_scan 0
      (.ret (some (.int IntTy.i32 0))) sF ∧ sF.mem = s.mem := by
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
  have hloop : ScanFail P pb po (scanLimit n) 0 s3 :=
    scan_fail_build (scanLimit n) j j 0 s3 pb po P rfl (by omega) hj hlim32
      (by simp [s3, s2, s1, Locals.upd, h0])
      (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, Locals.upd])
      (by simp [s3, s2, s1, hP])
      (by simpa [s3, s2, s1] using hlen)
      hfinj (by intro i hi hij; exact hall i hij)
      (by simp [s3, s2, s1, hro])
  obtain ⟨sF, hF, hmem⟩ := scan_fail_sound hloop
  refine ⟨sF, BlockRunsCall.jump (s := s) (l := 0) (l' := 1) (s' := s3)
    (by simpa [scanB0_eq] using hrun0) hF, ?_⟩
  simpa [s3, s2, s1] using hmem


theorem tobj_tess_finite_scan_fail_call_summary
    (s : State) (dst ptre nreg : Reg) (pb po n : Nat) (P : Block) (j : Nat)
    (hargs : readArgs s.locals #[ptre, nreg] =
      some #[.ptr pb po, .int IntTy.u32 n])
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hj : j < scanLimit n)
    (hfinj : pointFinite P po j = false)
    (hall : ∀ i, i < j → pointFinite P po i = true)
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 11 #[ptre, nreg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 0) } := by
  let vs : Array Val := #[.ptr pb po, .int IntTy.u32 n]
  let frame : State := ⟨frameLocals tobj_tess_finite_scan.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.ptr pb po) := by
    simp [frame, vs, frameLocals, tobj_tess_finite_scan, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have h1 : frame.locals 1 = some (.int IntTy.u32 n) := by
    simp [frame, vs, frameLocals, tobj_tess_finite_scan, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  obtain ⟨sF, hF, hmem⟩ := tobj_tess_finite_scan_fail_refines frame pb po n P j
    h0 h1 hn32 (by simp [frame, hP]) (by simpa [frame] using hlen)
    hj hfinj hall (by simp [frame, hro])
  have hstep := StepCall.callSome (dst := dst) (f := 11) (args := #[ptre, nreg])
    (vs := vs) (fn := tobj_tess_finite_scan) (v := .int IntTy.i32 0)
    (s' := sF) hargs rfl rfl hF
  simpa [frame, hmem] using hstep

end Obj.C0
