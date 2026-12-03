import Obj.C0.CoordMax

set_option linter.unusedSimpArgs false

namespace Obj.C0

open Obj.C0.Gen

abbrev cmA (s : State) : State :=
  { locals := s.locals.upd 6 (.int IntTy.i32 1), mem := s.mem, ro := s.ro }
abbrev cmA0 (s : State) : State :=
  { locals := s.locals.upd 6 (.int IntTy.i32 0), mem := s.mem, ro := s.ro }
abbrev cmBU (s : State) (pb po i : Nat) (P : Block) : State :=
  { locals := ((((((cmA s).locals.upd 7 (.ptr pb (po + i * 4))).upd 8
      (.f32 (pf32 P po (i * 4)))).upd 9 (.f64 (pf64 P po (i * 4)))).upd 10
      (.f64 (dabsM (pf64 P po (i * 4))))).upd 11 (.int IntTy.i32 1))
    mem := s.mem, ro := s.ro }
abbrev cmBS (s : State) (pb po i : Nat) (P : Block) : State :=
  { locals := ((((((cmA s).locals.upd 7 (.ptr pb (po + i * 4))).upd 8
      (.f32 (pf32 P po (i * 4)))).upd 9 (.f64 (pf64 P po (i * 4)))).upd 10
      (.f64 (dabsM (pf64 P po (i * 4))))).upd 11 (.int IntTy.i32 0))
    mem := s.mem, ro := s.ro }
abbrev cmCU (s : State) (pb po i : Nat) (P : Block) : State :=
  { locals := (cmBU s pb po i P).locals.upd 4
      (.f64 (dabsM (pf64 P po (i * 4))))
    mem := s.mem, ro := s.ro }
abbrev cmNext (s : State) (i : Nat) : State :=
  { locals := (s.locals.upd 12 (.int IntTy.u32 1)).upd 5
      (.int IntTy.u32 (cmInc i))
    mem := s.mem, ro := s.ro }

theorem cm_update_cons
    (s : State) (pb po i limit : Nat) (P : Block) (o : Outcome) (sF : State)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h3 : s.locals 3 = some (.int IntTy.u32 limit))
    (h5 : s.locals 5 = some (.int IntTy.u32 i))
    (h4 : s.locals 4 = some (.f64 (cmMax P po i)))
    (hP : s.mem pb = some P)
    (hlen : po + i * 4 + 4 ≤ P.length)
    (hi : i < limit)
    (hgt : Float.lt (Memory.f64Of (cmMax P po i))
      (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = true)
    (hro : s.ro = false)
    (rest : BlockRunsCall prog (cmNext (cmCU s pb po i P) i) coordMaxFunc 1 o sF) :
    BlockRunsCall prog s coordMaxFunc 1 o sF := by
  have h1 : RunsCall prog s cmB1 (.jump 2) (cmA s) := by
    simpa [cmA] using coordmax_block1_jump2 s i limit h3 h5 hi
  have h2 : RunsCall prog (cmA s) cmB2 (.jump 4) (cmBU s pb po i P) := by
    have := coordmax_block2_jump4 (cmA s) pb po i P (cmMax P po i)
      (by simp [cmA, Locals.upd, h0])
      (by simp [cmA, Locals.upd, h5])
      (by simp [cmA, Locals.upd, h4])
      (by simp [cmA, hP])
      (by omega) hgt (by simp [cmA, hro])
    simpa [cmBU, cmA] using this
  have h4r : RunsCall prog (cmBU s pb po i P) cmB4 (.jump 5)
      (cmCU s pb po i P) := by
    have := coordmax_block4_jump5 (cmBU s pb po i P)
      (dabsM (pf64 P po (i * 4)))
      (by simp [cmBU, Locals.upd])
    simpa [cmCU, cmBU] using this
  have h5r : RunsCall prog (cmCU s pb po i P) cmB5 (.jump 1)
      (cmNext (cmCU s pb po i P) i) := by
    have := coordmax_block5_jump1 (cmCU s pb po i P) i
      (by simp [cmCU, cmBU, Locals.upd, h5])
    simpa [cmNext] using this
  exact BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := cmA s)
    (by simpa [cmB1_eq] using h1)
    (BlockRunsCall.jump (s := cmA s) (l := 2) (l' := 4) (s' := cmBU s pb po i P)
      (by simpa [cmB2_eq] using h2)
      (BlockRunsCall.jump (s := cmBU s pb po i P) (l := 4) (l' := 5)
        (s' := cmCU s pb po i P) (by simpa [cmB4_eq] using h4r)
        (BlockRunsCall.jump (s := cmCU s pb po i P) (l := 5) (l' := 1)
          (s' := cmNext (cmCU s pb po i P) i) (by simpa [cmB5_eq] using h5r)
          rest)))

theorem cm_skip_cons
    (s : State) (pb po i limit : Nat) (P : Block) (o : Outcome) (sF : State)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h3 : s.locals 3 = some (.int IntTy.u32 limit))
    (h5 : s.locals 5 = some (.int IntTy.u32 i))
    (h4 : s.locals 4 = some (.f64 (cmMax P po i)))
    (hP : s.mem pb = some P)
    (hlen : po + i * 4 + 4 ≤ P.length)
    (hi : i < limit)
    (hgt : Float.lt (Memory.f64Of (cmMax P po i))
      (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = false)
    (hro : s.ro = false)
    (rest : BlockRunsCall prog (cmNext (cmBS s pb po i P) i) coordMaxFunc 1 o sF) :
    BlockRunsCall prog s coordMaxFunc 1 o sF := by
  have h1 : RunsCall prog s cmB1 (.jump 2) (cmA s) := by
    simpa [cmA] using coordmax_block1_jump2 s i limit h3 h5 hi
  have h2 : RunsCall prog (cmA s) cmB2 (.jump 5) (cmBS s pb po i P) := by
    have := coordmax_block2_jump5 (cmA s) pb po i P (cmMax P po i)
      (by simp [cmA, Locals.upd, h0])
      (by simp [cmA, Locals.upd, h5])
      (by simp [cmA, Locals.upd, h4])
      (by simp [cmA, hP])
      (by omega) hgt (by simp [cmA, hro])
    simpa [cmBS, cmA] using this
  have h5r : RunsCall prog (cmBS s pb po i P) cmB5 (.jump 1)
      (cmNext (cmBS s pb po i P) i) := by
    have := coordmax_block5_jump1 (cmBS s pb po i P) i
      (by simp [cmBS, Locals.upd, h5])
    simpa [cmNext] using this
  exact BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := cmA s)
    (by simpa [cmB1_eq] using h1)
    (BlockRunsCall.jump (s := cmA s) (l := 2) (l' := 5) (s' := cmBS s pb po i P)
      (by simpa [cmB2_eq] using h2)
      (BlockRunsCall.jump (s := cmBS s pb po i P) (l := 5) (l' := 1)
        (s' := cmNext (cmBS s pb po i P) i) (by simpa [cmB5_eq] using h5r)
        rest))


inductive CoordMaxLoop (P : Block) (pb po limit : Nat) : Nat → Nat → State → Prop where
  | done {i acc s}
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h5 : s.locals 5 = some (.int IntTy.u32 i))
      (h4 : s.locals 4 = some (.f64 acc))
      (hk : i = limit) (hinv : acc = cmMax P po i) :
      CoordMaxLoop P pb po limit i acc s
  | update {i acc s}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h5 : s.locals 5 = some (.int IntTy.u32 i))
      (h4 : s.locals 4 = some (.f64 acc))
      (hP : s.mem pb = some P)
      (hlen : po + i * 4 + 4 ≤ P.length)
      (hi : i < limit)
      (hgt : Float.lt (Memory.f64Of acc)
        (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = true)
      (hro : s.ro = false)
      (hinv : acc = cmMax P po i)
      (next : CoordMaxLoop P pb po limit (i + 1)
        (dabsM (pf64 P po (i * 4))) (cmNext (cmCU s pb po i P) i)) :
      CoordMaxLoop P pb po limit i acc s
  | skip {i acc s}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h5 : s.locals 5 = some (.int IntTy.u32 i))
      (h4 : s.locals 4 = some (.f64 acc))
      (hP : s.mem pb = some P)
      (hlen : po + i * 4 + 4 ≤ P.length)
      (hi : i < limit)
      (hgt : Float.lt (Memory.f64Of acc)
        (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = false)
      (hro : s.ro = false)
      (hinv : acc = cmMax P po i)
      (next : CoordMaxLoop P pb po limit (i + 1) acc (cmNext (cmBS s pb po i P) i)) :
      CoordMaxLoop P pb po limit i acc s

theorem coordmax_loop_sound {P : Block} {pb po limit i acc : Nat} {s : State}
    (h : CoordMaxLoop P pb po limit i acc s) :
    ∃ v sFinal, BlockRunsCall prog s coordMaxFunc 1
      (.ret (some (.f64 v))) sFinal ∧ v = cmMax P po limit ∧
      sFinal.mem = s.mem := by
  induction h with
  | @done i acc s h3 h5 h4 hk hinv =>
      let u1 : State := { s with locals := s.locals.upd 6 (.int IntTy.i32 0) }
      let u2 : State := u1
      have hlt : StepCall prog s (.bin 6 .lt (some IntTy.u32) 5 3) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 limit)
          (v := .int IntTy.i32 0)
        · simpa [u1, Locals.upd] using h5
        · simpa [u1, Locals.upd] using h3
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
          omega
      have hbr : StepCall prog u1 (.branch 6 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have hret : StepCall prog u1 (.ret (some 4)) (.ret (some (.f64 acc))) u1 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [u1, u2, Locals.upd, h4]
      have hrun1 : RunsCall prog s cmB1 (.jump 3) u1 := by
        unfold cmB1
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hrun3 : RunsCall prog u1 cmB3 (.ret (some (.f64 acc))) u1 := by
        unfold cmB3
        exact RunsCall.stop hret (by simp)
      refine ⟨acc, u1, BlockRunsCall.jump (s := s) (l := 1) (l' := 3) (s' := u1)
        (by simpa [cmB1_eq] using hrun1)
        (BlockRunsCall.ret (s := u1) (l := 3) (by simpa [cmB3_eq] using hrun3)),
        ?_, ?_⟩
      · rw [hk] at hinv; exact hinv
      · simp [u1]
  | @update i acc s h0 h3 h5 h4 hP hlen hi hgt hro hinv next ih =>
      obtain ⟨v, sF, hF, hv, hmem⟩ := ih
      have h4' : s.locals 4 = some (.f64 (cmMax P po i)) := by simpa [hinv] using h4
      have hgt' : Float.lt (Memory.f64Of (cmMax P po i))
          (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = true := by simpa [hinv] using hgt
      refine ⟨v, sF, cm_update_cons s pb po i limit P _ sF h0 h3 h5 h4' hP hlen hi hgt' hro hF,
        hv, ?_⟩
      simpa [cmNext] using hmem
  | @skip i acc s h0 h3 h5 h4 hP hlen hi hgt hro hinv next ih =>
      obtain ⟨v, sF, hF, hv, hmem⟩ := ih
      have h4' : s.locals 4 = some (.f64 (cmMax P po i)) := by simpa [hinv] using h4
      have hgt' : Float.lt (Memory.f64Of (cmMax P po i))
          (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = false := by simpa [hinv] using hgt
      refine ⟨v, sF, cm_skip_cons s pb po i limit P _ sF h0 h3 h5 h4' hP hlen hi hgt' hro hF,
        hv, ?_⟩
      simpa [cmNext] using hmem


theorem fmax_eq_right {a b : Nat}
    (h : Float.lt (Memory.f64Of a) (Memory.f64Of b) = true) :
    fmax a b = b := by simp [fmax, h]

theorem fmax_eq_left {a b : Nat}
    (h : Float.lt (Memory.f64Of a) (Memory.f64Of b) = false) :
    fmax a b = a := by simp [fmax, h]


theorem coordmax_loop_build (FO : FloatOrder) (limit : Nat) (d : Nat) :
    ∀ (i acc : Nat) (s : State) (pb po : Nat) (P : Block),
      limit - i = d →
      limit < 2 ^ 32 →
      s.locals 0 = some (.ptr pb po) →
      s.locals 3 = some (.int IntTy.u32 limit) →
      s.locals 5 = some (.int IntTy.u32 i) →
      s.locals 4 = some (.f64 acc) →
      s.mem pb = some P →
      po + 4 * limit ≤ P.length →
      i ≤ limit →
      acc = cmMax P po i →
      s.ro = false →
      CoordMaxLoop P pb po limit i acc s := by
  induction d with
  | zero =>
      intro i acc s pb po P hd hlim32 h0 h3 h5 h4 hP hlen hile hinv hro
      have hk : i = limit := by omega
      exact CoordMaxLoop.done h3 h5 h4 hk hinv
  | succ d ih =>
      intro i acc s pb po P hd hlim32 h0 h3 h5 h4 hP hlen hile hinv hro
      by_cases hilt : i < limit
      · have hlen_i : po + i * 4 + 4 ≤ P.length := by omega
        have hi32 : i + 1 < 2 ^ 32 := by omega
        let a := dabsM (pf64 P po (i * 4))
        by_cases hgt : Float.lt (Memory.f64Of acc) (Memory.f64Of a) = true
        · have hgt' : Float.lt (Memory.f64Of (cmMax P po i)) (Memory.f64Of a) = true := by
            simpa [hinv] using hgt
          have hinv' : a = cmMax P po (i + 1) := by
            calc
              a = fmax (cmMax P po i) a := (fmax_eq_right hgt').symm
              _ = cmMax P po (i + 1) := by simp [cmMax, a]
          have next := ih (i + 1) a (cmNext (cmCU s pb po i P) i) pb po P
            (by omega) hlim32
            (by simp [cmNext, cmCU, cmBU, cmA, Locals.upd, h0])
            (by simp [cmNext, cmCU, cmBU, cmA, Locals.upd, h3])
            (by simp [cmNext, cmCU, cmBU, cmA, Locals.upd, h5, cmInc, wrap_u32_succ i hi32])
            (by simp [cmNext, cmCU, cmBU, cmA, Locals.upd, a])
            (by simp [cmNext, cmCU, cmBU, hP])
            hlen (by omega) hinv'
            (by simp [cmNext, cmCU, cmBU, cmA, hro])
          exact CoordMaxLoop.update h0 h3 h5 h4 hP hlen_i hilt hgt hro hinv next
        · have hgtf : Float.lt (Memory.f64Of acc) (Memory.f64Of a) = false := by
            cases hv : Float.lt (Memory.f64Of acc) (Memory.f64Of a) <;> simp_all
          have hgtf' : Float.lt (Memory.f64Of (cmMax P po i)) (Memory.f64Of a) = false := by
            simpa [hinv] using hgtf
          have hinv' : acc = cmMax P po (i + 1) := by
            calc
              acc = cmMax P po i := hinv
              _ = fmax (cmMax P po i) a := (fmax_eq_left hgtf').symm
              _ = cmMax P po (i + 1) := by simp [cmMax, a]
          have next := ih (i + 1) acc (cmNext (cmBS s pb po i P) i) pb po P
            (by omega) hlim32
            (by simp [cmNext, cmBS, cmA, Locals.upd, h0])
            (by simp [cmNext, cmBS, cmA, Locals.upd, h3])
            (by simp [cmNext, cmBS, cmA, Locals.upd, h5, cmInc, wrap_u32_succ i hi32])
            (by simp [cmNext, cmBS, cmA, Locals.upd, h4])
            (by simp [cmNext, cmBS, hP])
            hlen (by omega) hinv'
            (by simp [cmNext, cmBS, cmA, hro])
          exact CoordMaxLoop.skip h0 h3 h5 h4 hP hlen_i hilt hgtf hro hinv next
      · have hk : i = limit := by omega
        exact CoordMaxLoop.done h3 h5 h4 hk hinv

theorem coordmax_loop_complete (FO : FloatOrder)
    (s : State) (pb po n : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hro : s.ro = false) :
    ∃ v sF, BlockRunsCall prog s coordMaxFunc 0
      (.ret (some (.f64 v))) sF ∧ v = cmMax P po (scanLimit n) ∧
      sF.mem = s.mem := by
  let s1 : State := { locals := s.locals.upd 2 (.int IntTy.u32 3), mem := s.mem, ro := s.ro }
  let s2 : State := { locals := s1.locals.upd 3 (.int IntTy.u32 (scanLimit n)), mem := s.mem, ro := s.ro }
  let s3 : State := { locals := s2.locals.upd 5 (.int IntTy.u32 0), mem := s.mem, ro := s.ro }
  let s4 : State := { locals := s3.locals.upd 4 (.f64 0), mem := s.mem, ro := s.ro }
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
  have hc5 : StepCall prog s2 (.const 5 (.int IntTy.u32 0)) .normal s3 :=
    StepCall.lift StepF.const
  have hc4 : StepCall prog s3 (.const 4 (.f64 0)) .normal s4 :=
    StepCall.lift StepF.const
  have hrun0 : RunsCall prog s cmB0 (.jump 1) s4 := by
    unfold cmB0
    exact RunsCall.step hc2 (RunsCall.step hmul (RunsCall.step hc5
      (RunsCall.step hc4 (RunsCall.stop (StepCall.lift (StepF.jump (target := 1))) (by simp)))))
  have hloop : CoordMaxLoop P pb po (scanLimit n) 0 0 s4 :=
    coordmax_loop_build FO (scanLimit n) (scanLimit n) 0 0 s4 pb po P rfl hlim32
      (by simp [s4, s3, s2, s1, Locals.upd, h0])
      (by simp [s4, s3, s2, s1, Locals.upd])
      (by simp [s4, s3, s2, s1, Locals.upd])
      (by simp [s4, s3, s2, s1, Locals.upd])
      (by simp [s4, s3, s2, s1, hP])
      (by simpa [s4, s3, s2, s1] using hlen)
      (by omega) (by simp [cmMax])
      (by simp [s4, s3, s2, s1, hro])
  obtain ⟨v, sF, hF, hv, hmem⟩ := coordmax_loop_sound hloop
  refine ⟨v, sF, ?_, hv, ?_⟩
  · exact BlockRunsCall.jump (s := s) (l := 0) (l' := 1) (s' := s4)
      (by simpa [cmB0_eq] using hrun0) hF
  · simpa [s4, s3, s2, s1] using hmem



theorem tobj_tess_coordmax_call_summary
    (s : State) (dst preg nreg : Reg) (pb po n : Nat) (P : Block)
    (FO : FloatOrder)
    (hargs : readArgs s.locals #[preg, nreg] =
      some #[.ptr pb po, .int IntTy.u32 n])
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 4 * scanLimit n ≤ P.length)
    (hro : s.ro = false) :
    StepCall prog s (.call (some dst) 12 #[preg, nreg]) .normal
      { s with locals := s.locals.upd dst (.f64 (cmMax P po (scanLimit n))) } := by
  let vs : Array Val := #[.ptr pb po, .int IntTy.u32 n]
  let frame : State := ⟨frameLocals coordMaxFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.ptr pb po) := by
    simp [frame, vs, frameLocals, coordMaxFunc, Obj.C0.Gen.tobj_tess_coordmax,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.int IntTy.u32 n) := by
    simp [frame, vs, frameLocals, coordMaxFunc, Obj.C0.Gen.tobj_tess_coordmax,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨v, sF, hF, hv, hmem⟩ := coordmax_loop_complete FO frame pb po n P
    h0 h1 hn32 (by simp [frame, hP]) (by simpa [frame] using hlen)
    (by simp [frame, hro])
  have hstep := StepCall.callSome (dst := dst) (f := 12) (args := #[preg, nreg])
    (vs := vs) (fn := coordMaxFunc) (v := .f64 v) (s' := sF)
    hargs rfl rfl hF
  simpa [frame, hmem, hv] using hstep

end Obj.C0
