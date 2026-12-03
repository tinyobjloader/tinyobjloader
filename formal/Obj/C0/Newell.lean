import Obj.C0.NormalGiven

set_option linter.unusedSimpArgs false

/-!
# Newell-normal loop skeleton
-/
namespace Obj.C0

open Obj.C0.Gen

def newellJ (k n : Nat) : Nat :=
  IntTy.wrap IntTy.u32
    ((((max (IntTy.wrap IntTy.u32 ((k : Int) + 1)) 0 : Nat) : Int)) % (n : Int))

def newellFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 3 (.int IntTy.u32 0),
      .const 4 (.f64 0),
      .const 5 (.f64 0),
      .const 6 (.f64 0),
      .jump 1
    ],
    #[
      .bin 7 .lt (some IntTy.u32) 3 1,
      .branch 7 2 3
    ],
    #[
      .const 8 (.int IntTy.u32 1),
      .bin 9 .add (some IntTy.u32) 3 8,
      .bin 10 .mod (some IntTy.u32) 9 1,
      .ret none
    ],
    #[
      .ret none
    ]
  ]

theorem newell_init_refines
    (s : State) :
    let u := { s with locals :=
      ((((s.locals.upd 3 (.int IntTy.u32 0)).upd 4 (.f64 0)).upd 5 (.f64 0)).upd 6 (.f64 0)) }
    RunsCall prog s (newellFunc.block 0) (.jump 1) u := by
  dsimp only
  let s1 : State := { s with locals := s.locals.upd 3 (.int IntTy.u32 0) }
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.f64 0) }
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.f64 0) }
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.f64 0) }
  have h1 : StepCall prog s (.const 3 (.int IntTy.u32 0)) .normal s1 :=
    StepCall.lift StepF.const
  have h2 : StepCall prog s1 (.const 4 (.f64 0)) .normal s2 :=
    StepCall.lift StepF.const
  have h3 : StepCall prog s2 (.const 5 (.f64 0)) .normal s3 :=
    StepCall.lift StepF.const
  have h4 : StepCall prog s3 (.const 6 (.f64 0)) .normal s4 :=
    StepCall.lift StepF.const
  have h5 : StepCall prog s4 (.jump 1) (.jump 1) s4 :=
    StepCall.lift (StepF.jump (target := 1))
  simp [newellFunc]
  exact RunsCall.step h1 (RunsCall.step h2 (RunsCall.step h3
    (RunsCall.step h4 (RunsCall.stop h5 (by simp)))))

theorem newell_test_jump2
    (s : State) (k n : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hk : k < n) :
    let u := { s with locals := s.locals.upd 7 (.int IntTy.i32 1) }
    RunsCall prog s (newellFunc.block 1) (.jump 2) u := by
  dsimp only
  let u := { s with locals := s.locals.upd 7 (.int IntTy.i32 1) }
  have hlt : StepCall prog s (.bin 7 .lt (some IntTy.u32) 3 1) .normal u := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
      (v := .int IntTy.i32 1)
    · simpa [u, Locals.upd] using h3
    · simpa [u, Locals.upd] using h1
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
      omega
  have hbr : StepCall prog u (.branch 7 2 3) (.jump 2) u := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u, Locals.upd]
    · simp [Memory.truthy]
  simp [newellFunc]
  exact RunsCall.step hlt (RunsCall.stop hbr (by simp))

theorem newell_j_refines
    (s : State) (k n : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn0 : n ≠ 0) :
    let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
    let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
    let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
    RunsCall prog s (newellFunc.block 2) (.ret none) u3 := by
  dsimp only
  let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
  let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
  let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
  have hc : StepCall prog s (.const 8 (.int IntTy.u32 1)) .normal u1 := StepCall.lift StepF.const
  have hadd : StepCall prog u1 (.bin 9 .add (some IntTy.u32) 3 8) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
    · simpa [u1, Locals.upd] using h3
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hmod : StepCall prog u2 (.bin 10 .mod (some IntTy.u32) 9 1) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
      (vb := .int IntTy.u32 n) (v := .int IntTy.u32 (newellJ k n))
    · simp [u2, u1, Locals.upd]
    · simpa [u2, u1, Locals.upd] using h1
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellJ, hn0]
  have hret : StepCall prog u3 (.ret none) (.ret none) u3 := StepCall.lift StepF.retNone
  simp [newellFunc]
  exact RunsCall.step hc (RunsCall.step hadd (RunsCall.step hmod
    (RunsCall.stop hret (by simp))))


def newellK3 (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((k : Int) * 3)
def newellJ3 (k n : Nat) : Nat := IntTy.wrap IntTy.u32 ((newellJ k n : Int) * 3)

def newellIndicesFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 3 (.int IntTy.u32 0),
      .const 4 (.f64 0),
      .const 5 (.f64 0),
      .const 6 (.f64 0),
      .jump 1
    ],
    #[
      .bin 7 .lt (some IntTy.u32) 3 1,
      .branch 7 2 3
    ],
    #[
      .const 8 (.int IntTy.u32 1),
      .bin 9 .add (some IntTy.u32) 3 8,
      .bin 10 .mod (some IntTy.u32) 9 1,
      .const 11 (.int IntTy.u32 3),
      .bin 12 .mul (some IntTy.u32) 3 11,
      .bin 13 .mul (some IntTy.u32) 10 11
    ],
    #[
      .ret none
    ]
  ]

theorem newell_indices_refines
    (s : State) (k n : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn0 : n ≠ 0) :
    let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
    let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
    let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
    let u4 := { u3 with locals := u3.locals.upd 11 (.int IntTy.u32 3) }
    let u5 := { u4 with locals := u4.locals.upd 12 (.int IntTy.u32 (newellK3 k)) }
    let u6 := { u5 with locals := u5.locals.upd 13 (.int IntTy.u32 (newellJ3 k n)) }
    ∃ sF : State, RunsCall prog s (newellIndicesFunc.block 2) .normal sF ∧
      sF.locals 0 = s.locals 0 ∧
      sF.locals 1 = s.locals 1 ∧
      sF.locals 3 = s.locals 3 ∧
      sF.locals 4 = s.locals 4 ∧
      sF.locals 5 = s.locals 5 ∧
      sF.locals 6 = s.locals 6 ∧
      sF.locals 12 = some (.int IntTy.u32 (newellK3 k)) ∧
      sF.locals 13 = some (.int IntTy.u32 (newellJ3 k n)) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro := by
  dsimp only
  let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
  let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
  let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
  let u4 := { u3 with locals := u3.locals.upd 11 (.int IntTy.u32 3) }
  let u5 := { u4 with locals := u4.locals.upd 12 (.int IntTy.u32 (newellK3 k)) }
  let u6 := { u5 with locals := u5.locals.upd 13 (.int IntTy.u32 (newellJ3 k n)) }
  have hc : StepCall prog s (.const 8 (.int IntTy.u32 1)) .normal u1 := StepCall.lift StepF.const
  have hadd : StepCall prog u1 (.bin 9 .add (some IntTy.u32) 3 8) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
    · simpa [u1, Locals.upd] using h3
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hmod : StepCall prog u2 (.bin 10 .mod (some IntTy.u32) 9 1) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
      (vb := .int IntTy.u32 n) (v := .int IntTy.u32 (newellJ k n))
    · simp [u2, u1, Locals.upd]
    · simpa [u2, u1, Locals.upd] using h1
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellJ, hn0]
  have hc3 : StepCall prog u3 (.const 11 (.int IntTy.u32 3)) .normal u4 :=
    StepCall.lift StepF.const
  have hmulK : StepCall prog u4 (.bin 12 .mul (some IntTy.u32) 3 11) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (newellK3 k))
    · simp [u4, u3, u2, u1, Locals.upd, h3]
    · simp [u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellK3]
  have hmulJ : StepCall prog u5 (.bin 13 .mul (some IntTy.u32) 10 11) .normal u6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (newellJ k n)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (newellJ3 k n))
    · simp [u5, u4, u3, u2, u1, Locals.upd]
    · simp [u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellJ3]
  refine ⟨u6, RunsCall.step hc (RunsCall.step hadd (RunsCall.step hmod
    (RunsCall.step hc3 (RunsCall.step hmulK (RunsCall.step hmulJ RunsCall.nil))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ## Point loads and the pure Newell fold -/

theorem newellJ_eq (k n : Nat) (hk : k < n) (hn0 : n ≠ 0) (hn32 : n < 2 ^ 32) :
    newellJ k n = (k + 1) % n := by
  unfold newellJ
  have hwrap : IntTy.wrap IntTy.u32 ((k : Int) + 1) = k + 1 :=
    wrap_u32_succ k (by omega)
  have hmax : max (IntTy.wrap IntTy.u32 ((k : Int) + 1)) 0 =
      IntTy.wrap IntTy.u32 ((k : Int) + 1) :=
    Nat.max_eq_left (by omega)
  have hr0 : 0 ≤ (k + 1 : Int) % (n : Int) := Int.emod_nonneg _ (by omega)
  have hrn : (k + 1 : Int) % (n : Int) < (n : Int) := Int.emod_lt_of_pos _ (by omega)
  have hrmod : IntTy.wrap IntTy.u32 ((k + 1 : Int) % (n : Int)) =
      ((k + 1 : Int) % (n : Int)).toNat := by
    have h0 : 0 ≤ (k + 1 : Int) % (n : Int) := hr0
    have hlt : (k + 1 : Int) % (n : Int) < (IntTy.u32.modulus : Int) := by
      dsimp [IntTy.modulus, IntTy.u32]; omega
    simp [IntTy.wrap, Int.emod_eq_of_lt h0 hlt]
  calc
    IntTy.wrap IntTy.u32 (max (IntTy.wrap IntTy.u32 ((k : Int) + 1)) 0 % (n : Int)) =
        IntTy.wrap IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1) % (n : Int)) := by
          simp [hmax]
    _ = IntTy.wrap IntTy.u32 ((k + 1 : Int) % (n : Int)) := by
          simp [hwrap]
    _ = ((k + 1 : Int) % (n : Int)).toNat := hrmod
    _ = (k + 1) % n := by
          have hcast : (↑((k + 1) % n) : Int) = (k + 1 : Int) % (n : Int) :=
            Int.natCast_emod (k + 1) n
          exact Int.toNat_of_nonneg (by omega) ▸ congrArg Int.toNat hcast.symm

theorem newellJ_lt (k n : Nat) (hk : k < n) (hn0 : n ≠ 0) (hn32 : n < 2 ^ 32) :
    newellJ k n < n := by
  rw [newellJ_eq k n hk hn0 hn32]
  exact Nat.mod_lt _ (by omega)

theorem newellK3_eq (k : Nat) (hprod : 3 * k < 2 ^ 32) :
    newellK3 k = 3 * k := by
  unfold newellK3
  dsimp [IntTy.wrap]
  have h0 : 0 ≤ (k : Int) * 3 := by omega
  have hlt : (k : Int) * 3 < (IntTy.u32.modulus : Int) := by
    dsimp [IntTy.modulus, IntTy.u32]; omega
  simp [Int.emod_eq_of_lt h0 hlt]
  rw [Int.toNat_mul (by omega) (by omega)]
  simp [Int.toNat_natCast, Nat.mul_comm]

theorem newellJ3_eq (k n : Nat) (hk : k < n) (hn0 : n ≠ 0) (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32) :
    newellJ3 k n = 3 * newellJ k n := by
  unfold newellJ3
  dsimp [IntTy.wrap]
  have hj : newellJ k n < n := newellJ_lt k n hk hn0 hn32
  have h0 : 0 ≤ (newellJ k n : Int) * 3 := by omega
  have hlt : (newellJ k n : Int) * 3 < (IntTy.u32.modulus : Int) := by
    dsimp [IntTy.modulus, IntTy.u32]; omega
  simp [Int.emod_eq_of_lt h0 hlt]
  rw [Int.toNat_mul (by omega) (by omega)]
  simp [Int.toNat_natCast, Nat.mul_comm]

def newellIndexBody : List Instr :=
  [.const 8 (.int IntTy.u32 1),
   .bin 9 .add (some IntTy.u32) 3 8,
   .bin 10 .mod (some IntTy.u32) 9 1,
   .const 11 (.int IntTy.u32 3),
   .bin 12 .mul (some IntTy.u32) 3 11,
   .bin 13 .mul (some IntTy.u32) 10 11]

theorem newell_index_body_eq : newellIndicesFunc.block 2 = newellIndexBody := rfl

/-- Load and convert one XYZ triple.  The same temporary holds each f32;
    the three f64 destinations retain the converted coordinates. -/
theorem newell_load_triple
    (s : State) (base idx ptr tmp dx dy dz : Reg) (pb po i : Nat) (P : Block)
    (hbase : s.locals base = some (.ptr pb po))
    (hidx : s.locals idx = some (.int IntTy.u32 i))
    (hP : s.mem pb = some P)
    (hlen : po + i * 4 + 12 ≤ P.length)
    (hpt : ptr ≠ tmp) (hpd : ptr ≠ dx) (hpy : ptr ≠ dy) (hpz : ptr ≠ dz)
    (htd : tmp ≠ dx) (hty : tmp ≠ dy) (htz : tmp ≠ dz)
    (hxy : dx ≠ dy) (hxz : dx ≠ dz) (hyz : dy ≠ dz) :
    ∃ sF : State, RunsCall prog s
      [.index ptr base idx 4,
       .load tmp .f32 ptr, .fcast dx .f64 tmp,
       .field tmp ptr 4,
       .load tmp .f32 tmp, .fcast dy .f64 tmp,
       .field tmp ptr 8,
       .load tmp .f32 tmp, .fcast dz .f64 tmp]
      .normal sF ∧
      sF.locals dx = some (.f64 (pf64 P po (i * 4))) ∧
      sF.locals dy = some (.f64 (pf64 P po (i * 4 + 4))) ∧
      sF.locals dz = some (.f64 (pf64 P po (i * 4 + 8))) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro ∧
      (∀ r, r ≠ ptr → r ≠ tmp → r ≠ dx → r ≠ dy → r ≠ dz →
        sF.locals r = s.locals r) := by
  let u1 : State := { s with locals := s.locals.upd ptr (.ptr pb (po + i * 4)) }
  let u2 : State := { u1 with locals := u1.locals.upd tmp (.f32 (pf32 P po (i * 4))) }
  let u3 : State := { u2 with locals := u2.locals.upd dx (.f64 (pf64 P po (i * 4))) }
  let u4 : State := { u3 with locals := u3.locals.upd tmp (.ptr pb (po + i * 4 + 4)) }
  let u5 : State := { u4 with locals := u4.locals.upd tmp (.f32 (pf32 P po (i * 4 + 4))) }
  let u6 : State := { u5 with locals := u5.locals.upd dy (.f64 (pf64 P po (i * 4 + 4))) }
  let u7 : State := { u6 with locals := u6.locals.upd tmp (.ptr pb (po + i * 4 + 8)) }
  let u8 : State := { u7 with locals := u7.locals.upd tmp (.f32 (pf32 P po (i * 4 + 8))) }
  let u9 : State := { u8 with locals := u8.locals.upd dz (.f64 (pf64 P po (i * 4 + 8))) }
  have htp : tmp ≠ ptr := Ne.symm hpt
  have hdp : dx ≠ ptr := Ne.symm hpd
  have hyp : dy ≠ ptr := Ne.symm hpy
  have hzp : dz ≠ ptr := Ne.symm hpz
  have hdt : dx ≠ tmp := Ne.symm htd
  have hyt : dy ≠ tmp := Ne.symm hty
  have hzt : dz ≠ tmp := Ne.symm htz
  have hyx : dy ≠ dx := Ne.symm hxy
  have hzx : dz ≠ dx := Ne.symm hxz
  have hzy : dz ≠ dy := Ne.symm hyz
  have hbm : po + i * 4 ≤ P.length := by omega
  have hb0 : po + i * 4 + 4 ≤ P.length := by omega
  have hb4 : po + i * 4 + 8 ≤ P.length := by omega
  have hb8 : po + i * 4 + 12 ≤ P.length := hlen
  have hb0r : po + (i * 4 + 4) ≤ P.length := by omega
  have hb4r : po + (i * 4 + 8) ≤ P.length := by omega
  have hb8r : po + (i * 4 + 12) ≤ P.length := by omega
  have hi : StepCall prog s (.index ptr base idx 4) .normal u1 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := i)
      (p' := .ptr pb (po + i * 4))
    · simpa [u1, Locals.upd] using hbase
    · simpa [u1, Locals.upd] using hidx
    · simp [u1, Memory.ptrAddN, hP, Nat.add_zero, hbm]
  have hl0 : StepCall prog u1 (.load tmp .f32 ptr) .normal u2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + i * 4)) (v := .f32 (pf32 P po (i * 4)))
    · simp [u2, u1, Locals.upd, hpt]
    · simp [Memory.load, readBytes, pf32, u1, hP, hb0]
  have hc0 : StepCall prog u2 (.fcast dx .f64 tmp) .normal u3 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (i * 4))) (v := .f64 (pf64 P po (i * 4)))
    · simp [u3, u2, u1, Locals.upd, hpt, htd]
    · simp [Memory.evalFCast, pf64]
  have hf1 : StepCall prog u3 (.field tmp ptr 4) .normal u4 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb (po + i * 4))
      (p' := .ptr pb (po + i * 4 + 4))
    · simp [u4, u3, u2, u1, Locals.upd, hpt, htp, hpd, hdp, htd, hdt]
    · simp [u4, u3, u2, u1, Memory.ptrAddN, hP, Nat.add_assoc, hb0r]
  have hl1 : StepCall prog u4 (.load tmp .f32 tmp) .normal u5 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + i * 4 + 4))
      (v := .f32 (pf32 P po (i * 4 + 4)))
    · simp [u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, u4, u3, u2, u1, hP, Nat.add_assoc, hb4r]
  have hc1 : StepCall prog u5 (.fcast dy .f64 tmp) .normal u6 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (i * 4 + 4)))
      (v := .f64 (pf64 P po (i * 4 + 4)))
    · simp [u6, u5, u4, u3, u2, u1, Locals.upd, hpt, htp, hpd, hdp,
        hpy, hyp, htd, hdt, hty, hyt]
    · simp [Memory.evalFCast, pf64]
  have hf2 : StepCall prog u6 (.field tmp ptr 8) .normal u7 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb (po + i * 4))
      (p' := .ptr pb (po + i * 4 + 8))
    · simp [u7, u6, u5, u4, u3, u2, u1, Locals.upd, hpt, htp, hpd, hdp,
        hpy, hyp, hpz, hzp, htd, hdt, hty, hyt]
    · simp [u7, u6, u5, u4, u3, u2, u1, Memory.ptrAddN, hP, Nat.add_assoc]
      exact hb4r
  have hl2 : StepCall prog u7 (.load tmp .f32 tmp) .normal u8 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + i * 4 + 8))
      (v := .f32 (pf32 P po (i * 4 + 8)))
    · simp [u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, u7, u6, u5, u4, u3, u2, u1, hP, Nat.add_assoc, hb8r]
  have hc2 : StepCall prog u8 (.fcast dz .f64 tmp) .normal u9 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (i * 4 + 8)))
      (v := .f64 (pf64 P po (i * 4 + 8)))
    · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd, hpt, htp, hpd, hdp,
        hpy, hyp, hpz, hzp, htd, hdt, hty, hyt, htz, hzt]
    · simp [Memory.evalFCast, pf64]
  have hrun : RunsCall prog s
      [.index ptr base idx 4,
       .load tmp .f32 ptr, .fcast dx .f64 tmp,
       .field tmp ptr 4,
       .load tmp .f32 tmp, .fcast dy .f64 tmp,
       .field tmp ptr 8,
       .load tmp .f32 tmp, .fcast dz .f64 tmp]
      .normal u9 :=
    RunsCall.step hi <|
    RunsCall.step hl0 <|
    RunsCall.step hc0 <|
    RunsCall.step hf1 <|
    RunsCall.step hl1 <|
    RunsCall.step hc1 <|
    RunsCall.step hf2 <|
    RunsCall.step hl2 <|
    RunsCall.step hc2 RunsCall.nil
  refine ⟨u9, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd,
      hpt, htp, hpd, hdp, hpy, hyp, hpz, hzp, htd, hdt, hty, hyt, htz, hzt,
      hxy, hyx, hxz, hzx, hyz, hzy]
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd,
      hpt, htp, hpd, hdp, hpy, hyp, hpz, hzp, htd, hdt, hty, hyt, htz, hzt,
      hxy, hyx, hxz, hzx, hyz, hzy]
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd,
      hpt, htp, hpd, hdp, hpy, hyp, hpz, hzp, htd, hdt, hty, hyt, htz, hzt,
      hxy, hyx, hxz, hzx, hyz, hzy]
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1]
  · simp [u9, u8, u7, u6, u5, u4, u3, u2, u1]
  · intro r hrp hrt hrx hry hrz
    simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd,
      hrp, hrt, hrx, hry, hrz]

def newellLoadA : List Instr :=
  [.index 14 0 12 4,
   .load 15 .f32 14, .fcast 16 .f64 15,
   .field 15 14 4,
   .load 15 .f32 15, .fcast 17 .f64 15,
   .field 15 14 8,
   .load 15 .f32 15, .fcast 18 .f64 15]

def newellLoadB : List Instr :=
  [.index 19 0 13 4,
   .load 20 .f32 19, .fcast 21 .f64 20,
   .field 20 19 4,
   .load 20 .f32 20, .fcast 22 .f64 20,
   .field 20 19 8,
   .load 20 .f32 20, .fcast 23 .f64 20]

theorem newell_loads_refines
    (s : State) (pb po ak aj : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 ak))
    (h13 : s.locals 13 = some (.int IntTy.u32 aj))
    (hP : s.mem pb = some P)
    (ha : po + ak * 4 + 12 ≤ P.length)
    (hb : po + aj * 4 + 12 ≤ P.length) :
    ∃ sF, RunsCall prog s (newellLoadA ++ newellLoadB) .normal sF ∧
      sF.locals 16 = some (.f64 (pf64 P po (ak * 4))) ∧
      sF.locals 17 = some (.f64 (pf64 P po (ak * 4 + 4))) ∧
      sF.locals 18 = some (.f64 (pf64 P po (ak * 4 + 8))) ∧
      sF.locals 21 = some (.f64 (pf64 P po (aj * 4))) ∧
      sF.locals 22 = some (.f64 (pf64 P po (aj * 4 + 4))) ∧
      sF.locals 23 = some (.f64 (pf64 P po (aj * 4 + 8))) ∧
      sF.locals 0 = s.locals 0 ∧
      sF.locals 1 = s.locals 1 ∧
      sF.locals 3 = s.locals 3 ∧
      sF.locals 4 = s.locals 4 ∧
      sF.locals 5 = s.locals 5 ∧
      sF.locals 6 = s.locals 6 ∧
      sF.ro = s.ro ∧
      sF.mem = s.mem := by
  obtain ⟨s1, h1, hx, hy, hz, hm1, hro1, hframe1⟩ :=
    newell_load_triple s 0 12 14 15 16 17 18 pb po ak P h0 h12 hP ha
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h0' : s1.locals 0 = some (.ptr pb po) := by
    rw [hframe1 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h0
  have h13' : s1.locals 13 = some (.int IntTy.u32 aj) := by
    rw [hframe1 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h13
  have hP' : s1.mem pb = some P := by rw [hm1]; exact hP
  obtain ⟨s2, h2, hbx, hby, hbz, hm2, hro2, hframe2⟩ :=
    newell_load_triple s1 0 13 19 20 21 22 23 pb po aj P h0' h13' hP' hb
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨s2, RunsCall.append_normal h1 h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hframe2 16 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hx
  · rw [hframe2 17 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hy
  · rw [hframe2 18 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hz
  · exact hbx
  · exact hby
  · exact hbz
  · exact (hframe2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hframe1 0 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (hframe2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hframe1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (hframe2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hframe1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (hframe2 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hframe1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (hframe2 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hframe1 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (hframe2 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hframe1 6 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact ⟨hro2.trans hro1, hm2.trans hm1⟩

/-- Bit-exact double arithmetic used by the Newell specification. -/
def nwAdd (a b : Nat) : Nat := Memory.f64Bits (Float.add (Memory.f64Of a) (Memory.f64Of b))
def nwSub (a b : Nat) : Nat := Memory.f64Bits (Float.sub (Memory.f64Of a) (Memory.f64Of b))
def nwMul (a b : Nat) : Nat := Memory.f64Bits (Float.mul (Memory.f64Of a) (Memory.f64Of b))

def newellContributionX (P : Block) (po k n : Nat) : Nat :=
  nwMul (nwSub (pf64 P po (newellK3 k * 4 + 4)) (pf64 P po (newellJ3 k n * 4 + 4)))
    (nwAdd (pf64 P po (newellK3 k * 4 + 8)) (pf64 P po (newellJ3 k n * 4 + 8)))
def newellContributionY (P : Block) (po k n : Nat) : Nat :=
  nwMul (nwSub (pf64 P po (newellK3 k * 4 + 8)) (pf64 P po (newellJ3 k n * 4 + 8)))
    (nwAdd (pf64 P po (newellK3 k * 4)) (pf64 P po (newellJ3 k n * 4)))
def newellContributionZ (P : Block) (po k n : Nat) : Nat :=
  nwMul (nwSub (pf64 P po (newellK3 k * 4)) (pf64 P po (newellJ3 k n * 4)))
    (nwAdd (pf64 P po (newellK3 k * 4 + 4)) (pf64 P po (newellJ3 k n * 4 + 4)))

def newellFoldX (P : Block) (po n : Nat) : Nat → Nat → Nat
  | 0, nx => nx
  | k + 1, nx => nwAdd (newellFoldX P po n k nx) (newellContributionX P po k n)
def newellFoldY (P : Block) (po n : Nat) : Nat → Nat → Nat
  | 0, ny => ny
  | k + 1, ny => nwAdd (newellFoldY P po n k ny) (newellContributionY P po k n)
def newellFoldZ (P : Block) (po n : Nat) : Nat → Nat → Nat
  | 0, nz => nz
  | k + 1, nz => nwAdd (newellFoldZ P po n k nz) (newellContributionZ P po k n)

/-! ## Newell arithmetic -/

theorem nw_add_step {s : State} {dst a b : Reg} {x y : Nat}
    (ha : s.locals a = some (.f64 x)) (hb : s.locals b = some (.f64 y)) :
    StepCall prog s (.fbin dst .add .f64 a b) .normal
      { s with locals := s.locals.upd dst (.f64 (nwAdd x y)) } := by
  apply StepCall.lift
  apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .f64 (nwAdd x y))
  · exact ha
  · exact hb
  · simp [Memory.evalFBin, nwAdd]

theorem nw_sub_step {s : State} {dst a b : Reg} {x y : Nat}
    (ha : s.locals a = some (.f64 x)) (hb : s.locals b = some (.f64 y)) :
    StepCall prog s (.fbin dst .sub .f64 a b) .normal
      { s with locals := s.locals.upd dst (.f64 (nwSub x y)) } := by
  apply StepCall.lift
  apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .f64 (nwSub x y))
  · exact ha
  · exact hb
  · simp [Memory.evalFBin, nwSub]

theorem nw_mul_step {s : State} {dst a b : Reg} {x y : Nat}
    (ha : s.locals a = some (.f64 x)) (hb : s.locals b = some (.f64 y)) :
    StepCall prog s (.fbin dst .mul .f64 a b) .normal
      { s with locals := s.locals.upd dst (.f64 (nwMul x y)) } := by
  apply StepCall.lift
  apply StepF.fbin (va := .f64 x) (vb := .f64 y) (v := .f64 (nwMul x y))
  · exact ha
  · exact hb
  · simp [Memory.evalFBin, nwMul]

def newellArith : List Instr :=
  [.fbin 24 .sub .f64 17 22,
   .fbin 25 .add .f64 18 23,
   .fbin 26 .mul .f64 24 25,
   .fbin 4 .add .f64 4 26,
   .fbin 28 .sub .f64 18 23,
   .fbin 29 .add .f64 16 21,
   .fbin 30 .mul .f64 28 29,
   .fbin 5 .add .f64 5 30,
   .fbin 32 .sub .f64 16 21,
   .fbin 33 .add .f64 17 22,
   .fbin 34 .mul .f64 32 33,
   .fbin 6 .add .f64 6 34]

theorem newell_arithmetic_refines
    (s : State) (P : Block) (po ak aj nx ny nz : Nat)
    (h4 : s.locals 4 = some (.f64 nx))
    (h5 : s.locals 5 = some (.f64 ny))
    (h6 : s.locals 6 = some (.f64 nz))
    (h16 : s.locals 16 = some (.f64 (pf64 P po (ak * 4))))
    (h17 : s.locals 17 = some (.f64 (pf64 P po (ak * 4 + 4))))
    (h18 : s.locals 18 = some (.f64 (pf64 P po (ak * 4 + 8))))
    (h21 : s.locals 21 = some (.f64 (pf64 P po (aj * 4))))
    (h22 : s.locals 22 = some (.f64 (pf64 P po (aj * 4 + 4))))
    (h23 : s.locals 23 = some (.f64 (pf64 P po (aj * 4 + 8)))) :
    let vx := nwMul (nwSub (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))
      (nwAdd (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))
    let vy := nwMul (nwSub (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))
      (nwAdd (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))
    let vz := nwMul (nwSub (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))
      (nwAdd (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))
    ∃ sF : State, RunsCall prog s newellArith .normal sF ∧
      sF.locals 4 = some (.f64 (nwAdd nx vx)) ∧
      sF.locals 5 = some (.f64 (nwAdd ny vy)) ∧
      sF.locals 6 = some (.f64 (nwAdd nz vz)) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro ∧
      (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
        r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 32 → r ≠ 33 → r ≠ 34 →
        sF.locals r = s.locals r) := by
  dsimp only
  let vx := nwMul (nwSub (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))
    (nwAdd (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))
  let vy := nwMul (nwSub (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))
    (nwAdd (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))
  let vz := nwMul (nwSub (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))
    (nwAdd (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))
  let a1 : State := { s with locals := s.locals.upd 24 (.f64 (nwSub (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))) }
  let a2 : State := { a1 with locals := a1.locals.upd 25 (.f64 (nwAdd (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))) }
  let a3 : State := { a2 with locals := a2.locals.upd 26 (.f64 vx) }
  let a4 : State := { a3 with locals := a3.locals.upd 4 (.f64 (nwAdd nx vx)) }
  let a5 : State := { a4 with locals := a4.locals.upd 28 (.f64 (nwSub (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))) }
  let a6 : State := { a5 with locals := a5.locals.upd 29 (.f64 (nwAdd (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))) }
  let a7 : State := { a6 with locals := a6.locals.upd 30 (.f64 vy) }
  let a8 : State := { a7 with locals := a7.locals.upd 5 (.f64 (nwAdd ny vy)) }
  let a9 : State := { a8 with locals := a8.locals.upd 32 (.f64 (nwSub (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))) }
  let a10 : State := { a9 with locals := a9.locals.upd 33 (.f64 (nwAdd (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))) }
  let a11 : State := { a10 with locals := a10.locals.upd 34 (.f64 vz) }
  let a12 : State := { a11 with locals := a11.locals.upd 6 (.f64 (nwAdd nz vz)) }
  have hs1 : StepCall prog s (.fbin 24 .sub .f64 17 22) .normal a1 := by
    apply nw_sub_step <;> simp [a1, Locals.upd, h17, h22]
  have hs2 : StepCall prog a1 (.fbin 25 .add .f64 18 23) .normal a2 := by
    apply nw_add_step <;> simp [a2, a1, Locals.upd, h18, h23]
  have hs3 : StepCall prog a2 (.fbin 26 .mul .f64 24 25) .normal a3 := by
    apply nw_mul_step
    · simp [a3, a2, a1, Locals.upd]
    · simp [a3, a2, a1, Locals.upd]
  have hs4 : StepCall prog a3 (.fbin 4 .add .f64 4 26) .normal a4 := by
    apply nw_add_step
    · simp [a4, a3, a2, a1, Locals.upd, h4]
    · simp [a4, a3, a2, a1, Locals.upd]
  have hs5 : StepCall prog a4 (.fbin 28 .sub .f64 18 23) .normal a5 := by
    apply nw_sub_step <;> simp [a5, a4, a3, a2, a1, Locals.upd, h18, h23]
  have hs6 : StepCall prog a5 (.fbin 29 .add .f64 16 21) .normal a6 := by
    apply nw_add_step <;> simp [a6, a5, a4, a3, a2, a1, Locals.upd, h16, h21]
  have hs7 : StepCall prog a6 (.fbin 30 .mul .f64 28 29) .normal a7 := by
    apply nw_mul_step
    · simp [a7, a6, a5, a4, a3, a2, a1, Locals.upd]
    · simp [a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs8 : StepCall prog a7 (.fbin 5 .add .f64 5 30) .normal a8 := by
    apply nw_add_step
    · simp [a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h5]
    · simp [a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs9 : StepCall prog a8 (.fbin 32 .sub .f64 16 21) .normal a9 := by
    apply nw_sub_step <;> simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h16, h21]
  have hs10 : StepCall prog a9 (.fbin 33 .add .f64 17 22) .normal a10 := by
    apply nw_add_step <;> simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h17, h22]
  have hs11 : StepCall prog a10 (.fbin 34 .mul .f64 32 33) .normal a11 := by
    apply nw_mul_step
    · simp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
    · simp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs12 : StepCall prog a11 (.fbin 6 .add .f64 6 34) .normal a12 := by
    apply nw_add_step
    · simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h6]
    · simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hrun : RunsCall prog s newellArith .normal a12 := by
    unfold newellArith
    exact RunsCall.step hs1 <| RunsCall.step hs2 <| RunsCall.step hs3 <|
      RunsCall.step hs4 <| RunsCall.step hs5 <| RunsCall.step hs6 <|
      RunsCall.step hs7 <| RunsCall.step hs8 <| RunsCall.step hs9 <|
      RunsCall.step hs10 <| RunsCall.step hs11 <| RunsCall.step hs12 RunsCall.nil
  refine ⟨a12, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, vx, Locals.upd]
  · simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, vy, Locals.upd]
  · simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, vz, Locals.upd]
  · simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
  · simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
  · intro r h4r h5r h6r h24 h25 h26 h28 h29 h30 h32 h33 h34
    simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd,
      h4r, h5r, h6r, h24, h25, h26, h28, h29, h30, h32, h33, h34]

/-! ## Newell loop runner -/

def newellInitList : List Instr :=
  [.const 3 (.int IntTy.u32 0),
   .const 4 (.f64 0),
   .const 5 (.f64 0),
   .const 6 (.f64 0),
   .jump 1]

def newellTestList : List Instr :=
  [.bin 7 .lt (some IntTy.u32) 3 1, .branch 7 2 3]

def newellTail : List Instr :=
  [.const 45 (.int IntTy.u32 1),
   .bin 3 .add (some IntTy.u32) 3 45,
   .jump 1]

def newellBody : List Instr :=
  newellIndexBody ++ newellLoadA ++ newellLoadB ++ newellArith ++ newellTail

def newellLoopFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    newellInitList.toArray,
    newellTestList.toArray,
    newellBody.toArray,
    #[.ret none]
  ]

theorem newellInitList_eq : newellLoopFunc.block 0 = newellInitList := rfl
theorem newellTestList_eq : newellLoopFunc.block 1 = newellTestList := rfl
theorem newellBody_eq : newellLoopFunc.block 2 = newellBody := rfl
theorem newellExitList_eq : newellLoopFunc.block 3 = [.ret none] := rfl

theorem newell_tail_refines
    (s : State) (k : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (hro : s.ro = false) :
    ∃ sF : State, RunsCall prog s newellTail (.jump 1) sF ∧
      sF.locals 3 = some (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro ∧
      (∀ r, r ≠ 3 → r ≠ 45 → sF.locals r = s.locals r) := by
  let s1 : State := { s with locals := s.locals.upd 45 (.int IntTy.u32 1) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
  have hc : StepCall prog s (.const 45 (.int IntTy.u32 1)) .normal s1 :=
    StepCall.lift StepF.const
  have hadd : StepCall prog s1 (.bin 3 .add (some IntTy.u32) 3 45) .normal s2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
    · simpa [s1, Locals.upd] using h3
    · simp [s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hret : StepCall prog s2 (.jump 1) (.jump 1) s2 :=
    StepCall.lift (StepF.jump (target := 1))
  refine ⟨s2, RunsCall.step hc (RunsCall.step hadd (RunsCall.stop hret (by simp))), ?_, ?_, ?_, ?_⟩
  · simp [s2, s1, Locals.upd]
  · simp [s2, s1]
  · simp [s2, s1]
  · intro r hr3 hr45
    simp [s2, s1, Locals.upd, hr3, hr45]

abbrev nwTestState (s : State) : State := { s with locals := s.locals.upd 7 (.int IntTy.i32 1) }

inductive NewellLoop (P : Block) (pb po n : Nat) :
    Nat → Nat → Nat → Nat → State → Prop where
  | done {k nx ny nz s}
      (h1 : s.locals 1 = some (.int IntTy.u32 n))
      (h3 : s.locals 3 = some (.int IntTy.u32 k))
      (h4 : s.locals 4 = some (.f64 nx))
      (h5 : s.locals 5 = some (.f64 ny))
      (h6 : s.locals 6 = some (.f64 nz))
      (hk : k = n)
      (hinvx : nx = newellFoldX P po n k 0)
      (hinvy : ny = newellFoldY P po n k 0)
      (hinvz : nz = newellFoldZ P po n k 0) :
      NewellLoop P pb po n k nx ny nz s
  | step {k nx ny nz s sB}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h1 : s.locals 1 = some (.int IntTy.u32 n))
      (h3 : s.locals 3 = some (.int IntTy.u32 k))
      (h4 : s.locals 4 = some (.f64 nx))
      (h5 : s.locals 5 = some (.f64 ny))
      (h6 : s.locals 6 = some (.f64 nz))
      (hP : s.mem pb = some P)
      (hlen : po + 12 * n ≤ P.length)
      (hprod : 3 * n < 2 ^ 32)
      (hro : s.ro = false)
      (hk : k < n)
      (hinvx : nx = newellFoldX P po n k 0)
      (hinvy : ny = newellFoldY P po n k 0)
      (hinvz : nz = newellFoldZ P po n k 0)
      (hsB0 : sB.locals 0 = some (.ptr pb po))
      (hsB1 : sB.locals 1 = some (.int IntTy.u32 n))
      (hsB3 : sB.locals 3 = some (.int IntTy.u32 (k + 1)))
      (hsB4 : sB.locals 4 = some (.f64 (nwAdd nx (newellContributionX P po k n))))
      (hsB5 : sB.locals 5 = some (.f64 (nwAdd ny (newellContributionY P po k n))))
      (hsB6 : sB.locals 6 = some (.f64 (nwAdd nz (newellContributionZ P po k n))))
      (hsBmem : sB.mem = s.mem)
      (hsBro : sB.ro = false)
      (hrunBody : RunsCall prog (nwTestState s) newellBody (.jump 1) sB)
      (next : NewellLoop P pb po n (k + 1)
        (nwAdd nx (newellContributionX P po k n))
        (nwAdd ny (newellContributionY P po k n))
        (nwAdd nz (newellContributionZ P po k n)) sB) :
      NewellLoop P pb po n k nx ny nz s

theorem newell_loop_sound {P : Block} {pb po n k nx ny nz : Nat} {s : State}
    (h : NewellLoop P pb po n k nx ny nz s) :
    ∃ sF : State, BlockRunsCall prog s newellLoopFunc 1 (.ret none) sF ∧
      sF.locals 4 = some (.f64 (newellFoldX P po n n 0)) ∧
      sF.locals 5 = some (.f64 (newellFoldY P po n n 0)) ∧
      sF.locals 6 = some (.f64 (newellFoldZ P po n n 0)) ∧
      sF.mem = s.mem := by
  induction h with
  | @done k nx ny nz s h1 h3 h4 h5 h6 hk hinvx hinvy hinvz =>
      let u1 : State := { s with locals := s.locals.upd 7 (.int IntTy.i32 0) }
      have hlt : StepCall prog s (.bin 7 .lt (some IntTy.u32) 3 1) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 0)
        · simpa [u1, Locals.upd] using h3
        · simpa [u1, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
          omega
      have hbr : StepCall prog u1 (.branch 7 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have hret : StepCall prog u1 (.ret none) (.ret none) u1 :=
        StepCall.lift StepF.retNone
      have hrun1 : RunsCall prog s newellTestList (.jump 3) u1 := by
        unfold newellTestList
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hrun1b : RunsCall prog s (newellLoopFunc.block 1) (.jump 3) u1 := by
        rw [newellTestList_eq]; exact hrun1
      have hrun3 : RunsCall prog u1 [.ret none] (.ret none) u1 := by
        exact RunsCall.stop hret (by simp)
      refine ⟨u1, BlockRunsCall.jump (s := s) (l := 1) (l' := 3) (s' := u1)
        hrun1b
        (BlockRunsCall.ret (s := u1) (l := 3)
          (by simpa [newellExitList_eq.symm] using hrun3)), ?_, ?_, ?_, ?_⟩
      · simpa [u1, Locals.upd, h4, hk, hinvx] using rfl
      · simpa [u1, Locals.upd, h5, hk, hinvy] using rfl
      · simpa [u1, Locals.upd, h6, hk, hinvz] using rfl
      · simp [u1]
  | @step k nx ny nz s sB h0 h1 h3 h4 h5 h6 hP hlen hprod hro hk
      hinvx hinvy hinvz hsB0 hsB1 hsB3 hsB4 hsB5 hsB6 hsBmem hsBro hrunBody next ih =>
      obtain ⟨sF, hF, hloc4, hloc5, hloc6, hmem⟩ := ih
      let uA : State := nwTestState s
      have hlt : StepCall prog s (.bin 7 .lt (some IntTy.u32) 3 1) .normal uA := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 1)
        · simpa [uA, nwTestState, Locals.upd] using h3
        · simpa [uA, nwTestState, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
          omega
      have hbr : StepCall prog uA (.branch 7 2 3) (.jump 2) uA := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [uA, nwTestState, Locals.upd]
        · simp [Memory.truthy]
      have hrun1 : RunsCall prog s newellTestList (.jump 2) uA := by
        unfold newellTestList
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hrun1b : RunsCall prog s (newellLoopFunc.block 1) (.jump 2) uA := by
        rw [newellTestList_eq]; exact hrun1
      have hrunBodyb : RunsCall prog uA (newellLoopFunc.block 2) (.jump 1) sB := by
        rw [newellBody_eq]; exact hrunBody
      refine ⟨sF, BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := uA)
        hrun1b
        (BlockRunsCall.jump (s := uA) (l := 2) (l' := 1) (s' := sB)
          hrunBodyb
          hF), hloc4, hloc5, hloc6, ?_⟩
      simpa [hsBmem] using hmem

theorem newell_loop_build (m : Nat) :
    ∀ (k n : Nat) (s : State) (pb po : Nat) (P : Block),
      n - k = m →
      n < 2 ^ 32 →
      3 * n < 2 ^ 32 →
      s.locals 0 = some (.ptr pb po) →
      s.locals 1 = some (.int IntTy.u32 n) →
      s.locals 3 = some (.int IntTy.u32 k) →
      s.locals 4 = some (.f64 (newellFoldX P po n k 0)) →
      s.locals 5 = some (.f64 (newellFoldY P po n k 0)) →
      s.locals 6 = some (.f64 (newellFoldZ P po n k 0)) →
      s.mem pb = some P →
      po + 12 * n ≤ P.length →
      k ≤ n →
      s.ro = false →
      NewellLoop P pb po n k (newellFoldX P po n k 0)
        (newellFoldY P po n k 0) (newellFoldZ P po n k 0) s := by
  induction m with
  | zero =>
      intro k n s pb po P hm hn32 hprod h0 h1 h3 h4 h5 h6 hP hlen hk hro
      have hk0 : k = n := by omega
      exact NewellLoop.done h1 h3 h4 h5 h6 hk0 rfl rfl rfl
  | succ m ih =>
      intro k n s pb po P hm hn32 hprod h0 h1 h3 h4 h5 h6 hP hlen hk hro
      by_cases hklt : k < n
      · let ak : Nat := newellK3 k
        let aj : Nat := newellJ3 k n
        let uA : State := nwTestState s
        have h3u : uA.locals 3 = some (.int IntTy.u32 k) := by
          simp [uA, nwTestState, Locals.upd, h3]
        have h1u : uA.locals 1 = some (.int IntTy.u32 n) := by
          simp [uA, nwTestState, Locals.upd, h1]
        have h0u : uA.locals 0 = some (.ptr pb po) := by
          simp [uA, nwTestState, Locals.upd, h0]
        have hn0 : n ≠ 0 := by omega
        have hIdxProp := newell_indices_refines uA k n h3u h1u hn0
        have ⟨sIdx, hIdx⟩ := hIdxProp
        have hrunIdx : RunsCall prog uA (newellIndicesFunc.block 2) (.normal) sIdx := hIdx.1
        have h0raw : sIdx.locals 0 = uA.locals 0 := hIdx.2.1
        have h1raw : sIdx.locals 1 = uA.locals 1 := hIdx.2.2.1
        have h3raw : sIdx.locals 3 = uA.locals 3 := hIdx.2.2.2.1
        have h4rawIdx : sIdx.locals 4 = uA.locals 4 := hIdx.2.2.2.2.1
        have h5rawIdx : sIdx.locals 5 = uA.locals 5 := hIdx.2.2.2.2.2.1
        have h6rawIdx : sIdx.locals 6 = uA.locals 6 := hIdx.2.2.2.2.2.2.1
        have h12raw : sIdx.locals 12 = some (.int IntTy.u32 (newellK3 k)) := hIdx.2.2.2.2.2.2.2.1
        have h13raw : sIdx.locals 13 = some (.int IntTy.u32 (newellJ3 k n)) := hIdx.2.2.2.2.2.2.2.2.1
        have hmemIdx : sIdx.mem = uA.mem := hIdx.2.2.2.2.2.2.2.2.2.1
        have hroIdx : sIdx.ro = uA.ro := hIdx.2.2.2.2.2.2.2.2.2.2
        have h0Idx : sIdx.locals 0 = some (.ptr pb po) := by
          rw [h0raw]; exact h0u
        have h3Idx : sIdx.locals 3 = some (.int IntTy.u32 k) := by
          rw [h3raw]; exact h3u
        have h4Idx : sIdx.locals 4 = some (.f64 (newellFoldX P po n k 0)) := by
          rw [h4rawIdx]; exact h4
        have h5Idx : sIdx.locals 5 = some (.f64 (newellFoldY P po n k 0)) := by
          rw [h5rawIdx]; exact h5
        have h6Idx : sIdx.locals 6 = some (.f64 (newellFoldZ P po n k 0)) := by
          rw [h6rawIdx]; exact h6
        have h1Idx : sIdx.locals 1 = some (.int IntTy.u32 n) := by
          rw [h1raw]; exact h1u
        have hPIdx : sIdx.mem pb = some P := by
          rw [hmemIdx]; exact hP
        have h12Idx : sIdx.locals 12 = some (.int IntTy.u32 ak) := by
          simpa [ak] using h12raw
        have h13Idx : sIdx.locals 13 = some (.int IntTy.u32 aj) := by
          simpa [aj] using h13raw
        have hkprod : 3 * k < 2 ^ 32 := by
          have h1 : 3 * k < 3 * n := by omega
          exact Nat.lt_trans h1 hprod
        have hjprod : 3 * newellJ k n < 2 ^ 32 := by
          have hj : newellJ k n < n := newellJ_lt k n hklt hn0 hn32
          omega
        have hak : newellK3 k = 3 * k := newellK3_eq k hkprod
        have haj : newellJ3 k n = 3 * newellJ k n := newellJ3_eq k n hklt hn0 hn32 hprod
        have ha : po + ak * 4 + 12 ≤ P.length := by
          dsimp [ak]; rw [hak]; omega
        have hb : po + aj * 4 + 12 ≤ P.length := by
          dsimp [aj]; rw [haj]
          have hj : newellJ k n < n := newellJ_lt k n hklt hn0 hn32
          omega
        have hLoadProp := newell_loads_refines sIdx pb po ak aj P h0Idx h12Idx h13Idx hPIdx ha hb
        have ⟨sL, hLoad⟩ := hLoadProp
        have hrunLoad : RunsCall prog sIdx (newellLoadA ++ newellLoadB) .normal sL := hLoad.1
        have h16raw : sL.locals 16 = some (.f64 (pf64 P po (ak * 4))) := hLoad.2.1
        have h17raw : sL.locals 17 = some (.f64 (pf64 P po (ak * 4 + 4))) := hLoad.2.2.1
        have h18raw : sL.locals 18 = some (.f64 (pf64 P po (ak * 4 + 8))) := hLoad.2.2.2.1
        have h21raw : sL.locals 21 = some (.f64 (pf64 P po (aj * 4))) := hLoad.2.2.2.2.1
        have h22raw : sL.locals 22 = some (.f64 (pf64 P po (aj * 4 + 4))) := hLoad.2.2.2.2.2.1
        have h23raw : sL.locals 23 = some (.f64 (pf64 P po (aj * 4 + 8))) := hLoad.2.2.2.2.2.2.1
        have h0rawL : sL.locals 0 = sIdx.locals 0 := hLoad.2.2.2.2.2.2.2.1
        have h1rawL : sL.locals 1 = sIdx.locals 1 := hLoad.2.2.2.2.2.2.2.2.1
        have h3rawL : sL.locals 3 = sIdx.locals 3 := hLoad.2.2.2.2.2.2.2.2.2.1
        have h4rawL : sL.locals 4 = sIdx.locals 4 := hLoad.2.2.2.2.2.2.2.2.2.2.1
        have h5rawL : sL.locals 5 = sIdx.locals 5 := hLoad.2.2.2.2.2.2.2.2.2.2.2.1
        have h6rawL : sL.locals 6 = sIdx.locals 6 := hLoad.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hroLoad : sL.ro = sIdx.ro := hLoad.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hlm : sL.mem = sIdx.mem := hLoad.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have h4L : sL.locals 4 = some (.f64 (newellFoldX P po n k 0)) := by
          rw [h4rawL]; exact h4Idx
        have h5L : sL.locals 5 = some (.f64 (newellFoldY P po n k 0)) := by
          rw [h5rawL]; exact h5Idx
        have h6L : sL.locals 6 = some (.f64 (newellFoldZ P po n k 0)) := by
          rw [h6rawL]; exact h6Idx
        have h16L : sL.locals 16 = some (.f64 (pf64 P po (ak * 4))) := h16raw
        have h17L : sL.locals 17 = some (.f64 (pf64 P po (ak * 4 + 4))) := h17raw
        have h18L : sL.locals 18 = some (.f64 (pf64 P po (ak * 4 + 8))) := h18raw
        have h21L : sL.locals 21 = some (.f64 (pf64 P po (aj * 4))) := h21raw
        have h22L : sL.locals 22 = some (.f64 (pf64 P po (aj * 4 + 4))) := h22raw
        have h23L : sL.locals 23 = some (.f64 (pf64 P po (aj * 4 + 8))) := h23raw
        have hArithProp := newell_arithmetic_refines sL P po ak aj
            (newellFoldX P po n k 0) (newellFoldY P po n k 0) (newellFoldZ P po n k 0)
            h4L h5L h6L h16L h17L h18L h21L h22L h23L
        have ⟨sA, hArith⟩ := hArithProp
        have hrunArith : RunsCall prog sL newellArith .normal sA := hArith.1
        have hax : sA.locals 4 = some (.f64 (nwAdd (newellFoldX P po n k 0)
            (nwMul (nwSub (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))
              (nwAdd (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))))) := hArith.2.1
        have hay : sA.locals 5 = some (.f64 (nwAdd (newellFoldY P po n k 0)
            (nwMul (nwSub (pf64 P po (ak * 4 + 8)) (pf64 P po (aj * 4 + 8)))
              (nwAdd (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))))) := hArith.2.2.1
        have haz : sA.locals 6 = some (.f64 (nwAdd (newellFoldZ P po n k 0)
            (nwMul (nwSub (pf64 P po (ak * 4)) (pf64 P po (aj * 4)))
              (nwAdd (pf64 P po (ak * 4 + 4)) (pf64 P po (aj * 4 + 4)))))) := hArith.2.2.2.1
        have hmemA : sA.mem = sL.mem := hArith.2.2.2.2.1
        have haro : sA.ro = sL.ro := hArith.2.2.2.2.2.1
        have hframeArith : ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
            r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 32 → r ≠ 33 → r ≠ 34 →
            sA.locals r = sL.locals r := hArith.2.2.2.2.2.2
        have h3A : sA.locals 3 = some (.int IntTy.u32 k) := by
          rw [hframeArith 3 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]
          rw [h3rawL]
          exact h3Idx
        have hroA : sA.ro = false := by
          rw [haro, hroLoad, hroIdx]
          simp [uA, nwTestState, hro]
        have hTailProp := newell_tail_refines sA k h3A hroA
        have ⟨sB, hTail⟩ := hTailProp
        have hrunTail : RunsCall prog sA newellTail (.jump 1) sB := hTail.1
        have h3B : sB.locals 3 = some (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) := hTail.2.1
        have hmemB : sB.mem = sA.mem := hTail.2.2.1
        have hmemB' : sB.mem = s.mem := by
          rw [hmemB, hmemA, hlm, hmemIdx]
        have hroB_eq : sB.ro = sA.ro := hTail.2.2.2.1
        have hroB : sB.ro = false := by rw [hroB_eq]; exact hroA
        have hframeTail : ∀ r, r ≠ 3 → r ≠ 45 → sB.locals r = sA.locals r := hTail.2.2.2.2
        have h3B' : sB.locals 3 = some (.int IntTy.u32 (k + 1)) := by
          simpa [wrap_u32_succ k (by omega)] using h3B
        have h0B : sB.locals 0 = some (.ptr pb po) := by
          rw [hframeTail 0 (by decide) (by decide)]
          rw [hframeArith 0 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]
          rw [h0rawL]
          exact h0Idx
        have h1B : sB.locals 1 = some (.int IntTy.u32 n) := by
          rw [hframeTail 1 (by decide) (by decide)]
          rw [hframeArith 1 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]
          rw [h1rawL]
          exact h1Idx
        have h4B : sB.locals 4 = some (.f64 (nwAdd (newellFoldX P po n k 0)
            (newellContributionX P po k n))) := by
          rw [hframeTail 4 (by decide) (by decide)]
          have h4A : sA.locals 4 = some (.f64 (nwAdd (newellFoldX P po n k 0)
              (newellContributionX P po k n))) := by
            simpa [h4, newellContributionX, ak, aj, newellK3, newellJ3] using hax
          exact h4A
        have h5B : sB.locals 5 = some (.f64 (nwAdd (newellFoldY P po n k 0)
            (newellContributionY P po k n))) := by
          rw [hframeTail 5 (by decide) (by decide)]
          have h5A : sA.locals 5 = some (.f64 (nwAdd (newellFoldY P po n k 0)
              (newellContributionY P po k n))) := by
            simpa [h5, newellContributionY, ak, aj, newellK3, newellJ3] using hay
          exact h5A
        have h6B : sB.locals 6 = some (.f64 (nwAdd (newellFoldZ P po n k 0)
            (newellContributionZ P po k n))) := by
          rw [hframeTail 6 (by decide) (by decide)]
          have h6A : sA.locals 6 = some (.f64 (nwAdd (newellFoldZ P po n k 0)
              (newellContributionZ P po k n))) := by
            simpa [h6, newellContributionZ, ak, aj, newellK3, newellJ3] using haz
          exact h6A
        have hmemB'' : sB.mem = s.mem := hmemB'
        have hrunBody : RunsCall prog uA newellBody (.jump 1) sB :=
          RunsCall.append_normal hrunIdx <|
          RunsCall.append_normal hrunLoad <|
          RunsCall.append_normal hrunArith hrunTail
        have nextProof := ih (k + 1) n sB pb po P (by omega) hn32 hprod
          h0B h1B h3B' h4B h5B h6B
          (by rw [hmemB'']; exact hP) hlen (by omega) hroB
        refine NewellLoop.step h0 h1 h3 h4 h5 h6 hP hlen hprod hro hklt
          rfl rfl rfl
          (by exact h0B) (by exact h1B) (by exact h3B') (by exact h4B)
          (by exact h5B) (by exact h6B) (by exact hmemB') (by exact hroB)
          hrunBody nextProof
      · have hk0 : k = n := by omega
        exact NewellLoop.done h1 h3 (by simpa [hk0] using h4)
          (by simpa [hk0] using h5) (by simpa [hk0] using h6) hk0 rfl rfl rfl

theorem newell_loop_complete
    (s : State) (pb po n : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 12 * n ≤ P.length)
    (hro : s.ro = false) :
    ∃ sF : State, BlockRunsCall prog s newellLoopFunc 0 (.ret none) sF ∧
      sF.locals 4 = some (.f64 (newellFoldX P po n n 0)) ∧
      sF.locals 5 = some (.f64 (newellFoldY P po n n 0)) ∧
      sF.locals 6 = some (.f64 (newellFoldZ P po n n 0)) ∧
      sF.mem = s.mem := by
  let s1 : State := { locals := (((s.locals.upd 3 (.int IntTy.u32 0)).upd 4 (.f64 0)).upd 5 (.f64 0)).upd 6 (.f64 0), mem := s.mem, ro := s.ro }
  have hrun0 : RunsCall prog s newellInitList (.jump 1) s1 := by
    unfold newellInitList
    let s3 : State := { s with locals := s.locals.upd 3 (.int IntTy.u32 0) }
    let s4 : State := { s3 with locals := s3.locals.upd 4 (.f64 0) }
    let s5 : State := { s4 with locals := s4.locals.upd 5 (.f64 0) }
    have hc3 : StepCall prog s (.const 3 (.int IntTy.u32 0)) .normal s3 :=
      StepCall.lift StepF.const
    have hc4 : StepCall prog s3 (.const 4 (.f64 0)) .normal s4 :=
      StepCall.lift StepF.const
    have hc5 : StepCall prog s4 (.const 5 (.f64 0)) .normal s5 :=
      StepCall.lift StepF.const
    have hc6 : StepCall prog s5 (.const 6 (.f64 0)) .normal s1 := by
      dsimp [s1, s5, s4, s3]; exact StepCall.lift StepF.const
    have hj : StepCall prog s1 (.jump 1) (.jump 1) s1 := StepCall.lift (StepF.jump (target := 1))
    exact RunsCall.step hc3 (RunsCall.step hc4 (RunsCall.step hc5
      (RunsCall.step hc6 (RunsCall.stop hj (by simp)))))
  have hloop : NewellLoop P pb po n 0 0 0 0 s1 :=
    newell_loop_build (n - 0) 0 n s1 pb po P rfl hn32 hprod
      (by simp [s1, Locals.upd, h0]) (by simp [s1, Locals.upd, h1])
      (by simp [s1, Locals.upd]) (by rfl) (by rfl) (by rfl) hP hlen (by omega) hro
  obtain ⟨sF, hF, hloc4, hloc5, hloc6, hmem⟩ := newell_loop_sound hloop
  have hrun0b : RunsCall prog s (newellLoopFunc.block 0) (.jump 1) s1 := by
    rw [newellInitList_eq]; exact hrun0
  refine ⟨sF, BlockRunsCall.jump (s := s) (l := 0) (l' := 1) (s' := s1)
    hrun0b hF, hloc4, hloc5, hloc6, ?_⟩
  simpa [s1] using hmem

end Obj.C0
