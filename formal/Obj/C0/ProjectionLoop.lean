import Obj.C0.FiniteScanLoop
import Obj.C0.ProjectionBasis

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Projection-loop slice with `p2d` writes

One iteration of the in-plane projection loop.  The loop runner is built from
this iteration in the next slice.
-/

def projI3 (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((k : Int) * 3)
def projTwoK (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((k : Int) * 2)
def projTwoK1 (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((k : Int) * 2 + 1)

def projX (a0 a1 a2 cx cy cz ux uy uz : Nat) : Nat :=
  nwAdd (nwAdd (nwMul (nwSub a0 cx) ux) (nwMul (nwSub a1 cy) uy))
    (nwMul (nwSub a2 cz) uz)

def projY (a0 a1 a2 cx cy cz vx vy vz : Nat) : Nat :=
  nwAdd (nwAdd (nwMul (nwSub a0 cx) vx) (nwMul (nwSub a1 cy) vy))
    (nwMul (nwSub a2 cz) vz)

def projectIterIdx : List Instr :=
  [.const 34 (.int IntTy.u32 3),
   .bin 33 .mul (some IntTy.u32) 12 34]

def projectIterLoad : List Instr :=
  [.index 13 0 33 4,
   .load 40 .f32 13, .fcast 14 .f64 40,
   .field 40 13 4,
   .load 40 .f32 40, .fcast 15 .f64 40,
   .field 40 13 8,
   .load 40 .f32 40, .fcast 16 .f64 40]

def projectIterArith : List Instr :=
  [.fbin 17 .sub .f64 14 3,
   .fbin 18 .sub .f64 15 4,
   .fbin 19 .sub .f64 16 5,
   .fbin 20 .mul .f64 17 6,
   .fbin 21 .mul .f64 18 7,
   .fbin 22 .mul .f64 19 8,
   .fbin 23 .add .f64 20 21,
   .fbin 23 .add .f64 23 22,
   .fbin 24 .mul .f64 17 9,
   .fbin 25 .mul .f64 18 10,
   .fbin 26 .mul .f64 19 11,
   .fbin 27 .add .f64 24 25,
   .fbin 27 .add .f64 27 26]

def projectIterStoreNoRet : List Instr :=
  [.const 35 (.int IntTy.u32 2),
   .bin 28 .mul (some IntTy.u32) 12 35,
   .const 36 (.int IntTy.u32 1),
   .bin 29 .add (some IntTy.u32) 28 36,
   .index 30 2 28 8,
   .index 31 2 29 8,
   .store .f64 30 23,
   .store .f64 31 27]

def projectIterStore : List Instr := projectIterStoreNoRet ++ [.ret none]

def projectIterBodyNoRet : List Instr :=
  projectIterIdx ++ projectIterLoad ++ projectIterArith ++ projectIterStoreNoRet

def projectIterBody : List Instr := projectIterBodyNoRet ++ [.ret none]

def projectIter : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  entry := 0
  blocks := #[projectIterBody.toArray]

theorem projectIter_eq : projectIter.block 0 = projectIterBody := rfl

theorem projI3_eq (k : Nat) (hk : 3 * k < 2 ^ 32) : projI3 k = 3 * k := by
  unfold projI3 IntTy.wrap
  have h0 : 0 ≤ (k : Int) * 3 := by omega
  have hlt : (k : Int) * 3 < (IntTy.u32.modulus : Int) := by
    dsimp [IntTy.modulus, IntTy.u32]
    omega
  simp [Int.emod_eq_of_lt h0 hlt]
  omega

theorem projTwoK_eq (k : Nat) (hk : 2 * k < 2 ^ 32) : projTwoK k = 2 * k := by
  unfold projTwoK IntTy.wrap
  have h0 : 0 ≤ (k : Int) * 2 := by omega
  have hlt : (k : Int) * 2 < (IntTy.u32.modulus : Int) := by
    dsimp [IntTy.modulus, IntTy.u32]
    omega
  simp [Int.emod_eq_of_lt h0 hlt]
  omega

theorem projTwoK1_eq (k : Nat) (hk : 2 * k + 1 < 2 ^ 32) : projTwoK1 k = 2 * k + 1 := by
  unfold projTwoK1 IntTy.wrap
  have h0 : 0 ≤ (k : Int) * 2 + 1 := by omega
  have hlt : (k : Int) * 2 + 1 < (IntTy.u32.modulus : Int) := by
    dsimp [IntTy.modulus, IntTy.u32]
    omega
  simp [Int.emod_eq_of_lt h0 hlt]
  omega

theorem store_f64 (m : Mem) (b o bits : Nat) (R : Block)
    (hr : m b = some R) (h : o + 8 ≤ R.length) :
    Memory.store m .f64 (.ptr b o) (.f64 bits) =
      .ok (m.upd b (splice R o (encodeLE 8 bits))) := by
  simp [Memory.store, writeBytes_eq, hr, h]


def Loc0To2 (s sF : State) : Prop :=
  sF.locals 0 = s.locals 0 ∧ sF.locals 1 = s.locals 1 ∧ sF.locals 2 = s.locals 2

def Loc3To11 (s sF : State) : Prop :=
  sF.locals 3 = s.locals 3 ∧ sF.locals 4 = s.locals 4 ∧
  sF.locals 5 = s.locals 5 ∧ sF.locals 6 = s.locals 6 ∧
  sF.locals 7 = s.locals 7 ∧ sF.locals 8 = s.locals 8 ∧
  sF.locals 9 = s.locals 9 ∧ sF.locals 10 = s.locals 10 ∧
  sF.locals 11 = s.locals 11

theorem project_arith_refines
    (s : State) (a0 a1 a2 cx cy cz ux uy uz vx vy vz : Nat)
    (h14 : s.locals 14 = some (.f64 a0))
    (h15 : s.locals 15 = some (.f64 a1))
    (h16 : s.locals 16 = some (.f64 a2))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.f64 ux))
    (h7 : s.locals 7 = some (.f64 uy))
    (h8 : s.locals 8 = some (.f64 uz))
    (h9 : s.locals 9 = some (.f64 vx))
    (h10 : s.locals 10 = some (.f64 vy))
    (h11 : s.locals 11 = some (.f64 vz)) :
    ∃ sF, RunsCall prog s projectIterArith .normal sF ∧
      sF.locals 23 = some (.f64 (projX a0 a1 a2 cx cy cz ux uy uz)) ∧
      sF.locals 27 = some (.f64 (projY a0 a1 a2 cx cy cz vx vy vz)) ∧
      sF.locals 2 = s.locals 2 ∧
      sF.locals 12 = s.locals 12 ∧
      sF.ro = s.ro ∧
      sF.mem = s.mem ∧
      Loc3To11 s sF ∧
      Loc0To2 s sF := by
  let a1s : State := { s with locals := s.locals.upd 17 (.f64 (nwSub a0 cx)) }
  let a2s : State := { a1s with locals := a1s.locals.upd 18 (.f64 (nwSub a1 cy)) }
  let a3s : State := { a2s with locals := a2s.locals.upd 19 (.f64 (nwSub a2 cz)) }
  let a4s : State := { a3s with locals := a3s.locals.upd 20 (.f64 (nwMul (nwSub a0 cx) ux)) }
  let a5s : State := { a4s with locals := a4s.locals.upd 21 (.f64 (nwMul (nwSub a1 cy) uy)) }
  let a6s : State := { a5s with locals := a5s.locals.upd 22 (.f64 (nwMul (nwSub a2 cz) uz)) }
  let a7s : State := { a6s with locals := a6s.locals.upd 23 (.f64 (nwAdd (nwMul (nwSub a0 cx) ux) (nwMul (nwSub a1 cy) uy))) }
  let a8s : State := { a7s with locals := a7s.locals.upd 23 (.f64 (projX a0 a1 a2 cx cy cz ux uy uz)) }
  let a9s : State := { a8s with locals := a8s.locals.upd 24 (.f64 (nwMul (nwSub a0 cx) vx)) }
  let b1s : State := { a9s with locals := a9s.locals.upd 25 (.f64 (nwMul (nwSub a1 cy) vy)) }
  let b2s : State := { b1s with locals := b1s.locals.upd 26 (.f64 (nwMul (nwSub a2 cz) vz)) }
  let b3s : State := { b2s with locals := b2s.locals.upd 27 (.f64 (nwAdd (nwMul (nwSub a0 cx) vx) (nwMul (nwSub a1 cy) vy))) }
  let b4s : State := { b3s with locals := b3s.locals.upd 27 (.f64 (projY a0 a1 a2 cx cy cz vx vy vz)) }
  have hs17 : StepCall prog s (.fbin 17 .sub .f64 14 3) .normal a1s := by
    apply nw_sub_step <;> simp [a1s, Locals.upd, h14, h3]
  have hs18 : StepCall prog a1s (.fbin 18 .sub .f64 15 4) .normal a2s := by
    apply nw_sub_step <;> simp [a2s, a1s, Locals.upd, h15, h4]
  have hs19 : StepCall prog a2s (.fbin 19 .sub .f64 16 5) .normal a3s := by
    apply nw_sub_step <;> simp [a3s, a2s, a1s, Locals.upd, h16, h5]
  have hs20 : StepCall prog a3s (.fbin 20 .mul .f64 17 6) .normal a4s := by
    apply nw_mul_step <;> simp [a4s, a3s, a2s, a1s, Locals.upd, h6]
  have hs21 : StepCall prog a4s (.fbin 21 .mul .f64 18 7) .normal a5s := by
    apply nw_mul_step <;> simp [a5s, a4s, a3s, a2s, a1s, Locals.upd, h7]
  have hs22 : StepCall prog a5s (.fbin 22 .mul .f64 19 8) .normal a6s := by
    apply nw_mul_step <;> simp [a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd, h8]
  have hs23a : StepCall prog a6s (.fbin 23 .add .f64 20 21) .normal a7s := by
    apply nw_add_step <;> simp [a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]
  have hs23b : StepCall prog a7s (.fbin 23 .add .f64 23 22) .normal a8s := by
    apply nw_add_step <;> simp [projX, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]
  have hs24 : StepCall prog a8s (.fbin 24 .mul .f64 17 9) .normal a9s := by
    apply nw_mul_step <;> simp [a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd, h9]
  have hs25 : StepCall prog a9s (.fbin 25 .mul .f64 18 10) .normal b1s := by
    apply nw_mul_step <;> simp [b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd, h10]
  have hs26 : StepCall prog b1s (.fbin 26 .mul .f64 19 11) .normal b2s := by
    apply nw_mul_step <;> simp [b2s, b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd, h11]
  have hs27a : StepCall prog b2s (.fbin 27 .add .f64 24 25) .normal b3s := by
    apply nw_add_step <;> simp [b3s, b2s, b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]
  have hs27b : StepCall prog b3s (.fbin 27 .add .f64 27 26) .normal b4s := by
    apply nw_add_step <;> simp [projY, b4s, b3s, b2s, b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]
  have hrun : RunsCall prog s projectIterArith .normal b4s := by
    unfold projectIterArith
    exact RunsCall.step hs17 <| RunsCall.step hs18 <| RunsCall.step hs19 <|
      RunsCall.step hs20 <| RunsCall.step hs21 <| RunsCall.step hs22 <|
      RunsCall.step hs23a <| RunsCall.step hs23b <| RunsCall.step hs24 <|
      RunsCall.step hs25 <| RunsCall.step hs26 <| RunsCall.step hs27a <|
      RunsCall.step hs27b RunsCall.nil
  refine ⟨b4s, hrun, ?h23, ?h27, ?h2, ?h12, ?hro, ?hmem, ?hframe, ?hloc02⟩
  case h23 => simp [b4s, b3s, b2s, b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]
  case h27 => simp [b4s, b3s, b2s, b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]
  case h2 => rfl
  case h12 => rfl
  case hro => rfl
  case hmem => rfl
  case hframe =>
    simp [Loc3To11, b4s, b3s, b2s, b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]
  case hloc02 =>
    simp [Loc0To2, b4s, b3s, b2s, b1s, a9s, a8s, a7s, a6s, a5s, a4s, a3s, a2s, a1s, Locals.upd]


theorem project_store_refines
    (s : State) (wb wo k x y : Nat) (W : Block)
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hW : s.mem wb = some W)
    (h23 : s.locals 23 = some (.f64 x))
    (h27 : s.locals 27 = some (.f64 y))
    (hlenW0 : wo + projTwoK k * 8 + 8 ≤ W.length)
    (hlenW1 : wo + projTwoK1 k * 8 + 8 ≤ W.length)
    (hk2 : 2 * k < 2 ^ 32)
    (hk2p : 2 * k + 1 < 2 ^ 32)
    (hro : s.ro = false) :
    let W1 := splice W (wo + projTwoK k * 8) (encodeLE 8 x)
    let W2 := splice W1 (wo + projTwoK1 k * 8) (encodeLE 8 y)
    ∃ sF, RunsCall prog s projectIterStoreNoRet .normal sF ∧
      sF.mem wb = some W2 ∧
      sF.ro = s.ro ∧
      sF.locals 12 = s.locals 12 ∧
      Loc3To11 s sF ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) ∧
      Loc0To2 s sF := by
  dsimp only
  let W1 := splice W (wo + projTwoK k * 8) (encodeLE 8 x)
  let W2 := splice W1 (wo + projTwoK1 k * 8) (encodeLE 8 y)
  let c1s : State := { s with locals := s.locals.upd 35 (.int IntTy.u32 2) }
  let c2s : State := { c1s with locals := c1s.locals.upd 28 (.int IntTy.u32 (projTwoK k)) }
  let c2a : State := { c2s with locals := c2s.locals.upd 36 (.int IntTy.u32 1) }
  let c3s : State := { c2a with locals := c2a.locals.upd 29 (.int IntTy.u32 (projTwoK1 k)) }
  have hc35 : StepCall prog s (.const 35 (.int IntTy.u32 2)) .normal c1s := StepCall.lift StepF.const
  have hc28 : StepCall prog c1s (.bin 28 .mul (some IntTy.u32) 12 35) .normal c2s := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (projTwoK k))
    · simp [c1s, Locals.upd, h12]
    · simp [c1s, Locals.upd]
    · simp [projTwoK, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hc36 : StepCall prog c2s (.const 36 (.int IntTy.u32 1)) .normal c2a := StepCall.lift StepF.const
  have hc29 : StepCall prog c2a (.bin 29 .add (some IntTy.u32) 28 36) .normal c3s := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (projTwoK k)) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (projTwoK1 k))
    · have : c2a.locals 28 = some (.int IntTy.u32 (projTwoK k)) := by simp [c2a, c2s, Locals.upd]
      rw [this]
    · simp [c2a, c2s, c1s, Locals.upd]
    · have htwo := projTwoK_eq k hk2
      have htwop := projTwoK1_eq k hk2p
      simp [projTwoK, projTwoK1, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32,
        IntTy.wrap, IntTy.modulus, htwo, htwop]
      omega
  have hc2base : c3s.locals 2 = some (.ptr wb wo) := by
    simp [c3s, c2a, c2s, c1s, Locals.upd, h2]
  have hc3mem : c3s.mem = s.mem := by simp [c3s, c2a, c2s, c1s]
  have hc3W : c3s.mem wb = some W := by rw [hc3mem]; exact hW
  have hc3ro : c3s.ro = false := by simp [c3s, c2a, c2s, c1s, hro]
  have hc28loc : c3s.locals 28 = some (.int IntTy.u32 (projTwoK k)) := by
    simp [c3s, c2a, c2s, Locals.upd]
  have hc29loc : c3s.locals 29 = some (.int IntTy.u32 (projTwoK1 k)) := by
    simp [c3s, c2a, c2s, Locals.upd]
  have h23loc : c3s.locals 23 = some (.f64 x) := by
    simp [c3s, c2a, c2s, c1s, Locals.upd, h23]
  have h27loc : c3s.locals 27 = some (.f64 y) := by
    simp [c3s, c2a, c2s, c1s, Locals.upd, h27]
  let d1s : State := { c3s with locals := c3s.locals.upd 30 (.ptr wb (wo + projTwoK k * 8)) }
  let d2s : State := { d1s with locals := d1s.locals.upd 31 (.ptr wb (wo + projTwoK1 k * 8)) }
  have hi30 : StepCall prog c3s (.index 30 2 28 8) .normal d1s := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr wb wo) (t := IntTy.u32) (n := projTwoK k)
      (p' := .ptr wb (wo + projTwoK k * 8))
    · exact hc2base
    · simpa [d1s, Locals.upd] using hc28loc
    · simp [Memory.ptrAddN, hc3W]
      omega
  have hi31 : StepCall prog d1s (.index 31 2 29 8) .normal d2s := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr wb wo) (t := IntTy.u32) (n := projTwoK1 k)
      (p' := .ptr wb (wo + projTwoK1 k * 8))
    · simp [d1s, Locals.upd, hc2base]
    · simpa [d2s, d1s, Locals.upd] using hc29loc
    · have hd1W : d1s.mem wb = some W := by simp [d1s, hc3W]
      simp [Memory.ptrAddN, hd1W]
      omega
  let e1s : State := { d2s with mem := d2s.mem.upd wb W1 }
  have hstoreX : StepCall prog d2s (.store .f64 30 23) .normal e1s := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr wb (wo + projTwoK k * 8)) (v := .f64 x) (m' := d2s.mem.upd wb W1)
    · simpa [e1s, d2s, d1s, Locals.upd] using h23loc
    · simpa [d2s, d1s, Locals.upd] using h23loc
    · simp [d2s, d1s, hc3ro]
    · have hd2W : d2s.mem wb = some W := by simp [d2s, d1s, hc3W]
      simpa [W1, e1s] using store_f64 d2s.mem wb (wo + projTwoK k * 8) x W hd2W hlenW0
  have he1W : e1s.mem wb = some W1 := by simp [e1s, d2s, d1s, hc3W, W1]
  have hW1len : W1.length = W.length := by
    simp [W1, splice_length W (wo + projTwoK k * 8) (encodeLE 8 x) hlenW0]
  have hlenW1' : wo + projTwoK1 k * 8 + 8 ≤ W1.length := by
    rw [hW1len]
    exact hlenW1
  let e2s : State := { e1s with mem := e1s.mem.upd wb W2 }
  have hstoreY : StepCall prog e1s (.store .f64 31 27) .normal e2s := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr wb (wo + projTwoK1 k * 8)) (v := .f64 y) (m' := e1s.mem.upd wb W2)
    · simpa [e2s, e1s, d2s, d1s, Locals.upd] using h27loc
    · simpa [e1s, d2s, d1s, Locals.upd] using h27loc
    · simp [e1s, d2s, d1s, hc3ro]
    · simpa [W2, e2s] using store_f64 e1s.mem wb (wo + projTwoK1 k * 8) y W1 he1W hlenW1'
  have hret : StepCall prog e2s (.ret none) (.ret none) e2s := StepCall.lift StepF.retNone
  have hrun : RunsCall prog s projectIterStoreNoRet .normal e2s := by
    unfold projectIterStoreNoRet
    exact RunsCall.step hc35 <| RunsCall.step hc28 <| RunsCall.step hc36 <|
      RunsCall.step hc29 <| RunsCall.step hi30 <| RunsCall.step hi31 <|
      RunsCall.step hstoreX <| RunsCall.step hstoreY RunsCall.nil
  refine ⟨e2s, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [W2, e2s, e1s, d2s, d1s, hc3W, W1]
  · rfl
  · rfl
  · simp [Loc3To11, e2s, e1s, d2s, d1s, c3s, c2a, c2s, c1s, Locals.upd]
  · intro b hb
    have : e2s.mem b = c3s.mem b := by simp [e2s, e1s, d2s, d1s, hb]
    rw [this, hc3mem]
  · simp [Loc0To2, e2s, e1s, d2s, d1s, c3s, c2a, c2s, c1s, Locals.upd]

theorem project_iter_noret_refines
    (s : State) (pb po wb wo n k cx cy cz ux uy uz vx vy vz : Nat)
    (P W : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.f64 ux))
    (h7 : s.locals 7 = some (.f64 uy))
    (h8 : s.locals 8 = some (.f64 uz))
    (h9 : s.locals 9 = some (.f64 vx))
    (h10 : s.locals 10 = some (.f64 vy))
    (h11 : s.locals 11 = some (.f64 vz))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hW : s.mem wb = some W)
    (hlenP : po + projI3 k * 4 + 12 ≤ P.length)
    (hlenW0 : wo + projTwoK k * 8 + 8 ≤ W.length)
    (hlenW1 : wo + projTwoK1 k * 8 + 8 ≤ W.length)
    (hk32 : 3 * k < 2 ^ 32)
    (hro : s.ro = false) :
    let a0 := pf64 P po (projI3 k * 4)
    let a1 := pf64 P po (projI3 k * 4 + 4)
    let a2 := pf64 P po (projI3 k * 4 + 8)
    let x := projX a0 a1 a2 cx cy cz ux uy uz
    let y := projY a0 a1 a2 cx cy cz vx vy vz
    let W1 := splice W (wo + projTwoK k * 8) (encodeLE 8 x)
    let W2 := splice W1 (wo + projTwoK1 k * 8) (encodeLE 8 y)
    ∃ sF, RunsCall prog s projectIterBodyNoRet .normal sF ∧
      sF.mem wb = some W2 ∧
      sF.ro = s.ro ∧
      sF.locals 12 = s.locals 12 ∧
      Loc3To11 s sF ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) ∧
      Loc0To2 s sF := by
  dsimp only
  let a0 := pf64 P po (projI3 k * 4)
  let a1 := pf64 P po (projI3 k * 4 + 4)
  let a2 := pf64 P po (projI3 k * 4 + 8)
  let x := projX a0 a1 a2 cx cy cz ux uy uz
  let y := projY a0 a1 a2 cx cy cz vx vy vz
  let W1 := splice W (wo + projTwoK k * 8) (encodeLE 8 x)
  let W2 := splice W1 (wo + projTwoK1 k * 8) (encodeLE 8 y)
  let u1 : State := { s with locals := s.locals.upd 34 (.int IntTy.u32 3) }
  let u2 : State := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 (projI3 k)) }
  have hc34 : StepCall prog s (.const 34 (.int IntTy.u32 3)) .normal u1 := StepCall.lift StepF.const
  have hc33 : StepCall prog u1 (.bin 33 .mul (some IntTy.u32) 12 34) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (projI3 k))
    · simp [u1, Locals.upd, h12]
    · simp [u1, Locals.upd]
    · simp [projI3, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hbase2 : u2.locals 0 = some (.ptr pb po) := by simp [u2, u1, Locals.upd, h0]
  have hidx2 : u2.locals 33 = some (.int IntTy.u32 (projI3 k)) := by simp [u2, Locals.upd]
  obtain ⟨u3, hrunLoad, h14, h15, h16, hmemLoad, hroLoad, hframeLoad⟩ :=
    newell_load_triple u2 0 33 13 40 14 15 16 pb po (projI3 k) P
      hbase2 hidx2 hP hlenP
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3a : u3.locals 3 = some (.f64 cx) := by
    rw [hframeLoad 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h3
  have h4a : u3.locals 4 = some (.f64 cy) := by
    rw [hframeLoad 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h4
  have h5a : u3.locals 5 = some (.f64 cz) := by
    rw [hframeLoad 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h5
  have h6a : u3.locals 6 = some (.f64 ux) := by
    rw [hframeLoad 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h6
  have h7a : u3.locals 7 = some (.f64 uy) := by
    rw [hframeLoad 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h7
  have h8a : u3.locals 8 = some (.f64 uz) := by
    rw [hframeLoad 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h8
  have h9a : u3.locals 9 = some (.f64 vx) := by
    rw [hframeLoad 9 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h9
  have h10a : u3.locals 10 = some (.f64 vy) := by
    rw [hframeLoad 10 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h10
  have h11a : u3.locals 11 = some (.f64 vz) := by
    rw [hframeLoad 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h11
  have h2u3 : u3.locals 2 = some (.ptr wb wo) := by
    rw [hframeLoad 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [u2, u1, Locals.upd, h2]
  have h12u3 : u3.locals 12 = some (.int IntTy.u32 k) := by
    rw [hframeLoad 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [u2, u1, Locals.upd, h12]
  have hroU3 : u3.ro = false := by rw [hroLoad, hro]
  have hWu3 : u3.mem wb = some W := by rw [hmemLoad, hW]
  obtain ⟨sA, hrunArith, h23, h27, h2Aeq, h12Aeq, hroAeq, hmemArith, hlocA, hloc02A⟩ :=
    project_arith_refines u3 a0 a1 a2 cx cy cz ux uy uz vx vy vz
      h14 h15 h16 h3a h4a h5a h6a h7a h8a h9a h10a h11a
  have h2A : sA.locals 2 = some (.ptr wb wo) := by rw [h2Aeq]; exact h2u3
  have h12A : sA.locals 12 = some (.int IntTy.u32 k) := by rw [h12Aeq]; exact h12u3
  have hroA : sA.ro = false := by rw [hroAeq]; exact hroU3
  have hWA : sA.mem wb = some W := by rw [hmemArith]; exact hWu3
  have hk2 : 2 * k < 2 ^ 32 := by omega
  have hk2p : 2 * k + 1 < 2 ^ 32 := by omega
  obtain ⟨sF, hrunStore, hmemF, hroF, h12F, hlocF, hframeF, hloc02F⟩ :=
    project_store_refines sA wb wo k x y W h2A h12A hWA h23 h27
      hlenW0 hlenW1 hk2 hk2p hroA
  have hrunAll : RunsCall prog s projectIterBodyNoRet .normal sF := by
    unfold projectIterBodyNoRet projectIterStoreNoRet projectIterArith projectIterLoad projectIterIdx
    exact RunsCall.step hc34 <| RunsCall.step hc33 <|
      RunsCall.append_normal hrunLoad <|
      RunsCall.append_normal hrunArith hrunStore
  have hlocAU : Loc3To11 s u3 := by
    unfold Loc3To11
    constructor
    · rw [h3a, h3]
    constructor
    · rw [h4a, h4]
    constructor
    · rw [h5a, h5]
    constructor
    · rw [h6a, h6]
    constructor
    · rw [h7a, h7]
    constructor
    · rw [h8a, h8]
    constructor
    · rw [h9a, h9]
    constructor
    · rw [h10a, h10]
    · rw [h11a, h11]
  have hloc : Loc3To11 s sF := by
    simp [Loc3To11] at hlocA hlocF hlocAU
    simp [Loc3To11, hlocA, hlocF, hlocAU]
  have hframe : ∀ b, b ≠ wb → sF.mem b = s.mem b := by
    intro b hb
    rw [hframeF b hb, hmemArith, hmemLoad]
  have h12rel : sF.locals 12 = s.locals 12 := by
    rw [h12F, h12Aeq, h12u3, h12]
  have hroRel : sF.ro = s.ro := by
    rw [hroF, hroAeq, hroU3, hro]
  have hloc02U : Loc0To2 s u3 := by
    unfold Loc0To2
    constructor
    · rw [hframeLoad 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [u2, u1, Locals.upd, h0]
    constructor
    · rw [hframeLoad 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [u2, u1, Locals.upd]
    · rw [hframeLoad 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [u2, u1, Locals.upd, h2]
  have hloc02 : Loc0To2 s sF := by
    simp [Loc0To2] at hloc02A hloc02F hloc02U
    simp [Loc0To2, hloc02A, hloc02F, hloc02U]
  exact ⟨sF, hrunAll, hmemF, hroRel, h12rel, hloc, hframe, hloc02⟩


theorem project_iter_refines
    (s : State) (pb po wb wo n k cx cy cz ux uy uz vx vy vz : Nat)
    (P W : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.f64 ux))
    (h7 : s.locals 7 = some (.f64 uy))
    (h8 : s.locals 8 = some (.f64 uz))
    (h9 : s.locals 9 = some (.f64 vx))
    (h10 : s.locals 10 = some (.f64 vy))
    (h11 : s.locals 11 = some (.f64 vz))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hW : s.mem wb = some W)
    (hlenP : po + projI3 k * 4 + 12 ≤ P.length)
    (hlenW0 : wo + projTwoK k * 8 + 8 ≤ W.length)
    (hlenW1 : wo + projTwoK1 k * 8 + 8 ≤ W.length)
    (hk32 : 3 * k < 2 ^ 32)
    (hro : s.ro = false) :
    let a0 := pf64 P po (projI3 k * 4)
    let a1 := pf64 P po (projI3 k * 4 + 4)
    let a2 := pf64 P po (projI3 k * 4 + 8)
    let x := projX a0 a1 a2 cx cy cz ux uy uz
    let y := projY a0 a1 a2 cx cy cz vx vy vz
    let W1 := splice W (wo + projTwoK k * 8) (encodeLE 8 x)
    let W2 := splice W1 (wo + projTwoK1 k * 8) (encodeLE 8 y)
    ∃ sF, RunsCall prog s projectIter.blocks[0].toList (.ret none) sF ∧
      sF.mem wb = some W2 ∧
      sF.ro = s.ro ∧
      sF.locals 12 = s.locals 12 ∧
      Loc3To11 s sF ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) ∧
      Loc0To2 s sF := by
  dsimp only
  obtain ⟨sF, hrun, hmem, hroF, h12F, hloc, hframe, hloc02⟩ :=
    project_iter_noret_refines s pb po wb wo n k cx cy cz ux uy uz vx vy vz P W
      h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hP hW hlenP hlenW0 hlenW1 hk32 hro
  have hret : StepCall prog sF (.ret none) (.ret none) sF := StepCall.lift StepF.retNone
  have hrunAll : RunsCall prog s projectIter.blocks[0].toList (.ret none) sF := by
    change RunsCall prog s (projectIter.block 0) (Outcome.ret none) sF
    rw [projectIter_eq]
    unfold projectIterBody
    exact RunsCall.append_normal hrun (RunsCall.stop hret (by simp))
  exact ⟨sF, hrunAll, hmem, hroF, h12F, hloc, hframe, hloc02⟩

def projOneWrite (P : Block) (po wb wo : Nat)
    (cx cy cz ux uy uz vx vy vz : Nat) (k : Nat) (W : Block) : Block :=
  splice
    (splice W (wo + projTwoK k * 8)
      (encodeLE 8 (projX (pf64 P po (projI3 k * 4))
        (pf64 P po (projI3 k * 4 + 4)) (pf64 P po (projI3 k * 4 + 8))
        cx cy cz ux uy uz)))
    (wo + projTwoK1 k * 8)
    (encodeLE 8 (projY (pf64 P po (projI3 k * 4))
      (pf64 P po (projI3 k * 4 + 4)) (pf64 P po (projI3 k * 4 + 8))
      cx cy cz vx vy vz))

def projWritesFrom (P : Block) (po wb wo : Nat)
    (cx cy cz ux uy uz vx vy vz : Nat) : Nat → Nat → Block → Block
  | k, 0, W => W
  | k, m + 1, W =>
      projWritesFrom P po wb wo cx cy cz ux uy uz vx vy vz (k + 1) m
        (projOneWrite P po wb wo cx cy cz ux uy uz vx vy vz k W)

def projWrites (P : Block) (po wb wo : Nat)
    (cx cy cz ux uy uz vx vy vz n : Nat) (W : Block) : Block :=
  projWritesFrom P po wb wo cx cy cz ux uy uz vx vy vz 0 n W

def projectLoopBody : List Instr :=
  projectIterBodyNoRet ++
    [.const 42 (.int IntTy.u32 1),
     .bin 12 .add (some IntTy.u32) 12 42,
     .jump 1]

def projectLoop : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  entry := 0
  blocks := #[
    [.const 12 (.int IntTy.u32 0), .jump 1].toArray,
    [.bin 41 .lt (some IntTy.u32) 12 1, .branch 41 2 3].toArray,
    projectLoopBody.toArray,
    [.ret none].toArray
  ]

theorem projectLoopBody_eq : projectLoop.block 2 = projectLoopBody := rfl



theorem project_loop_build
    (m n k : Nat) (s : State) (pb po wb wo : Nat)
    (cx cy cz ux uy uz vx vy vz : Nat) (P W0 Wcur : Block)
    (hk : k + m = n)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.f64 ux))
    (h7 : s.locals 7 = some (.f64 uy))
    (h8 : s.locals 8 = some (.f64 uz))
    (h9 : s.locals 9 = some (.f64 vx))
    (h10 : s.locals 10 = some (.f64 vy))
    (h11 : s.locals 11 = some (.f64 vz))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hWcur : s.mem wb = some Wcur)
    (hne : pb ≠ wb)
    (hWlen : Wcur.length = W0.length)
    (hlenP : po + 12 * n ≤ P.length)
    (hlenW : wo + 16 * n ≤ W0.length)
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s projectLoop 1 (.ret none) sF ∧
      sF.mem wb = some (projWritesFrom P po wb wo cx cy cz ux uy uz vx vy vz k m Wcur) ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  induction m generalizing s k Wcur with
  | zero =>
      have hk0 : k = n := by omega
      let u1 : State := { s with locals := s.locals.upd 41 (.int IntTy.i32 0) }
      have hlt : StepCall prog s (.bin 41 .lt (some IntTy.u32) 12 1) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 0)
        · exact h12
        · simpa [u1, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hk0]
      have hbr : StepCall prog u1 (.branch 41 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall prog s (projectLoop.block 1) (.jump 3) u1 := by
        change RunsCall prog s [.bin 41 .lt (some IntTy.u32) 12 1, .branch 41 2 3] (.jump 3) u1
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hret : StepCall prog u1 (.ret none) (.ret none) u1 := StepCall.lift StepF.retNone
      have hrunRet : RunsCall prog u1 (projectLoop.block 3) (.ret none) u1 := by
        change RunsCall prog u1 [.ret none] (.ret none) u1
        exact RunsCall.stop hret (by simp)
      refine ⟨u1, BlockRunsCall.jump htest (BlockRunsCall.ret hrunRet), ?_, ?_⟩
      · simpa [projWritesFrom] using hWcur
      · intro b hb
        simp [u1, hb]
  | succ m ih =>
      have hklt : k < n := by omega
      let u1 : State := { s with locals := s.locals.upd 41 (.int IntTy.i32 1) }
      have hlt : StepCall prog s (.bin 41 .lt (some IntTy.u32) 12 1) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 1)
        · exact h12
        · simpa [u1, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hklt]
      have hbr : StepCall prog u1 (.branch 41 2 3) (.jump 2) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall prog s (projectLoop.block 1) (.jump 2) u1 := by
        change RunsCall prog s [.bin 41 .lt (some IntTy.u32) 12 1, .branch 41 2 3] (.jump 2) u1
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have h0u : u1.locals 0 = some (.ptr pb po) := by simp [u1, Locals.upd, h0]
      have h2u : u1.locals 2 = some (.ptr wb wo) := by simp [u1, Locals.upd, h2]
      have h3u : u1.locals 3 = some (.f64 cx) := by simp [u1, Locals.upd, h3]
      have h4u : u1.locals 4 = some (.f64 cy) := by simp [u1, Locals.upd, h4]
      have h5u : u1.locals 5 = some (.f64 cz) := by simp [u1, Locals.upd, h5]
      have h6u : u1.locals 6 = some (.f64 ux) := by simp [u1, Locals.upd, h6]
      have h7u : u1.locals 7 = some (.f64 uy) := by simp [u1, Locals.upd, h7]
      have h8u : u1.locals 8 = some (.f64 uz) := by simp [u1, Locals.upd, h8]
      have h9u : u1.locals 9 = some (.f64 vx) := by simp [u1, Locals.upd, h9]
      have h10u : u1.locals 10 = some (.f64 vy) := by simp [u1, Locals.upd, h10]
      have h11u : u1.locals 11 = some (.f64 vz) := by simp [u1, Locals.upd, h11]
      have h12u : u1.locals 12 = some (.int IntTy.u32 k) := by simp [u1, Locals.upd, h12]
      have hPu : u1.mem pb = some P := by simp [u1, hP]
      have hWu : u1.mem wb = some Wcur := by simp [u1, hWcur]
      have hroU : u1.ro = false := by simp [u1, hro]
      have hi3 : projI3 k = 3 * k := projI3_eq k (by omega)
      have htwok : projTwoK k = 2 * k := projTwoK_eq k (by omega)
      have htwok1 : projTwoK1 k = 2 * k + 1 := projTwoK1_eq k (by omega)
      have hlenPk : po + projI3 k * 4 + 12 ≤ P.length := by
        rw [hi3]
        omega
      have hlenW0k : wo + projTwoK k * 8 + 8 ≤ Wcur.length := by
        rw [htwok, hWlen]
        omega
      have hlenW1k : wo + projTwoK1 k * 8 + 8 ≤ Wcur.length := by
        rw [htwok1, hWlen]
        omega
      obtain ⟨sB, hrunIter, hmemB, hroBrel, h12Brel, hlocB, hframeB, hloc02B⟩ :=
        project_iter_noret_refines u1 pb po wb wo n k cx cy cz ux uy uz vx vy vz P Wcur
          h0u h2u h3u h4u h5u h6u h7u h8u h9u h10u h11u h12u hPu hWu
          hlenPk hlenW0k hlenW1k (by omega) hroU
      let t1 : State := { sB with locals := sB.locals.upd 42 (.int IntTy.u32 1) }
      let t2 : State := { t1 with locals := t1.locals.upd 12 (.int IntTy.u32 (k + 1)) }
      have hc42 : StepCall prog sB (.const 42 (.int IntTy.u32 1)) .normal t1 := StepCall.lift StepF.const
      have h12B : sB.locals 12 = some (.int IntTy.u32 k) := by
        rw [h12Brel]
        exact h12u
      have hadd : StepCall prog t1 (.bin 12 .add (some IntTy.u32) 12 42) .normal t2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (k + 1))
        · have : t1.locals 12 = some (.int IntTy.u32 k) := by simp [t1, Locals.upd, h12B]
          rw [this]
        · simp [t1, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
          simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using wrap_u32_succ k (by omega : k + 1 < 2 ^ 32)
      have hjump : StepCall prog t2 (.jump 1) (.jump 1) t2 := StepCall.lift (StepF.jump (target := 1))
      have htail : RunsCall prog sB [.const 42 (.int IntTy.u32 1), .bin 12 .add (some IntTy.u32) 12 42, .jump 1] (.jump 1) t2 := by
        exact RunsCall.step hc42 (RunsCall.step hadd (RunsCall.stop hjump (by simp)))
      have hrunBody : RunsCall prog u1 (projectLoop.block 2) (.jump 1) t2 := by
        change RunsCall prog u1 projectLoopBody (.jump 1) t2
        unfold projectLoopBody
        exact RunsCall.append_normal hrunIter htail
      let xb := projX (pf64 P po (projI3 k * 4)) (pf64 P po (projI3 k * 4 + 4))
        (pf64 P po (projI3 k * 4 + 8)) cx cy cz ux uy uz
      let yb := projY (pf64 P po (projI3 k * 4)) (pf64 P po (projI3 k * 4 + 4))
        (pf64 P po (projI3 k * 4 + 8)) cx cy cz vx vy vz
      let Wnext := projOneWrite P po wb wo cx cy cz ux uy uz vx vy vz k Wcur
      have hinnerlen : (splice Wcur (wo + projTwoK k * 8) (encodeLE 8
          (projX (pf64 P po (projI3 k * 4)) (pf64 P po (projI3 k * 4 + 4))
            (pf64 P po (projI3 k * 4 + 8)) cx cy cz ux uy uz))).length = Wcur.length := by
        apply splice_length
        simpa using hlenW0k
      have hWnextLength : Wnext.length = W0.length := by
        unfold Wnext projOneWrite
        rw [splice_length (splice Wcur (wo + projTwoK k * 8) (encodeLE 8
          (projX (pf64 P po (projI3 k * 4)) (pf64 P po (projI3 k * 4 + 4))
            (pf64 P po (projI3 k * 4 + 8)) cx cy cz ux uy uz)))
          (wo + projTwoK1 k * 8) (encodeLE 8
          (projY (pf64 P po (projI3 k * 4)) (pf64 P po (projI3 k * 4 + 4))
            (pf64 P po (projI3 k * 4 + 8)) cx cy cz vx vy vz))
          (by rw [hinnerlen]; simpa using hlenW1k)]
        rw [hinnerlen, hWlen]
      have h0B : sB.locals 0 = some (.ptr pb po) := by rw [hloc02B.1]; exact h0u
      have h1B : sB.locals 1 = some (.int IntTy.u32 n) := by rw [hloc02B.2.1]; exact h1
      have h2B : sB.locals 2 = some (.ptr wb wo) := by rw [hloc02B.2.2]; exact h2u
      have h3B : sB.locals 3 = some (.f64 cx) := by rw [hlocB.1]; exact h3u
      have h4B : sB.locals 4 = some (.f64 cy) := by rw [hlocB.2.1]; exact h4u
      have h5B : sB.locals 5 = some (.f64 cz) := by rw [hlocB.2.2.1]; exact h5u
      have h6B : sB.locals 6 = some (.f64 ux) := by rw [hlocB.2.2.2.1]; exact h6u
      have h7B : sB.locals 7 = some (.f64 uy) := by rw [hlocB.2.2.2.2.1]; exact h7u
      have h8B : sB.locals 8 = some (.f64 uz) := by rw [hlocB.2.2.2.2.2.1]; exact h8u
      have h9B : sB.locals 9 = some (.f64 vx) := by rw [hlocB.2.2.2.2.2.2.1]; exact h9u
      have h10B : sB.locals 10 = some (.f64 vy) := by rw [hlocB.2.2.2.2.2.2.2.1]; exact h10u
      have h11B : sB.locals 11 = some (.f64 vz) := by rw [hlocB.2.2.2.2.2.2.2.2]; exact h11u
      have h0t : t2.locals 0 = some (.ptr pb po) := by simp [t2, t1, Locals.upd, h0B]
      have h1t : t2.locals 1 = some (.int IntTy.u32 n) := by simp [t2, t1, Locals.upd, h1B]
      have h2t : t2.locals 2 = some (.ptr wb wo) := by simp [t2, t1, Locals.upd, h2B]
      have h3t : t2.locals 3 = some (.f64 cx) := by simp [t2, t1, Locals.upd, h3B]
      have h4t : t2.locals 4 = some (.f64 cy) := by simp [t2, t1, Locals.upd, h4B]
      have h5t : t2.locals 5 = some (.f64 cz) := by simp [t2, t1, Locals.upd, h5B]
      have h6t : t2.locals 6 = some (.f64 ux) := by simp [t2, t1, Locals.upd, h6B]
      have h7t : t2.locals 7 = some (.f64 uy) := by simp [t2, t1, Locals.upd, h7B]
      have h8t : t2.locals 8 = some (.f64 uz) := by simp [t2, t1, Locals.upd, h8B]
      have h9t : t2.locals 9 = some (.f64 vx) := by simp [t2, t1, Locals.upd, h9B]
      have h10t : t2.locals 10 = some (.f64 vy) := by simp [t2, t1, Locals.upd, h10B]
      have h11t : t2.locals 11 = some (.f64 vz) := by simp [t2, t1, Locals.upd, h11B]
      have h12t : t2.locals 12 = some (.int IntTy.u32 (k + 1)) := by simp [t2, Locals.upd]
      have hPtB : sB.mem pb = some P := by
        rw [hframeB pb hne]
        exact hPu
      have hPt : t2.mem pb = some P := by simpa [t2, t1] using hPtB
      have hmemB' : sB.mem wb = some Wnext := by
        simpa [Wnext, projOneWrite] using hmemB
      have hWt : t2.mem wb = some Wnext := by
        simpa [t2, t1] using hmemB'
      have hroB : sB.ro = false := by rw [hroBrel]; exact hroU
      have hroT : t2.ro = false := by simp [t2, t1, hroB]
      have hk' : (k + 1) + m = n := by omega
      obtain ⟨sF, hrunRest, hmemF, hframeF⟩ :=
        ih (k + 1) t2 Wnext hk' h0t h1t h2t h3t h4t h5t h6t h7t h8t h9t h10t h11t
          h12t hPt hWt hWnextLength hroT
      refine ⟨sF, BlockRunsCall.jump htest (BlockRunsCall.jump hrunBody hrunRest), ?_, ?_⟩
      · simpa [projWritesFrom, Wnext, xb, yb] using hmemF
      · intro b hb
        rw [hframeF b hb]
        have ht1 : t2.mem b = sB.mem b := by simp [t2, t1, hb]
        have ht2 : sB.mem b = u1.mem b := hframeB b hb
        have ht3 : u1.mem b = s.mem b := by simp [u1, hb]
        rw [ht1, ht2, ht3]

theorem project_loop_refines
    (s : State) (pb po wb wo n cx cy cz ux uy uz vx vy vz : Nat)
    (P W : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.f64 ux))
    (h7 : s.locals 7 = some (.f64 uy))
    (h8 : s.locals 8 = some (.f64 uz))
    (h9 : s.locals 9 = some (.f64 vx))
    (h10 : s.locals 10 = some (.f64 vy))
    (h11 : s.locals 11 = some (.f64 vz))
    (hP : s.mem pb = some P)
    (hW : s.mem wb = some W)
    (hne : pb ≠ wb)
    (hlenP : po + 12 * n ≤ P.length)
    (hlenW : wo + 16 * n ≤ W.length)
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s projectLoop 0 (.ret none) sF ∧
      sF.mem wb = some (projWrites P po wb wo cx cy cz ux uy uz vx vy vz n W) ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  let s1 : State := { s with locals := s.locals.upd 12 (.int IntTy.u32 0) }
  have hc12 : StepCall prog s (.const 12 (.int IntTy.u32 0)) .normal s1 := StepCall.lift StepF.const
  have hjump : StepCall prog s1 (.jump 1) (.jump 1) s1 := StepCall.lift (StepF.jump (target := 1))
  have hinit : RunsCall prog s (projectLoop.block 0) (.jump 1) s1 := by
    change RunsCall prog s [.const 12 (.int IntTy.u32 0), .jump 1] (.jump 1) s1
    exact RunsCall.step hc12 (RunsCall.stop hjump (by simp))
  have h0s : s1.locals 0 = some (.ptr pb po) := by simp [s1, Locals.upd, h0]
  have h2s : s1.locals 2 = some (.ptr wb wo) := by simp [s1, Locals.upd, h2]
  have h3s : s1.locals 3 = some (.f64 cx) := by simp [s1, Locals.upd, h3]
  have h4s : s1.locals 4 = some (.f64 cy) := by simp [s1, Locals.upd, h4]
  have h5s : s1.locals 5 = some (.f64 cz) := by simp [s1, Locals.upd, h5]
  have h6s : s1.locals 6 = some (.f64 ux) := by simp [s1, Locals.upd, h6]
  have h7s : s1.locals 7 = some (.f64 uy) := by simp [s1, Locals.upd, h7]
  have h8s : s1.locals 8 = some (.f64 uz) := by simp [s1, Locals.upd, h8]
  have h9s : s1.locals 9 = some (.f64 vx) := by simp [s1, Locals.upd, h9]
  have h10s : s1.locals 10 = some (.f64 vy) := by simp [s1, Locals.upd, h10]
  have h11s : s1.locals 11 = some (.f64 vz) := by simp [s1, Locals.upd, h11]
  have h12s : s1.locals 12 = some (.int IntTy.u32 0) := by simp [s1, Locals.upd]
  have hPs : s1.mem pb = some P := by simp [s1, hP]
  have hWs : s1.mem wb = some W := by simp [s1, hW]
  have hros : s1.ro = false := by simp [s1, hro]
  obtain ⟨sF, hrun, hmem, hframe⟩ :=
    project_loop_build n n 0 s1 pb po wb wo cx cy cz ux uy uz vx vy vz P W W
      (by omega) h0s h1 h2s h3s h4s h5s h6s h7s h8s h9s h10s h11s h12s
      hPs hWs hne (by omega) hlenP hlenW hn32 hprod hros
  exact ⟨sF, BlockRunsCall.jump hinit hrun, by simpa [projWrites] using hmem, hframe⟩

end Obj.C0
