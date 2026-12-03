import Obj.C0.RingInitLoop
import Obj.C0.Run2dEpsWind
import Obj.C0.EarReflexVal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # run2d initial reflex fill

```
for (i = 0; i < n; i++) {
  o = wind * orient2d(pt(prv[i]), pt(i), pt(nxt[i]));
  rfx = o < -eps_a;  set_reflex(i, rfx);  reflex_count += rfx;
}
```
-/

def fillPrev (n i : Nat) : Nat := (i + n - 1) % n
def fillNext (n i : Nat) : Nat := (i + 1) % n

/-- The reflex bit of vertex `i` of the ring `i-1, i, i+1` (`update_reflex`). -/
def fillBit (P2 : Block) (p2o n : Nat) (wind eps : Nat) (i : Nat) : Nat :=
  reflexBitOf wind eps
    (orient2d (pf64d P2 p2o (fillPrev n i * 16)) (pf64d P2 p2o (fillPrev n i * 16 + 8))
      (pf64d P2 p2o (i * 16)) (pf64d P2 p2o (i * 16 + 8))
      (pf64d P2 p2o (fillNext n i * 16)) (pf64d P2 p2o (fillNext n i * 16 + 8)))

/-- Byte write of `set_reflex(i, v)` on the reflex block. -/
def reflexWrite (R : Block) (ro i v : Nat) : Block :=
  splice R (ro + (i >>> 3)) (encodeLE 1
    (if v = 0 then clearNew (reflexByte R ro i) ((1 <<< (i &&& 7)) % 2 ^ 32)
     else setNew (reflexByte R ro i) ((1 <<< (i &&& 7)) % 2 ^ 32)))

/-- Reflex block after processing vertices `0 .. k-1`. -/
def fillR (R : Block) (ro : Nat) (P2 : Block) (p2o n wind eps : Nat) : Nat → Block
  | 0 => R
  | k + 1 => reflexWrite (fillR R ro P2 p2o n wind eps k) ro k (fillBit P2 p2o n wind eps k)

/-- Number of reflex vertices among `0 .. k-1`. -/
def fillCount (P2 : Block) (p2o n wind eps : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => fillCount P2 p2o n wind eps k + fillBit P2 p2o n wind eps k

theorem reflexWrite_length (R : Block) (ro i v : Nat) (h : ro + (i >>> 3) + 1 ≤ R.length) :
    (reflexWrite R ro i v).length = R.length := by
  unfold reflexWrite
  exact splice_length _ _ _ (by simp [encodeLE_length]; omega)

theorem fillR_length (R : Block) (ro : Nat) (P2 : Block) (p2o n wind eps : Nat)
    (hR : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length) :
    ∀ k, k ≤ n → (fillR R ro P2 p2o n wind eps k).length = R.length := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      simp only [fillR]
      rw [reflexWrite_length _ _ _ _ (by rw [ih (by omega)]; exact hR k (by omega))]
      exact ih (by omega)

def fillBody : List Instr :=
  ([Instr.index 101 41 12 4, Instr.load 102 (.int IntTy.u32) 101,
    Instr.index 101 40 12 4, Instr.load 107 (.int IntTy.u32) 101] ++ reflexSeg 102 12 107 93 ++
   [Instr.call none fid_setReflexCanon #[89, 89, 12, 93],
    Instr.bin 14 .add (some IntTy.u32) 14 93,
    Instr.const 108 (.int IntTy.u32 1),
    Instr.bin 12 .add (some IntTy.u32) 12 108,
    Instr.jump 1])

def reflexFillFunc : Func where
  params := #[40, 41, 13, 81, 89, 66, 67]
  entry := 0
  blocks := #[
    [.const 12 (.int IntTy.u32 0), .const 14 (.int IntTy.u32 0), .jump 1].toArray,
    [.bin 16 .lt (some IntTy.u32) 12 13, .branch 16 2 3].toArray,
    (fillBody).toArray,
    [.ret (some 14)].toArray
  ]

def reflexFillProg : Prog := run2dScanProg ++ #[reflexFillFunc]
def fid_reflexFill : Nat := run2dScanProg.size

theorem earMem_to_fill {s xs o s'} (h : RunsCall earMemLoopProg s xs o s') :
    RunsCall reflexFillProg s xs o s' := by
  have h1 : RunsCall pointInTriProg s xs o s' := runsCall_weaken_append (q := #[pointInTriFunc]) h
  have h2 : RunsCall blockedScanProg s xs o s' := runsCall_weaken_append (q := #[blockedScanFunc]) h1
  have h3 : RunsCall run2dScanProg s xs o s' :=
    runsCall_weaken_append
      (q := #[fanLoop, run2dTopFuncScan, flatFmaxFunc, scale2dFunc fid_fmaxScan, area2dFunc]) h2
  exact runsCall_weaken_append (q := #[reflexFillFunc]) h3

theorem stepCall_earMem_to_fill {s ins o s'} (h : StepCall earMemLoopProg s ins o s') :
    StepCall reflexFillProg s ins o s' := by
  have h1 : StepCall pointInTriProg s ins o s' := stepCall_weaken_append (q := #[pointInTriFunc]) h
  have h2 : StepCall blockedScanProg s ins o s' := stepCall_weaken_append (q := #[blockedScanFunc]) h1
  have h3 : StepCall run2dScanProg s ins o s' :=
    stepCall_weaken_append
      (q := #[fanLoop, run2dTopFuncScan, flatFmaxFunc, scale2dFunc fid_fmaxScan, area2dFunc]) h2
  exact stepCall_weaken_append (q := #[reflexFillFunc]) h3

theorem fill_step (s : State) (nb no pb po p2b p2o rb ro n i cnt wind eps : Nat)
    (N P P2 R : Block)
    (h40 : s.locals 40 = some (.ptr nb no)) (h41 : s.locals 41 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 i)) (h13 : s.locals 13 = some (.int IntTy.u32 n))
    (h14 : s.locals 14 = some (.int IntTy.u32 cnt))
    (h81 : s.locals 81 = some (.ptr p2b p2o)) (h89 : s.locals 89 = some (.ptr rb ro))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2)
    (hR : s.mem rb = some R)
    (hi : i < n) (hn32 : n < 2 ^ 32) (hcnt : cnt + 1 < 2 ^ 32)
    (hcN : Cell N (no + i * 4) 4 (fillNext n i))
    (hcP : Cell P (po + i * 4) 4 (fillPrev n i))
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ro + (i >>> 3) + 1 ≤ R.length) (hro : s.ro = false) :
    ∃ sF, RunsCall reflexFillProg s fillBody (.jump 1) sF ∧
      sF.mem rb = some (reflexWrite R ro i (fillBit P2 p2o n wind eps i)) ∧
      (∀ x, x ≠ rb → sF.mem x = s.mem x) ∧
      sF.locals 12 = some (.int IntTy.u32 (i + 1)) ∧
      sF.locals 14 = some (.int IntTy.u32 (cnt + fillBit P2 p2o n wind eps i)) ∧
      sF.locals 13 = some (.int IntTy.u32 n) ∧
      sF.locals 40 = some (.ptr nb no) ∧ sF.locals 41 = some (.ptr pb po) ∧
      sF.locals 81 = some (.ptr p2b p2o) ∧ sF.locals 89 = some (.ptr rb ro) ∧
      sF.locals 66 = some (.f64 wind) ∧ sF.locals 67 = some (.f64 eps) ∧
      sF.ro = s.ro := by
  have hnpos : 0 < n := by omega
  have hpn : fillPrev n i < n := Nat.mod_lt _ hnpos
  have hqn : fillNext n i < n := Nat.mod_lt _ hnpos
  -- 1. prv[i], nxt[i]
  obtain ⟨sA, hrA, hA102, hAm, hAr, hAf⟩ :=
    idxLoad_u32_runs s 41 12 101 102 pb po i (fillPrev n i) P h41 h12 hP hcP (by decide)
  obtain ⟨sB, hrB, hB107, hBm, hBr, hBf⟩ :=
    idxLoad_u32_runs sA 40 12 101 107 nb no i (fillNext n i) N
      (by rw [hAf 40 (by decide) (by decide)]; exact h40)
      (by rw [hAf 12 (by decide) (by decide)]; exact h12)
      (by rw [hAm]; exact hN) hcN (by decide)
  have hB102 : sB.locals 102 = some (.int IntTy.u32 (fillPrev n i)) := by
    rw [hBf 102 (by decide) (by decide)]; exact hA102
  have hB12 : sB.locals 12 = some (.int IntTy.u32 i) := by
    rw [hBf 12 (by decide) (by decide), hAf 12 (by decide) (by decide)]; exact h12
  have hBl : ∀ r, r ≠ 101 → r ≠ 102 → r ≠ 107 → sB.locals r = s.locals r := by
    intro r h1 h2 h3
    rw [hBf r h1 h3, hAf r h1 h2]
  have hBmem : sB.mem = s.mem := by rw [hBm, hAm]
  have hBro : sB.ro = s.ro := by rw [hBr, hAr]
  -- 2. the reflex bit
  have hc := fun (j : Nat) (hj : j < n) => cell_pf64d P2 p2o (j * 16) (by have := hp2 j hj; omega)
  have hc8 := fun (j : Nat) (hj : j < n) =>
    (by simpa [Nat.add_assoc] using cell_pf64d P2 p2o (j * 16 + 8) (by have := hp2 j hj; omega) :
      Cell P2 (p2o + j * 16 + 8) 8 (pf64d P2 p2o (j * 16 + 8)))
  obtain ⟨sC, hrC, hC93, hCm, hCr, hCf⟩ :=
    reflex_seg_run sB 102 12 107 93 (fillPrev n i) i (fillNext n i) p2b p2o P2
      (pf64d P2 p2o (fillPrev n i * 16)) (pf64d P2 p2o (fillPrev n i * 16 + 8))
      (pf64d P2 p2o (i * 16)) (pf64d P2 p2o (i * 16 + 8))
      (pf64d P2 p2o (fillNext n i * 16)) (pf64d P2 p2o (fillNext n i * 16 + 8)) wind eps
      hB102 hB12 hB107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hBl 81 (by decide) (by decide) (by decide)]; exact h81)
      (by rw [hBl 66 (by decide) (by decide) (by decide)]; exact h66)
      (by rw [hBl 67 (by decide) (by decide) (by decide)]; exact h67)
      (by rw [hBmem]; exact hP2)
      (hc _ hpn) (hc8 _ hpn) (hc _ hi) (hc8 _ hi) (hc _ hqn) (hc8 _ hqn)
  have hCl : ∀ r, r ∉ reflexSegW → r ≠ 93 → sC.locals r = sB.locals r := fun r h1 h2 => hCf r h1 h2
  have hbit : fillBit P2 p2o n wind eps i = reflexBitOf wind eps
      (orient2d (pf64d P2 p2o (fillPrev n i * 16)) (pf64d P2 p2o (fillPrev n i * 16 + 8))
        (pf64d P2 p2o (i * 16)) (pf64d P2 p2o (i * 16 + 8))
        (pf64d P2 p2o (fillNext n i * 16)) (pf64d P2 p2o (fillNext n i * 16 + 8))) := rfl
  rw [← hbit] at hC93
  have hC0 : ∀ r, r ≠ 101 → r ≠ 102 → r ≠ 107 → r ∉ reflexSegW → r ≠ 93 →
      sC.locals r = s.locals r := by
    intro r h1 h2 h3 h4 h5
    rw [hCl r h4 h5, hBl r h1 h2 h3]
  -- 3. set_reflex
  have hC89 : sC.locals 89 = some (.ptr rb ro) := by
    rw [hC0 89 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89
  have hC12 : sC.locals 12 = some (.int IntTy.u32 i) := by
    rw [hC0 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12
  have hCR : sC.mem rb = some R := by rw [hCm, hBmem]; exact hR
  have hcellR : Cell R (ro + (i >>> 3)) 1 (reflexByte R ro i) := cell_reflexByte R ro i hRl
  obtain ⟨mf, hcall, hmf, hmfo⟩ :=
    setReflex_call sC rb ro i (fillBit P2 p2o n wind eps i) (reflexByte R ro i) R 12 93
      hC89 hC12 hC93 hCR hcellR (by rw [hCr, hBro]; exact hro)
  let sD : State := { sC with mem := mf }
  have hcallF : StepCall reflexFillProg sC (.call none fid_setReflexCanon #[89, 89, 12, 93]) .normal sD :=
    stepCall_earMem_to_fill hcall
  -- 4. count += bit; i += 1
  have hD14 : sD.locals 14 = some (.int IntTy.u32 cnt) := by
    show sC.locals 14 = _
    rw [hC0 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
  have hD93 : sD.locals 93 = some (.int IntTy.u32 (fillBit P2 p2o n wind eps i)) := hC93
  have hbit1 : fillBit P2 p2o n wind eps i ≤ 1 := by
    unfold fillBit reflexBitOf; split <;> omega
  let bitv := fillBit P2 p2o n wind eps i
  let sE : State := { sD with locals := sD.locals.upd 14 (.int IntTy.u32 (cnt + bitv)) }
  have hadd : StepCall reflexFillProg sD (.bin 14 .add (some IntTy.u32) 14 93) .normal sE := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 cnt) (vb := .int IntTy.u32 (fillBit P2 p2o n wind eps i))
      (v := .int IntTy.u32 (cnt + fillBit P2 p2o n wind eps i))
    · exact hD14
    · exact hD93
    · exact u32_add_eval cnt _ _ rfl (by omega)
  let sF1 : State := { sE with locals := sE.locals.upd 108 (.int IntTy.u32 1) }
  have hc108 : StepCall reflexFillProg sE (.const 108 (.int IntTy.u32 1)) .normal sF1 :=
    StepCall.lift StepF.const
  let sF2 : State := { sF1 with locals := sF1.locals.upd 12 (.int IntTy.u32 (i + 1)) }
  have hadd2 : StepCall reflexFillProg sF1 (.bin 12 .add (some IntTy.u32) 12 108) .normal sF2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (i + 1))
    · simp [sF1, sE, Locals.upd, sD]
      rw [hC0 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12
    · simp [sF1, Locals.upd]
    · exact u32_add_eval i 1 (i + 1) rfl (by omega)
  have hj : StepCall reflexFillProg sF2 (.jump 1) (.jump 1) sF2 := StepCall.lift StepF.jump
  have hseg := earMem_to_fill hrC
  have h1 := earMem_to_fill hrA
  have h2 := earMem_to_fill hrB
  have hA4 : RunsCall reflexFillProg s
      [Instr.index 101 41 12 4, Instr.load 102 (.int IntTy.u32) 101,
       Instr.index 101 40 12 4, Instr.load 107 (.int IntTy.u32) 101] .normal sB :=
    RunsCall.append_normal h1 h2
  have htail : RunsCall reflexFillProg sC
      [Instr.call none fid_setReflexCanon #[89, 89, 12, 93],
       Instr.bin 14 .add (some IntTy.u32) 14 93,
       Instr.const 108 (.int IntTy.u32 1),
       Instr.bin 12 .add (some IntTy.u32) 12 108,
       Instr.jump 1] (.jump 1) sF2 :=
    RunsCall.step hcallF (RunsCall.step hadd (RunsCall.step hc108 (RunsCall.step hadd2
      (RunsCall.stop hj (by simp)))))
  have hrun : RunsCall reflexFillProg s fillBody (.jump 1) sF2 := by
    unfold fillBody
    exact RunsCall.append_normal (RunsCall.append_normal hA4 hseg) htail
  have hl : ∀ r, r ≠ 12 → r ≠ 14 → r ≠ 108 → r ≠ 101 → r ≠ 102 → r ≠ 107 → r ∉ reflexSegW →
      r ≠ 93 → sF2.locals r = s.locals r := by
    intro r a1 a2 a3 a4 a5 a6 a7 a8
    simp [sF2, sF1, sE, sD, Locals.upd, a1, a2, a3]
    exact hC0 r a4 a5 a6 a7 a8
  exact ⟨sF2, hrun,
    (by show mf rb = _; rw [hmf]; rfl),
    (by intro x hx; show mf x = s.mem x; rw [hmfo x hx, hCm, hBmem]),
    (by simp [sF2, Locals.upd]),
    (by simp [sF2, sF1, sE, bitv, Locals.upd]),
    (by rw [hl 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13),
    (by rw [hl 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h40),
    (by rw [hl 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h41),
    (by rw [hl 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81),
    (by rw [hl 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h89),
    (by rw [hl 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66),
    (by rw [hl 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67),
    (by show sC.ro = s.ro; rw [hCr, hBro])⟩

theorem fillBit_le_one (P2 : Block) (p2o n wind eps i : Nat) :
    fillBit P2 p2o n wind eps i ≤ 1 := by
  unfold fillBit reflexBitOf; split <;> omega

theorem fillCount_le (P2 : Block) (p2o n wind eps : Nat) :
    ∀ k, fillCount P2 p2o n wind eps k ≤ k := by
  intro k
  induction k with
  | zero => simp [fillCount]
  | succ k ih =>
      have := fillBit_le_one P2 p2o n wind eps k
      simp only [fillCount]; omega

theorem fillFunc_eq1 : reflexFillFunc.block 1 =
    [.bin 16 .lt (some IntTy.u32) 12 13, .branch 16 2 3] := rfl
theorem fillFunc_eq2 : reflexFillFunc.block 2 = fillBody := rfl
theorem fillFunc_eq3 : reflexFillFunc.block 3 = [.ret (some 14)] := rfl

theorem fill_loop_build (m n i cnt : Nat) (s : State)
    (nb no pb po p2b p2o rb ro wind eps : Nat) (N P P2 R : Block)
    (hm : i + m = n) (hn32 : n < 2 ^ 32)
    (h40 : s.locals 40 = some (.ptr nb no)) (h41 : s.locals 41 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 i)) (h13 : s.locals 13 = some (.int IntTy.u32 n))
    (h14 : s.locals 14 = some (.int IntTy.u32 (fillCount P2 p2o n wind eps i)))
    (h81 : s.locals 81 = some (.ptr p2b p2o)) (h89 : s.locals 89 = some (.ptr rb ro))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2)
    (hR : s.mem rb = some (fillR R ro P2 p2o n wind eps i))
    (hcN : ∀ q < n, Cell N (no + q * 4) 4 (fillNext n q))
    (hcP : ∀ q < n, Cell P (po + q * 4) 4 (fillPrev n q))
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hne : rb ≠ nb ∧ rb ≠ pb ∧ rb ≠ p2b) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall reflexFillProg s reflexFillFunc 1
        (.ret (some (.int IntTy.u32 (fillCount P2 p2o n wind eps n)))) sF ∧
      sF.mem rb = some (fillR R ro P2 p2o n wind eps n) ∧
      (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  induction m generalizing i s with
  | zero =>
      have hi : i = n := by omega
      subst hi
      let u1 : State := { s with locals := s.locals.upd 16 (.int IntTy.i32 0) }
      have hlt : StepCall reflexFillProg s (.bin 16 .lt (some IntTy.u32) 12 13) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 i) (v := .int IntTy.i32 0)
        · exact h12
        · exact h13
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
      have hbr : StepCall reflexFillProg u1 (.branch 16 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall reflexFillProg s (reflexFillFunc.block 1) (.jump 3) u1 := by
        rw [fillFunc_eq1]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hret : StepCall reflexFillProg u1 (.ret (some 14))
          (.ret (some (.int IntTy.u32 (fillCount P2 p2o i wind eps i)))) u1 := by
        apply StepCall.lift
        apply StepF.retSome
        simpa [u1, Locals.upd] using h14
      have hrr : RunsCall reflexFillProg u1 (reflexFillFunc.block 3)
          (.ret (some (.int IntTy.u32 (fillCount P2 p2o i wind eps i)))) u1 := by
        rw [fillFunc_eq3]
        exact RunsCall.stop hret (by simp)
      exact ⟨u1, BlockRunsCall.jump htest (BlockRunsCall.ret hrr), by simpa [u1] using hR,
        fun x _ => rfl⟩
  | succ m ih =>
      have hin : i < n := by omega
      let u1 : State := { s with locals := s.locals.upd 16 (.int IntTy.i32 1) }
      have hlt : StepCall reflexFillProg s (.bin 16 .lt (some IntTy.u32) 12 13) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 n) (v := .int IntTy.i32 1)
        · exact h12
        · exact h13
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hin]
      have hbr : StepCall reflexFillProg u1 (.branch 16 2 3) (.jump 2) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall reflexFillProg s (reflexFillFunc.block 1) (.jump 2) u1 := by
        rw [fillFunc_eq1]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hcnt : fillCount P2 p2o n wind eps i + 1 < 2 ^ 32 := by
        have := fillCount_le P2 p2o n wind eps i
        omega
      have hlenR : (fillR R ro P2 p2o n wind eps i).length = R.length :=
        fillR_length R ro P2 p2o n wind eps hRl i (by omega)
      obtain ⟨v1, hrun, hRv, hothv, h12v, h14v, h13v, h40v, h41v, h81v, h89v, h66v, h67v, hrov⟩ :=
        fill_step u1 nb no pb po p2b p2o rb ro n i (fillCount P2 p2o n wind eps i) wind eps
          N P P2 (fillR R ro P2 p2o n wind eps i)
          (by simpa [u1, Locals.upd] using h40) (by simpa [u1, Locals.upd] using h41)
          (by simpa [u1, Locals.upd] using h12) (by simpa [u1, Locals.upd] using h13)
          (by simpa [u1, Locals.upd] using h14)
          (by simpa [u1, Locals.upd] using h81) (by simpa [u1, Locals.upd] using h89)
          (by simpa [u1, Locals.upd] using h66) (by simpa [u1, Locals.upd] using h67)
          (by simpa [u1] using hN) (by simpa [u1] using hP) (by simpa [u1] using hP2)
          (by simpa [u1] using hR)
          hin hn32 hcnt (hcN i hin) (hcP i hin) hp2
          (by rw [hlenR]; exact hRl i hin) (by simpa [u1] using hro)
      have hbody : RunsCall reflexFillProg u1 (reflexFillFunc.block 2) (.jump 1) v1 := by
        rw [fillFunc_eq2]; exact hrun
      have hRv' : v1.mem rb = some (fillR R ro P2 p2o n wind eps (i + 1)) := by
        rw [hRv]; simp [fillR]
      have hotherv : ∀ x, x ≠ rb → v1.mem x = s.mem x := by
        intro x hx; rw [hothv x hx]
      obtain ⟨sF, hrest, hRF, hothF⟩ :=
        ih (i + 1) v1 (by omega) h40v h41v h12v h13v
          (by simpa [fillCount] using h14v) h81v h89v h66v h67v
          (by rw [hotherv nb (Ne.symm hne.1)]; simpa [u1] using hN)
          (by rw [hotherv pb (Ne.symm hne.2.1)]; simpa [u1] using hP)
          (by rw [hotherv p2b (Ne.symm hne.2.2)]; simpa [u1] using hP2)
          hRv' (by rw [hrov]; simpa [u1] using hro)
      refine ⟨sF, BlockRunsCall.jump htest (BlockRunsCall.jump hbody hrest), hRF, ?_⟩
      intro x hx
      rw [hothF x hx, hotherv x hx]

theorem fillCount_eq_zero (P2 : Block) (p2o n wind eps : Nat) :
    ∀ k, (∀ i < k, fillBit P2 p2o n wind eps i = 0) → fillCount P2 p2o n wind eps k = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro h
      simp only [fillCount]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]

end Obj.C0
