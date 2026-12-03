import Obj.C0.ProjectPrefix
import Obj.C0.CoordMaxLoop
import Obj.C0.Newell

set_option linter.unusedSimpArgs false

namespace Obj.C0

open Obj.C0.Gen

def ppmNewellInitList : List Instr :=
  [.const 3 (.int IntTy.u32 0),
   .const 4 (.f64 0),
   .const 5 (.f64 0),
   .const 6 (.f64 0),
   .jump 4]

def ppmNewellTestList : List Instr :=
  [.bin 7 .lt (some IntTy.u32) 3 1, .branch 7 5 6]

def ppmNewellTail : List Instr :=
  [.const 45 (.int IntTy.u32 1),
   .bin 3 .add (some IntTy.u32) 3 45,
   .jump 4]

def ppmNewellBody : List Instr :=
  newellIndexBody ++ newellLoadA ++ newellLoadB ++ newellArith ++ ppmNewellTail

theorem ppm_newell_tail_refines
    (s : State) (k : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (hro : s.ro = false) :
    ∃ sF : State, RunsCall prog s ppmNewellTail (.jump 4) sF ∧
      sF.locals 3 = some (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) ∧
      sF.mem = s.mem ∧
      sF.ro = s.ro ∧
      (∀ r, r ≠ 3 → r ≠ 45 → sF.locals r = s.locals r) := by
  let s1 : State := { s with locals := s.locals.upd 45 (.int IntTy.u32 1) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
  have hc : StepCall prog s (.const 45 (.int IntTy.u32 1)) .normal s1 := StepCall.lift StepF.const
  have hadd : StepCall prog s1 (.bin 3 .add (some IntTy.u32) 3 45) .normal s2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
    · simpa [s1, Locals.upd] using h3
    · simp [s1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hret : StepCall prog s2 (.jump 4) (.jump 4) s2 := StepCall.lift (StepF.jump (target := 4))
  refine ⟨s2, RunsCall.step hc (RunsCall.step hadd (RunsCall.stop hret (by simp))), ?_, ?_, ?_, ?_⟩
  · simp [s2, s1, Locals.upd]
  · simp [s2, s1]
  · simp [s2, s1]
  · intro r hr3 hr45
    simp [s2, s1, Locals.upd, hr3, hr45]

def projectPrefixMax : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    #[
      .field 46 0 0,
      .load 47 (.f32) 46,
      .fcast 48 .f64 47,
      .field 49 0 4,
      .load 50 (.f32) 49,
      .fcast 51 .f64 50,
      .field 52 0 8,
      .load 53 (.f32) 52,
      .fcast 54 .f64 53,
      .const 55 (.f64 0),
      .call (some 56) 12 #[0, 1],
      .jump 1
    ],
    #[
      .const 17 (.int IntTy.u32 4),
      .bin 18 .band (some IntTy.u32) 2 17,
      .branch 18 2 3
    ],
    #[
      .field 19 3 0,
      .load 4 .f32 19,
      .fcast 4 .f64 4,
      .field 19 3 4,
      .load 5 .f32 19,
      .fcast 5 .f64 5,
      .field 19 3 8,
      .load 6 .f32 19,
      .fcast 6 .f64 6,
      .jump 6
    ],
    ppmNewellInitList.toArray,
    ppmNewellTestList.toArray,
    ppmNewellBody.toArray,
    #[
      .ret none
    ]
  ]

theorem ppmNewellBlock0 : projectPrefixMax.block 3 = ppmNewellInitList := rfl
theorem ppmNewellBlock1 : projectPrefixMax.block 4 = ppmNewellTestList := rfl
theorem ppmNewellBlock2 : projectPrefixMax.block 5 = ppmNewellBody := rfl
theorem ppmNewellBody_eq : projectPrefixMax.block 5 = ppmNewellBody := rfl
theorem ppmNewellBlock3 : projectPrefixMax.block 6 = [.ret none] := rfl

inductive NewellLoopP (P : Block) (pb po n : Nat) :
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
      NewellLoopP P pb po n k nx ny nz s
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
      (hrunBody : RunsCall prog (nwTestState s) ppmNewellBody (.jump 4) sB)
      (next : NewellLoopP P pb po n (k + 1)
        (nwAdd nx (newellContributionX P po k n))
        (nwAdd ny (newellContributionY P po k n))
        (nwAdd nz (newellContributionZ P po k n)) sB) :
      NewellLoopP P pb po n k nx ny nz s

theorem ppm_newell_sound {P : Block} {pb po n k nx ny nz : Nat} {s : State}
    (h : NewellLoopP P pb po n k nx ny nz s) :
    ∃ sF : State, BlockRunsCall prog s projectPrefixMax 4 (.ret none) sF ∧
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
      have hbr : StepCall prog u1 (.branch 7 5 6) (.jump 6) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have hret : StepCall prog u1 (.ret none) (.ret none) u1 :=
        StepCall.lift StepF.retNone
      have hrun1 : RunsCall prog s ppmNewellTestList (.jump 6) u1 := by
        unfold ppmNewellTestList
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hrun1b : RunsCall prog s (projectPrefixMax.block 4) (.jump 6) u1 := by
        simpa [ppmNewellBlock1] using hrun1
      have hrun3 : RunsCall prog u1 [.ret none] (.ret none) u1 := by
        exact RunsCall.stop hret (by simp)
      refine ⟨u1, BlockRunsCall.jump (s := s) (l := 4) (l' := 6) (s' := u1)
        hrun1b
        (BlockRunsCall.ret (s := u1) (l := 6)
          (by simpa [ppmNewellBlock3.symm] using hrun3)), ?_, ?_, ?_, ?_⟩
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
      have hbr : StepCall prog uA (.branch 7 5 6) (.jump 5) uA := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [uA, nwTestState, Locals.upd]
        · simp [Memory.truthy]
      have hrun1 : RunsCall prog s ppmNewellTestList (.jump 5) uA := by
        unfold ppmNewellTestList
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hrun1b : RunsCall prog s (projectPrefixMax.block 4) (.jump 5) uA := by
        simpa [ppmNewellBlock1] using hrun1
      have hrunBodyb : RunsCall prog uA (projectPrefixMax.block 5) (.jump 4) sB := by
        simpa [ppmNewellBody_eq] using hrunBody
      refine ⟨sF, BlockRunsCall.jump (s := s) (l := 4) (l' := 5) (s' := uA)
        hrun1b
        (BlockRunsCall.jump (s := uA) (l := 5) (l' := 4) (s' := sB)
          hrunBodyb
          hF), hloc4, hloc5, hloc6, ?_⟩
      simpa [hsBmem] using hmem

theorem ppm_newell_build (m : Nat) :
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
      NewellLoopP P pb po n k (newellFoldX P po n k 0)
        (newellFoldY P po n k 0) (newellFoldZ P po n k 0) s := by
  induction m with
  | zero =>
      intro k n s pb po P hm hn32 hprod h0 h1 h3 h4 h5 h6 hP hlen hk hro
      have hk0 : k = n := by omega
      exact NewellLoopP.done h1 h3 h4 h5 h6 hk0 rfl rfl rfl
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
        have hTailProp := ppm_newell_tail_refines sA k h3A hroA
        have ⟨sB, hTail⟩ := hTailProp
        have hrunTail : RunsCall prog sA ppmNewellTail (.jump 4) sB := hTail.1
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
        have hrunBody : RunsCall prog uA ppmNewellBody (.jump 4) sB :=
          RunsCall.append_normal hrunIdx <|
          RunsCall.append_normal hrunLoad <|
          RunsCall.append_normal hrunArith hrunTail
        have nextProof := ih (k + 1) n sB pb po P (by omega) hn32 hprod
          h0B h1B h3B' h4B h5B h6B
          (by rw [hmemB'']; exact hP) hlen (by omega) hroB
        refine NewellLoopP.step h0 h1 h3 h4 h5 h6 hP hlen hprod hro hklt
          rfl rfl rfl
          (by exact h0B) (by exact h1B) (by exact h3B') (by exact h4B)
          (by exact h5B) (by exact h6B) (by exact hmemB') (by exact hroB)
          hrunBody nextProof
      · have hk0 : k = n := by omega
        exact NewellLoopP.done h1 h3 (by simpa [hk0] using h4)
          (by simpa [hk0] using h5) (by simpa [hk0] using h6) hk0 rfl rfl rfl

theorem ppm_newell_complete
    (s : State) (pb po n : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 12 * n ≤ P.length)
    (hro : s.ro = false) :
    ∃ sF : State, BlockRunsCall prog s projectPrefixMax 3 (.ret none) sF ∧
      sF.locals 4 = some (.f64 (newellFoldX P po n n 0)) ∧
      sF.locals 5 = some (.f64 (newellFoldY P po n n 0)) ∧
      sF.locals 6 = some (.f64 (newellFoldZ P po n n 0)) ∧
      sF.mem = s.mem := by
  let s1 : State := { locals := (((s.locals.upd 3 (.int IntTy.u32 0)).upd 4 (.f64 0)).upd 5 (.f64 0)).upd 6 (.f64 0), mem := s.mem, ro := s.ro }
  have hrun0 : RunsCall prog s ppmNewellInitList (.jump 4) s1 := by
    unfold ppmNewellInitList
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
    have hj : StepCall prog s1 (.jump 4) (.jump 4) s1 := StepCall.lift (StepF.jump (target := 4))
    exact RunsCall.step hc3 (RunsCall.step hc4 (RunsCall.step hc5
      (RunsCall.step hc6 (RunsCall.stop hj (by simp)))))
  have hloop : NewellLoopP P pb po n 0 0 0 0 s1 :=
    ppm_newell_build (n - 0) 0 n s1 pb po P rfl hn32 hprod
      (by simp [s1, Locals.upd, h0]) (by simp [s1, Locals.upd, h1])
      (by simp [s1, Locals.upd]) (by rfl) (by rfl) (by rfl) hP hlen (by omega) hro
  obtain ⟨sF, hF, hloc4, hloc5, hloc6, hmem⟩ := ppm_newell_sound hloop
  have hrun0b : RunsCall prog s (projectPrefixMax.block 3) (.jump 4) s1 := by
    simpa [ppmNewellBlock0] using hrun0
  refine ⟨sF, BlockRunsCall.jump (s := s) (l := 3) (l' := 4) (s' := s1)
    hrun0b hF, hloc4, hloc5, hloc6, ?_⟩
  simpa [s1] using hmem




theorem project_prefix_max_given_refines
    (s : State) (pb po flags : Nat) (gn : Nat) (P Q : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h2 : s.locals 2 = some (.int IntTy.u32 flags))
    (h3 : s.locals 3 = some (.ptr gn 0))  -- given_normal base (simplified)
    (hP : s.mem pb = some P)
    (hgn : s.mem gn = some Q)
    (hlenP : po + 12 ≤ P.length)
    (hlenQ : 12 ≤ Q.length)
    (hband : flags &&& 4 ≠ 0)
    (hro : s.ro = false) :
    let q0 := pf64 Q 0 0
    let q1 := pf64 Q 0 4
    let q2 := pf64 Q 0 8
    ∃ sF : State, BlockRunsCall prog s projectPrefixMax 1 (.ret none) sF ∧
      sF.locals 4 = some (.f64 q0) ∧
      sF.locals 5 = some (.f64 q1) ∧
      sF.locals 6 = some (.f64 q2) ∧
      sF.mem = s.mem := by
  dsimp only
  have hlen4 : 4 ≤ Q.length := by omega
  have hlen8 : 8 ≤ Q.length := by omega
  have hlen12 : 12 ≤ Q.length := hlenQ
  let u1 : State := { s with locals := s.locals.upd 17 (.int IntTy.u32 4) }
  let u2 : State := { u1 with locals := u1.locals.upd 18 (.int IntTy.u32 (flags &&& 4)) }
  let sA : State := { u2 with locals := u2.locals.upd 19 (.ptr gn 0) }
  let sB : State := { sA with locals := sA.locals.upd 4 (.f32 (pf32 Q 0 0)) }
  let sC : State := { sB with locals := sB.locals.upd 4 (.f64 (pf64 Q 0 0)) }
  let sD : State := { sC with locals := sC.locals.upd 19 (.ptr gn 4) }
  let sE : State := { sD with locals := sD.locals.upd 5 (.f32 (pf32 Q 0 4)) }
  let sF : State := { sE with locals := sE.locals.upd 5 (.f64 (pf64 Q 0 4)) }
  let sG : State := { sF with locals := sF.locals.upd 19 (.ptr gn 8) }
  let sH : State := { sG with locals := sG.locals.upd 6 (.f32 (pf32 Q 0 8)) }
  let sI : State := { sH with locals := sH.locals.upd 6 (.f64 (pf64 Q 0 8)) }
  have hc : StepCall prog s (.const 17 (.int IntTy.u32 4)) .normal u1 := StepCall.lift StepF.const
  have hb : StepCall prog u1 (.bin 18 .band (some IntTy.u32) 2 17) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 4)
      (v := .int IntTy.u32 (flags &&& 4))
    · simpa [u1, Locals.upd] using h2
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  have hbr : StepCall prog u2 (.branch 18 2 3) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.u32 (flags &&& 4)) (b := true)
    · simp [u2, u1, Locals.upd]
    · simp [Memory.truthy, hband]
  have hf0 : StepCall prog u2 (.field 19 3 0) .normal sA := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr gn 0) (p' := .ptr gn 0)
    · simpa [u2, u1, Locals.upd] using h3
    · dsimp [sA, u2, u1]
      simp [Memory.ptrAddN, hgn, hlenQ]
  have hl0 : StepCall prog sA (.load 4 .f32 19) .normal sB := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr gn 0) (v := .f32 (pf32 Q 0 0))
    · simp [sB, sA, u2, u1, Locals.upd]
    · have hmemgn : sA.mem gn = some Q := by dsimp [sA, u2, u1]; exact hgn
      simp [Memory.load, readBytes, pf32, hmemgn, hlen4]
  have hc0 : StepCall prog sB (.fcast 4 .f64 4) .normal sC := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 Q 0 0)) (v := .f64 (pf64 Q 0 0))
    · simp [sC, sB, sA, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf1 : StepCall prog sC (.field 19 3 4) .normal sD := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr gn 0) (p' := .ptr gn 4)
    · simpa [sC, sB, sA, u2, u1, Locals.upd] using h3
    · simp [Memory.ptrAddN, hgn, hlenQ, sC, sB, sA, u2, u1]; omega
  have hl1 : StepCall prog sD (.load 5 .f32 19) .normal sE := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr gn 4) (v := .f32 (pf32 Q 0 4))
    · simp [sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [sD, sC, sB, sA, u2, u1, Memory.load, readBytes, pf32, hgn, hlen8]
  have hc1 : StepCall prog sE (.fcast 5 .f64 5) .normal sF := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 Q 0 4)) (v := .f64 (pf64 Q 0 4))
    · simp [sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf2 : StepCall prog sF (.field 19 3 8) .normal sG := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr gn 0) (p' := .ptr gn 8)
    · simpa [sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd] using h3
    · simp [Memory.ptrAddN, hgn, hlen8, sG, sF, sE, sD, sC, sB, sA, u2, u1]
  have hl2 : StepCall prog sG (.load 6 .f32 19) .normal sH := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr gn 8) (v := .f32 (pf32 Q 0 8))
    · simp [sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [sG, sF, sE, sD, sC, sB, sA, u2, u1, Memory.load, readBytes, pf32, hgn, hlen12]
  have hc2 : StepCall prog sH (.fcast 6 .f64 6) .normal sI := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 Q 0 8)) (v := .f64 (pf64 Q 0 8))
    · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hjmp : StepCall prog sI (.jump 6) (.jump 6) sI := StepCall.lift (StepF.jump (target := 6))
  have hrun0 : RunsCall prog s (projectPrefixMax.block 1) (.jump 2) u2 := by
    unfold projectPrefixMax
    exact RunsCall.step hc (RunsCall.step hb (RunsCall.stop hbr (by simp)))
  have hrun1 : RunsCall prog u2 (projectPrefixMax.block 2) (.jump 6) sI := by
    unfold projectPrefixMax
    exact RunsCall.step hf0 (RunsCall.step hl0 (RunsCall.step hc0
      (RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.step hc1
      (RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc2
      (RunsCall.stop hjmp (by simp))))))))))
  refine ⟨sI, BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := u2)
    (by simpa [projectPrefixMax] using hrun0)
    (BlockRunsCall.jump (s := u2) (l := 2) (l' := 6) (s' := sI)
      (by simpa [projectPrefixMax] using hrun1)
      (BlockRunsCall.ret (s := sI) (l := 6)
        (RunsCall.stop (StepCall.lift StepF.retNone) (by simp) : RunsCall prog sI (projectPrefixMax.block 6) (.ret none) sI))), ?_, ?_, ?_, ?_⟩
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1, Locals.upd]
  · simp [sI, sH, sG, sF, sE, sD, sC, sB, sA, u2, u1]





open Obj.C0.Gen


theorem project_prefix_max_refines
    (FO : FloatOrder)
    (s : State) (pb po n flags gn : Nat) (P Q : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h2 : s.locals 2 = some (.int IntTy.u32 flags))
    (h3 : s.locals 3 = some (.ptr gn 0))
    (hP : s.mem pb = some P)
    (hgn : s.mem gn = some Q)
    (hlenP : po + 12 * n ≤ P.length)
    (hlenPprefix : po + 12 ≤ P.length)
    (hlenCM : po + 4 * scanLimit n ≤ P.length)
    (hlenQ : 12 ≤ Q.length)
    (hn : 1 ≤ n)
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (hro : s.ro = false) :
    ∃ sP sF, RunsCall prog s (projectPrefixMax.block 0) (.jump 1) sP ∧
      BlockRunsCall prog sP projectPrefixMax 1 (.ret none) sF ∧
      sP.locals 46 = some (.ptr pb po) ∧
      sP.locals 48 = some (.f64 (pf64 P po 0)) ∧
      sP.locals 51 = some (.f64 (pf64 P po 4)) ∧
      sP.locals 54 = some (.f64 (pf64 P po 8)) ∧
      sP.locals 55 = some (.f64 0) ∧
      sP.locals 56 = some (.f64 (cmMax P po (scanLimit n))) ∧
      (if flags &&& 4 ≠ 0 then
         sF.locals 4 = some (.f64 (pf64 Q 0 0)) ∧
         sF.locals 5 = some (.f64 (pf64 Q 0 4)) ∧
         sF.locals 6 = some (.f64 (pf64 Q 0 8))
       else
         sF.locals 4 = some (.f64 (newellFoldX P po n n 0)) ∧
         sF.locals 5 = some (.f64 (newellFoldY P po n n 0)) ∧
         sF.locals 6 = some (.f64 (newellFoldZ P po n n 0))) ∧
      sF.mem = s.mem := by
  let s1 : State := { s with locals := s.locals.upd 46 (.ptr pb po) }
  let s2 : State := { s1 with locals := s1.locals.upd 47 (.f32 (pf32 P po 0)) }
  let s3 : State := { s2 with locals := s2.locals.upd 48 (.f64 (pf64 P po 0)) }
  let s4 : State := { s3 with locals := s3.locals.upd 49 (.ptr pb (po + 4)) }
  let s5 : State := { s4 with locals := s4.locals.upd 50 (.f32 (pf32 P po 4)) }
  let s6 : State := { s5 with locals := s5.locals.upd 51 (.f64 (pf64 P po 4)) }
  let s7 : State := { s6 with locals := s6.locals.upd 52 (.ptr pb (po + 8)) }
  let s8 : State := { s7 with locals := s7.locals.upd 53 (.f32 (pf32 P po 8)) }
  let s9 : State := { s8 with locals := s8.locals.upd 54 (.f64 (pf64 P po 8)) }
  let s10 : State := { s9 with locals := s9.locals.upd 55 (.f64 0) }
  let sP : State := { s10 with locals := s10.locals.upd 56 (.f64 (cmMax P po (scanLimit n))) }
  have hb0 : po + 0 + 4 ≤ P.length := by omega
  have hb4 : po + 4 + 4 ≤ P.length := by omega
  have hb8 : po + 8 + 4 ≤ P.length := by omega
  have hf1 : StepCall prog s (.field 46 0 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb po)
    · exact h0
    · simp [Memory.ptrAddN, hP, hlenPprefix]
      omega
  have hl1 : StepCall prog s1 (.load 47 .f32 46) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb po) (v := .f32 (pf32 P po 0))
    · simp [s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s1, hP, hb0]
  have hc1 : StepCall prog s2 (.fcast 48 .f64 47) .normal s3 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 0)) (v := .f64 (pf64 P po 0))
    · simp [s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf2 : StepCall prog s3 (.field 49 0 4) .normal s4 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 4))
    · simpa [s3, s2, s1, Locals.upd] using h0
    · simp [s3, s2, s1, Memory.ptrAddN, hP, hlenPprefix]
      omega
  have hl2 : StepCall prog s4 (.load 50 .f32 49) .normal s5 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 4)) (v := .f32 (pf32 P po 4))
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s4, s3, s2, s1, hP, hb4]
  have hc2 : StepCall prog s5 (.fcast 51 .f64 50) .normal s6 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 4)) (v := .f64 (pf64 P po 4))
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf3 : StepCall prog s6 (.field 52 0 8) .normal s7 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 8))
    · simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hP, hlenPprefix]
      omega
  have hl3 : StepCall prog s7 (.load 53 .f32 52) .normal s8 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 8)) (v := .f32 (pf32 P po 8))
    · simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s7, s6, s5, s4, s3, s2, s1, hP, hb8]
  have hc3 : StepCall prog s8 (.fcast 54 .f64 53) .normal s9 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po 8)) (v := .f64 (pf64 P po 8))
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hcm : StepCall prog s9 (.const 55 (.f64 0)) .normal s10 := StepCall.lift StepF.const
  have hargs : readArgs s10.locals #[0, 1] = some #[.ptr pb po, .int IntTy.u32 n] := by
    have h0' : s10.locals 0 = s.locals 0 := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    have h1' : s10.locals 1 = s.locals 1 := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    simp [readArgs, h0', h1', h0, h1]
  have hcall : StepCall prog s10 (.call (some 56) 12 #[0, 1]) .normal sP := by
    simpa [sP] using
      tobj_tess_coordmax_call_summary s10 56 0 1 pb po n P FO hargs hn32 hP hlenCM
        (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, hro])
  have hjump : StepCall prog sP (.jump 1) (.jump 1) sP := StepCall.lift (StepF.jump (target := 1))
  have hprefix : RunsCall prog s (projectPrefixMax.block 0) (.jump 1) sP := by
    unfold projectPrefixMax
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.step hc1
      (RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc2
      (RunsCall.step hf3 (RunsCall.step hl3 (RunsCall.step hc3
      (RunsCall.step hcm (RunsCall.step hcall (RunsCall.stop hjump (by simp))))))))))))
  have hsPmem : sP.mem = s.mem := by
    simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
  by_cases hgiven : flags &&& 4 ≠ 0
  · have hgiven_ref := project_prefix_max_given_refines sP pb po flags gn P Q
      (by simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0])
      (by simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h2])
      (by simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h3])
      (by simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hP])
      (by simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hgn])
      (by omega)
      hlenQ
      hgiven
      (by simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro])
    obtain ⟨sF, hF, hloc4, hloc5, hloc6, hmemF⟩ := hgiven_ref
    refine ⟨sP, sF, hprefix, hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simpa [hgiven] using And.intro hloc4 (And.intro hloc5 hloc6)
    · rw [hmemF, hsPmem]
  · have : flags &&& 4 = 0 := by omega
    let u0 : State := { sP with locals := sP.locals.upd 17 (.int IntTy.u32 4) }
    let u1 : State := { u0 with locals := u0.locals.upd 18 (.int IntTy.u32 (flags &&& 4)) }
    have hc : StepCall prog sP (.const 17 (.int IntTy.u32 4)) .normal u0 := StepCall.lift StepF.const
    have hb : StepCall prog u0 (.bin 18 .band (some IntTy.u32) 2 17) .normal u1 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 4)
        (v := .int IntTy.u32 (flags &&& 4))
      · simpa [u0, Locals.upd, sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1] using
          (by simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h2] : sP.locals 2 = some (.int IntTy.u32 flags))
      · simp [u0, Locals.upd]
      · simp [Memory.evalBin, IntTy.u32]
    have hbr : StepCall prog u1 (.branch 18 2 3) (.jump 3) u1 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.u32 (flags &&& 4)) (b := false)
      · simp [u1, u0, Locals.upd]
      · simp [Memory.truthy, this]
    have hrun1 : RunsCall prog sP (projectPrefixMax.block 1) (.jump 3) u1 := by
      unfold projectPrefixMax
      exact RunsCall.step hc (RunsCall.step hb (RunsCall.stop hbr (by simp)))
    have hcomplete := ppm_newell_complete u1 pb po n P
      (by simp [u1, u0, sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0])
      (by simp [u1, u0, sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h1])
      hn32
      hprod
      (by simp [u1, u0, sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hP])
      hlenP
      (by simp [u1, u0, sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro])
    obtain ⟨sF, hF, hloc4, hloc5, hloc6, hmemF⟩ := hcomplete
    refine ⟨sP, sF, hprefix, BlockRunsCall.jump hrun1 hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [sP, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · have : flags &&& 4 = 0 := this
      simpa [this] using And.intro hloc4 (And.intro hloc5 hloc6)
    · rw [hmemF, hsPmem]

end Obj.C0
