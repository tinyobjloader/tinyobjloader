import Obj.C0.EarRing
import Obj.C0.Weaken
import Obj.C0.PolyUnified

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # run2d ring initialisation loop

```
for (i = 0; i < n; i++) { nxt[i] = (i + 1) % n; prv[i] = (i + n - 1) % n; }
```
FlatC loop calling `ringInitStepFunc`; its result is the folded blocks `ringFoldN`/`ringFoldP`. -/

/-- `nxt` block after processing indices `0 .. k-1`. -/
def ringFoldN (N : Block) (no n : Nat) : Nat → Block
  | 0 => N
  | k + 1 => splice (ringFoldN N no n k) (no + k * 4) (encodeLE 4 ((k + 1) % n))

/-- `prv` block after processing indices `0 .. k-1`. -/
def ringFoldP (P : Block) (po n : Nat) : Nat → Block
  | 0 => P
  | k + 1 => splice (ringFoldP P po n k) (po + k * 4) (encodeLE 4 ((k + n - 1) % n))

theorem ringFoldN_length (N : Block) (no n k : Nat) (h : no + k * 4 ≤ N.length) :
    (ringFoldN N no n k).length = N.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h' : no + k * 4 ≤ N.length := by omega
      simp only [ringFoldN]
      rw [splice_length _ _ _ (by rw [ih h']; simp [encodeLE_length]; omega)]
      exact ih h'

theorem ringFoldP_length (P : Block) (po n k : Nat) (h : po + k * 4 ≤ P.length) :
    (ringFoldP P po n k).length = P.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h' : po + k * 4 ≤ P.length := by omega
      simp only [ringFoldP]
      rw [splice_length _ _ _ (by rw [ih h']; simp [encodeLE_length]; omega)]
      exact ih h'

def ringInitLoopFuncAt (fS : Nat) : Func where
  params := #[2, 3, 13]
  entry := 0
  blocks := #[
    [.const 12 (.int IntTy.u32 0), .jump 1].toArray,
    [.bin 16 .lt (some IntTy.u32) 12 13, .branch 16 2 3].toArray,
    ([.call none fS #[2, 3, 12, 13],
      .const 14 (.int IntTy.u32 1),
      .bin 12 .add (some IntTy.u32) 12 14,
      .jump 1] : List Instr).toArray,
    [.ret none].toArray
  ]

theorem ringLoop_eq0 (fS : Nat) : (ringInitLoopFuncAt fS).block 0 = [.const 12 (.int IntTy.u32 0), .jump 1] := rfl
theorem ringLoop_eq1 (fS : Nat) : (ringInitLoopFuncAt fS).block 1 =
    [.bin 16 .lt (some IntTy.u32) 12 13, .branch 16 2 3] := rfl
theorem ringLoop_eq2 (fS : Nat) : (ringInitLoopFuncAt fS).block 2 =
    [.call none fS #[2, 3, 12, 13], .const 14 (.int IntTy.u32 1),
     .bin 12 .add (some IntTy.u32) 12 14, .jump 1] := rfl
theorem ringLoop_eq3 (fS : Nat) : (ringInitLoopFuncAt fS).block 3 = [.ret none] := rfl

theorem ring_step_call_summary (p : Prog) (fS : Nat)
    (hfS : p.getFunc fS = some ringInitStepFunc) (s : State) (nb no pb po : Nat) (N P : Block) (i n : Nat)
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 i))
    (h13 : s.locals 13 = some (.int IntTy.u32 n))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hin : i < n) (hn2 : 2 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : no + i * 4 + 4 ≤ N.length) (hpidx : po + i * 4 + 4 ≤ P.length)
    (hne : nb ≠ pb) (hro : s.ro = false) :
    ∃ sM, StepCall p s (.call none fS #[2, 3, 12, 13]) .normal sM ∧
      sM.mem nb = some (splice N (no + i * 4) (encodeLE 4 ((i + 1) % n))) ∧
      sM.mem pb = some (splice P (po + i * 4) (encodeLE 4 ((i + n - 1) % n))) ∧
      sM.locals = s.locals ∧ sM.ro = s.ro ∧
      (∀ x, x ≠ nb → x ≠ pb → sM.mem x = s.mem x) := by
  let vs : Array Val := #[.ptr nb no, .ptr pb po, .int IntTy.u32 i, .int IntTy.u32 n]
  let frame : State := ⟨frameLocals ringInitStepFunc.params vs, s.mem, s.ro⟩
  have hf2 : frame.locals 2 = some (.ptr nb no) := by
    simp [frame, vs, ringInitStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.ptr pb po) := by
    simp [frame, vs, ringInitStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12 : frame.locals 12 = some (.int IntTy.u32 i) := by
    simp [frame, vs, ringInitStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf13 : frame.locals 13 = some (.int IntTy.u32 n) := by
    simp [frame, vs, ringInitStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hNF, hPF, _, hoth⟩ :=
    ring_init_step_refines p frame nb no pb po N P i n hf2 hf3 hf12 hf13
      (by simpa [frame] using hN) (by simpa [frame] using hP)
      hin hn2 hn31 hnidx hpidx hne (by simpa [frame] using hro)
  have hrun2 : BlockRunsCall p frame ringInitStepFunc 0 (.ret none) sF := hrun
  have hstep := StepCall.callNone (p := p) (f := fS)
    (args := #[2, 3, 12, 13]) (vs := vs) (fn := ringInitStepFunc) (v := none) (s' := sF)
    (by simp [readArgs, vs, h2, h3, h12, h13]) hfS rfl hrun2
  refine ⟨{ s with mem := sF.mem }, hstep, ?_, ?_, rfl, rfl, ?_⟩
  · simpa using hNF
  · simpa using hPF
  · intro x hxn hxp
    simpa [frame] using hoth x hxn hxp

theorem ring_loop_build
    (p : Prog) (fS : Nat) (hfS : p.getFunc fS = some ringInitStepFunc)
    (m n i : Nat) (s : State) (nb no pb po : Nat) (N P : Block)
    (hm : i + m = n) (hn2 : 2 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : no + n * 4 ≤ N.length) (hpidx : po + n * 4 ≤ P.length)
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 i))
    (h13 : s.locals 13 = some (.int IntTy.u32 n))
    (hN : s.mem nb = some (ringFoldN N no n i))
    (hP : s.mem pb = some (ringFoldP P po n i))
    (hne : nb ≠ pb) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall p s (ringInitLoopFuncAt fS) 1 (.ret none) sF ∧
      sF.mem nb = some (ringFoldN N no n n) ∧
      sF.mem pb = some (ringFoldP P po n n) ∧
      (∀ x, x ≠ nb → x ≠ pb → sF.mem x = s.mem x) := by
  induction m generalizing i s with
  | zero =>
      have hi : i = n := by omega
      subst hi
      let u1 : State := { s with locals := s.locals.upd 16 (.int IntTy.i32 0) }
      have hlt : StepCall p s (.bin 16 .lt (some IntTy.u32) 12 13) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 i) (v := .int IntTy.i32 0)
        · exact h12
        · exact h13
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
      have hbr : StepCall p u1 (.branch 16 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall p s ((ringInitLoopFuncAt fS).block 1) (.jump 3) u1 := by
        rw [ringLoop_eq1 fS]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hret : StepCall p u1 (.ret none) (.ret none) u1 := StepCall.lift StepF.retNone
      have hrr : RunsCall p u1 ((ringInitLoopFuncAt fS).block 3) (.ret none) u1 := by
        rw [ringLoop_eq3 fS]
        exact RunsCall.stop hret (by simp)
      refine ⟨u1, BlockRunsCall.jump htest (BlockRunsCall.ret hrr), ?_, ?_, ?_⟩
      · simpa [u1] using hN
      · simpa [u1] using hP
      · intro x _ _; rfl
  | succ m ih =>
      have hin : i < n := by omega
      let u1 : State := { s with locals := s.locals.upd 16 (.int IntTy.i32 1) }
      have hlt : StepCall p s (.bin 16 .lt (some IntTy.u32) 12 13) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 n) (v := .int IntTy.i32 1)
        · exact h12
        · exact h13
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hin]
      have hbr : StepCall p u1 (.branch 16 2 3) (.jump 2) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall p s ((ringInitLoopFuncAt fS).block 1) (.jump 2) u1 := by
        rw [ringLoop_eq1 fS]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hlenN : (ringFoldN N no n i).length = N.length := ringFoldN_length N no n i (by omega)
      have hlenP : (ringFoldP P po n i).length = P.length := ringFoldP_length P po n i (by omega)
      obtain ⟨v1, hcall, hN1, hP1, hloc1, hro1, hoth1⟩ :=
        ring_step_call_summary p fS hfS u1 nb no pb po (ringFoldN N no n i) (ringFoldP P po n i) i n
          (by simpa [u1, Locals.upd] using h2) (by simpa [u1, Locals.upd] using h3)
          (by simpa [u1, Locals.upd] using h12) (by simpa [u1, Locals.upd] using h13)
          (by simpa [u1] using hN) (by simpa [u1] using hP)
          hin hn2 hn31 (by rw [hlenN]; omega) (by rw [hlenP]; omega) hne (by simpa [u1] using hro)
      let w1 : State := { v1 with locals := v1.locals.upd 14 (.int IntTy.u32 1) }
      let w2 : State := { w1 with locals := w1.locals.upd 12 (.int IntTy.u32 (i + 1)) }
      have hc14 : StepCall p v1 (.const 14 (.int IntTy.u32 1)) .normal w1 :=
        StepCall.lift StepF.const
      have hadd : StepCall p w1 (.bin 12 .add (some IntTy.u32) 12 14) .normal w2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (i + 1))
        · change v1.locals 12 = some (.int IntTy.u32 i)
          rw [hloc1]
          simpa [u1, Locals.upd] using h12
        · simp [w1, Locals.upd]
        · exact u32_add_eval i 1 (i + 1) rfl (by omega)
      have hj : StepCall p w2 (.jump 1) (.jump 1) w2 := StepCall.lift StepF.jump
      have hbody : RunsCall p u1 ((ringInitLoopFuncAt fS).block 2) (.jump 1) w2 := by
        rw [ringLoop_eq2 fS]
        exact RunsCall.step hcall (RunsCall.step hc14 (RunsCall.step hadd
          (RunsCall.stop hj (by simp))))
      have hNw : w2.mem nb = some (ringFoldN N no n (i + 1)) := by
        rw [show w2.mem = v1.mem by simp [w2, w1]]
        rw [hN1]; simp [ringFoldN]
      have hPw : w2.mem pb = some (ringFoldP P po n (i + 1)) := by
        rw [show w2.mem = v1.mem by simp [w2, w1]]
        rw [hP1]; simp [ringFoldP]
      have hl2 : w2.locals 2 = some (.ptr nb no) := by
        rw [show w2.locals 2 = v1.locals 2 by simp [w2, w1, Locals.upd]]
        rw [hloc1]; simpa [u1, Locals.upd] using h2
      have hl3 : w2.locals 3 = some (.ptr pb po) := by
        rw [show w2.locals 3 = v1.locals 3 by simp [w2, w1, Locals.upd]]
        rw [hloc1]; simpa [u1, Locals.upd] using h3
      have hl13 : w2.locals 13 = some (.int IntTy.u32 n) := by
        rw [show w2.locals 13 = v1.locals 13 by simp [w2, w1, Locals.upd]]
        rw [hloc1]; simpa [u1, Locals.upd] using h13
      have hrow : w2.ro = false := by
        rw [show w2.ro = v1.ro by rfl, hro1]; simpa [u1] using hro
      obtain ⟨sF, hrest, hNF, hPF, hothF⟩ :=
        ih (i + 1) w2 (by omega) hl2 hl3 (by simp [w2, Locals.upd]) hl13 hNw hPw hrow
      refine ⟨sF, BlockRunsCall.jump htest (BlockRunsCall.jump hbody hrest), hNF, hPF, ?_⟩
      intro x hxn hxp
      rw [hothF x hxn hxp]
      have hv1 : w2.mem x = v1.mem x := by simp [w2, w1]
      rw [hv1, hoth1 x hxn hxp]

/-! ### Facts about the initialised ring -/

theorem ringFoldN_cell (N : Block) (no n : Nat) (hn32 : n < 2 ^ 32) (hn : 0 < n) :
    ∀ k q, q < k → no + k * 4 ≤ N.length →
      Cell (ringFoldN N no n k) (no + q * 4) 4 ((q + 1) % n) := by
  intro k
  induction k with
  | zero => intro q hq; omega
  | succ k ih =>
      intro q hq hlen
      have hlenk : (ringFoldN N no n k).length = N.length := ringFoldN_length N no n k (by omega)
      simp only [ringFoldN]
      by_cases hqk : q = k
      · subst hqk
        have hv : (q + 1) % n < 256 ^ 4 := by
          have h1 := Nat.mod_lt (q + 1) hn
          have e4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
          rw [e4]; omega
        exact cell_splice_same _ _ _ _ (by rw [hlenk]; omega) hv
      · have hqlt : q < k := by omega
        exact cell_splice_other _ _ _ _ _ _
          (by rw [hlenk]; simp [encodeLE_length]; omega)
          (ih q hqlt (by omega)) (Or.inl (by omega))

theorem ringFoldP_cell (P : Block) (po n : Nat) (hn32 : n < 2 ^ 32) (hn : 0 < n) :
    ∀ k q, q < k → po + k * 4 ≤ P.length →
      Cell (ringFoldP P po n k) (po + q * 4) 4 ((q + n - 1) % n) := by
  intro k
  induction k with
  | zero => intro q hq; omega
  | succ k ih =>
      intro q hq hlen
      have hlenk : (ringFoldP P po n k).length = P.length := ringFoldP_length P po n k (by omega)
      simp only [ringFoldP]
      by_cases hqk : q = k
      · subst hqk
        have hv : (q + n - 1) % n < 256 ^ 4 := by
          have h1 := Nat.mod_lt (q + n - 1) hn
          have e4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
          rw [e4]; omega
        exact cell_splice_same _ _ _ _ (by rw [hlenk]; omega) hv
      · have hqlt : q < k := by omega
        exact cell_splice_other _ _ _ _ _ _
          (by rw [hlenk]; simp [encodeLE_length]; omega)
          (ih q hqlt (by omega)) (Or.inl (by omega))

/-- After the loop, `nxt[q] = (q+1) % n`. -/
theorem ringFold_nxtCell (N : Block) (no n : Nat) (hn32 : n < 2 ^ 32) (hn : 0 < n)
    (hlen : no + n * 4 ≤ N.length) (q : Nat) (hq : q < n) :
    nxtCell (ringFoldN N no n n) no q = (q + 1) % n :=
  nxtCell_eq_of_cell _ no q _ (ringFoldN_cell N no n hn32 hn n q hq hlen)

/-- Walking the initialised ring from `0` visits `0, 1, 2, ...`. -/
theorem ringFold_iterN (N : Block) (no n : Nat) (hn32 : n < 2 ^ 32) (hn : 0 < n)
    (hlen : no + n * 4 ≤ N.length) :
    ∀ j s, s < n → iterN (nxtCell (ringFoldN N no n n) no) j s = (s + j) % n := by
  intro j
  induction j with
  | zero => intro s hs; simp [iterN, Nat.mod_eq_of_lt hs]
  | succ j ih =>
      intro s hs
      simp only [iterN]
      rw [ih s hs]
      have hlt : (s + j) % n < n := Nat.mod_lt _ hn
      rw [ringFold_nxtCell N no n hn32 hn hlen _ hlt]
      rw [Nat.add_mod ((s + j) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]

/-- Everything the ear loop assumed about the ring (`prev`, `d`, `cc`, the walk
hypotheses `hwalkC`/`hwalkNC`, the first-hit time `ksC`), derived from the ring
initialisation for `n >= 5`. -/
theorem ring_init_facts (N P : Block) (no po n : Nat) (hn5 : 5 ≤ n) (hn32 : n < 2 ^ 32)
    (hN : no + n * 4 ≤ N.length) (hP : po + n * 4 ≤ P.length) :
    let N' := ringFoldN N no n n
    let P' := ringFoldP P po n n
    nxtCell P' po 0 = n - 1 ∧ nxtCell N' no 0 = 1 ∧ nxtCell N' no 1 = 2 ∧
    nxtCell N' no 2 = 3 ∧
    FirstHit N' no n (nxtCell N' no 1) (n - 1) (n - 3) ∧
    (∀ j ≤ n - 3 + 1, iterN (nxtCell N' no) j 0 ≠ n - 1) ∧
    (∀ j ≤ n - 3 + 1, iterN (nxtCell N' no) j 0 < n) := by
  intro N' P'
  have hn : 0 < n := by omega
  have hit := ringFold_iterN N no n hn32 hn hN
  have hnx := ringFold_nxtCell N no n hn32 hn hN
  have hP0 : nxtCell P' po 0 = n - 1 := by
    have := nxtCell_eq_of_cell P' po 0 ((0 + n - 1) % n)
      (by simpa using ringFoldP_cell P po n hn32 hn n 0 (by omega) hP)
    rw [this]
    have : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    exact this
  have h0 : nxtCell N' no 0 = 1 := by
    rw [hnx 0 (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : nxtCell N' no 1 = 2 := by
    rw [hnx 1 (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : nxtCell N' no 2 = 3 := by
    rw [hnx 2 (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hP0, h0, h1, h2, ?_, ?_, ?_⟩
  · rw [h1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hit (n - 3) 2 (by omega)]
      rw [show 2 + (n - 3) = n - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · intro j hj
      rw [hit j 2 (by omega)]
      intro heq
      have : (2 + j) % n = 2 + j := Nat.mod_eq_of_lt (by omega)
      omega
    · intro j hj
      rw [hit j 2 (by omega)]
      exact Nat.mod_lt _ hn
  · intro j hj
    rw [hit j 0 (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j hj
    rw [hit j 0 (by omega), Nat.zero_add]
    exact Nat.mod_lt _ hn

end Obj.C0
