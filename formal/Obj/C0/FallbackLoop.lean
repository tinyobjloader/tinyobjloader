import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Full fallback p2d fill loop

Wraps `fallbackIter` as a function call and iterates `k = 0 .. n-1`,
using program-extension weakening to lift the iteration proof.
-/

def bboxProg3 : Prog := bboxProg2 ++ #[fallbackIter]
def fid_fallbackIter : Nat := bboxProg2.size

theorem fb_call_summary (s : State) (pb po wb wo k cx cy cz drop : Nat) (P W : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.int IntTy.u32 drop))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hW : s.mem wb = some W)
    (hlenP : po + 3 * k * 4 + 12 ≤ P.length)
    (hlenW0 : wo + 2 * k * 8 + 8 ≤ W.length)
    (hlenW1 : wo + (2 * k + 1) * 8 + 8 ≤ W.length)
    (hk3 : 3 * k < 2 ^ 32)
    (hk2 : 2 * k < 2 ^ 32)
    (hk2p : 2 * k + 1 < 2 ^ 32)
    (hd : drop < 3)
    (hro : s.ro = false) :
    let x := fbX P po k cx cy cz drop
    let y := fbY P po k cx cy cz drop
    let W1 := splice W (wo + 2 * k * 8) (encodeLE 8 x)
    let W2 := splice W1 (wo + (2 * k + 1) * 8) (encodeLE 8 y)
    ∃ sM, StepCall bboxProg3 s (.call none fid_fallbackIter #[0, 2, 3, 4, 5, 6, 12])
        .normal sM ∧
      sM.mem wb = some W2 ∧
      sM.locals = s.locals ∧
      sM.ro = s.ro ∧
      (∀ b, b ≠ wb → sM.mem b = s.mem b) := by
  dsimp only
  let vs : Array Val := #[.ptr pb po, .ptr wb wo, .f64 cx, .f64 cy, .f64 cz,
    .int IntTy.u32 drop, .int IntTy.u32 k]
  let frame : State := ⟨frameLocals fallbackIter.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr pb po) := by
    simp [frame, vs, fallbackIter, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr wb wo) := by
    simp [frame, vs, fallbackIter, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 cx) := by
    simp [frame, vs, fallbackIter, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 cy) := by
    simp [frame, vs, fallbackIter, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 cz) := by
    simp [frame, vs, fallbackIter, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf6 : frame.locals 6 = some (.int IntTy.u32 drop) := by
    simp [frame, vs, fallbackIter, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12 : frame.locals 12 = some (.int IntTy.u32 k) := by
    simp [frame, vs, fallbackIter, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfP : frame.mem pb = some P := by simp [frame, hP]
  have hfW : frame.mem wb = some W := by simp [frame, hW]
  have hfro : frame.ro = false := by simp [frame, hro]
  obtain ⟨sF, hrun, hmemW, hmemOther⟩ :=
    fb_iter_refines frame pb po wb wo k cx cy cz drop P W
      hf0 hf2 hf3 hf4 hf5 hf6 hf12 hfP hfW hlenP hlenW0 hlenW1 hk3 hk2 hk2p hd hfro
  have hf : bboxProg3.getFunc fid_fallbackIter = some fallbackIter := by
    change (bboxProg2 ++ #[fallbackIter])[bboxProg2.size]? = some fallbackIter
    simp
  have hrun2 : BlockRunsCall bboxProg2 frame fallbackIter 0 (.ret none) sF :=
    blockRunsCall_weaken_append hrun
  have hrun3 : BlockRunsCall bboxProg3 frame fallbackIter 0 (.ret none) sF := by
    change BlockRunsCall (bboxProg2 ++ #[fallbackIter]) frame fallbackIter 0 (.ret none) sF
    exact blockRunsCall_weaken_append hrun2
  have hstep := StepCall.callNone (p := bboxProg3) (f := fid_fallbackIter)
    (args := #[0, 2, 3, 4, 5, 6, 12]) (vs := vs) (fn := fallbackIter) (v := none)
    (s' := sF)
    (by simp [readArgs, vs, h0, h2, h3, h4, h5, h6, h12]) hf rfl
    hrun3
  refine ⟨{ s with mem := sF.mem }, hstep, ?_, rfl, rfl, ?_⟩
  · simpa using hmemW
  · intro b hb
    rw [hmemOther b hb]

/-! Accumulated p2d block after `m` completed iterations (indices 0..m-1). -/
def fbFold (P : Block) (po wo cx cy cz drop : Nat) (m : Nat) (W : Block) : Block :=
  match m with
  | 0 => W
  | m + 1 =>
      let Wp := fbFold P po wo cx cy cz drop m W
      let x := fbX P po m cx cy cz drop
      let y := fbY P po m cx cy cz drop
      let W1 := splice Wp (wo + 2 * m * 8) (encodeLE 8 x)
      splice W1 (wo + (2 * m + 1) * 8) (encodeLE 8 y)

theorem fbFold_length (P : Block) (po wo cx cy cz drop m : Nat) (W : Block)
    (hlen : ∀ j ≤ m,
      wo + 2 * j * 8 + 8 ≤ W.length ∧
      wo + (2 * j + 1) * 8 + 8 ≤ W.length) :
    (fbFold P po wo cx cy cz drop m W).length = W.length := by
  induction m generalizing W with
  | zero => rfl
  | succ m ih =>
      dsimp [fbFold]
      have hlenm : ∀ j ≤ m,
          wo + 2 * j * 8 + 8 ≤ W.length ∧
          wo + (2 * j + 1) * 8 + 8 ≤ W.length := by
        intro j hj
        exact hlen j (by omega)
      have hinnerlen :
          (splice (fbFold P po wo cx cy cz drop m W) (wo + 2 * m * 8)
            (encodeLE 8 (fbX P po m cx cy cz drop))).length = W.length := by
        rw [splice_length (fbFold P po wo cx cy cz drop m W) (wo + 2 * m * 8)
            (encodeLE 8 (fbX P po m cx cy cz drop))]
        · exact ih W hlenm
        · rw [ih W hlenm]
          exact (hlen m (by omega)).1
      have houterlen : wo + (2 * m + 1) * 8 + 8 ≤
          (splice (fbFold P po wo cx cy cz drop m W) (wo + 2 * m * 8)
            (encodeLE 8 (fbX P po m cx cy cz drop))).length := by
        rw [hinnerlen]
        exact (hlen m (by omega)).2
      rw [splice_length
            (splice (fbFold P po wo cx cy cz drop m W) (wo + 2 * m * 8)
              (encodeLE 8 (fbX P po m cx cy cz drop)))
            (wo + (2 * m + 1) * 8) (encodeLE 8 (fbY P po m cx cy cz drop)) houterlen]
      exact hinnerlen

def fbLoopTest : List Instr :=
  [.bin 45 .lt (some IntTy.u32) 12 1, .branch 45 2 3]

def fbLoopTail : List Instr :=
  [.const 46 (.int IntTy.u32 1),
   .bin 12 .add (some IntTy.u32) 12 46,
   .jump 1]

def fbLoopBody : List Instr :=
  [.call none fid_fallbackIter #[0, 2, 3, 4, 5, 6, 12]] ++ fbLoopTail

def fallbackLoop : Func where
  params := #[0, 1, 2, 3, 4, 5, 6]
  entry := 0
  blocks := #[
    [.const 12 (.int IntTy.u32 0), .jump 1].toArray,
    fbLoopTest.toArray,
    fbLoopBody.toArray,
    [.ret none].toArray
  ]

theorem fallbackLoop_eq0 : fallbackLoop.block 0 = [.const 12 (.int IntTy.u32 0), .jump 1] := rfl
theorem fallbackLoop_eq1 : fallbackLoop.block 1 = fbLoopTest := rfl
theorem fallbackLoop_eq2 : fallbackLoop.block 2 = fbLoopBody := rfl
theorem fallbackLoop_eq3 : fallbackLoop.block 3 = [.ret none] := rfl

theorem fb_loop_build
    (m n k : Nat) (s : State) (pb po wb wo cx cy cz drop : Nat) (P W : Block)
    (hk : k + m = n)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.int IntTy.u32 drop))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hP : s.mem pb = some P)
    (hpw : pb ≠ wb)
    (hWk : s.mem wb = some (fbFold P po wo cx cy cz drop k W))
    (hlenP : po + 12 * n ≤ P.length)
    (hlenW : wo + 2 * n * 8 + 8 ≤ W.length)
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (h2n : 2 * n + 1 < 2 ^ 32)
    (hd : drop < 3)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall bboxProg3 s fallbackLoop 1 (.ret none) sF ∧
      sF.mem wb = some (fbFold P po wo cx cy cz drop n W) ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  induction m generalizing s k with
  | zero =>
      have hk0 : k = n := by omega
      let u1 : State := { s with locals := s.locals.upd 45 (.int IntTy.i32 0) }
      have hlt : StepCall bboxProg3 s (.bin 45 .lt (some IntTy.u32) 12 1) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 0)
        · exact h12
        · simpa [u1, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hk0]
      have hbr : StepCall bboxProg3 u1 (.branch 45 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall bboxProg3 s (fallbackLoop.block 1) (.jump 3) u1 := by
        rw [fallbackLoop_eq1]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hret : StepCall bboxProg3 u1 (.ret none) (.ret none) u1 := StepCall.lift StepF.retNone
      have hrunRet : RunsCall bboxProg3 u1 (fallbackLoop.block 3) (.ret none) u1 := by
        rw [fallbackLoop_eq3]
        exact RunsCall.stop hret (by simp)
      refine ⟨u1, BlockRunsCall.jump htest (BlockRunsCall.ret hrunRet), ?_, ?_⟩
      · rw [← hk0]
        simpa [u1] using hWk
      · intro b hb
        simp [u1, hb]
  | succ m ih =>
      have hklt : k < n := by omega
      let u1 : State := { s with locals := s.locals.upd 45 (.int IntTy.i32 1) }
      have hlt : StepCall bboxProg3 s (.bin 45 .lt (some IntTy.u32) 12 1) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 1)
        · exact h12
        · simpa [u1, Locals.upd] using h1
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hklt]
      have hbr : StepCall bboxProg3 u1 (.branch 45 2 3) (.jump 2) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall bboxProg3 s (fallbackLoop.block 1) (.jump 2) u1 := by
        rw [fallbackLoop_eq1]
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hlenPk : po + 3 * k * 4 + 12 ≤ P.length := by omega
      have hlenWk0 : wo + 2 * k * 8 + 8 ≤ W.length := by omega
      have hlenWk1 : wo + (2 * k + 1) * 8 + 8 ≤ W.length := by omega
      obtain ⟨sB, hcall, hmemB, hlocB, hroB, hmemOtherB⟩ :=
        fb_call_summary u1 pb po wb wo k cx cy cz drop P
          (fbFold P po wo cx cy cz drop k W)
          (by simpa [u1, Locals.upd] using h0)
          (by simpa [u1, Locals.upd] using h2)
          (by simpa [u1, Locals.upd] using h3)
          (by simpa [u1, Locals.upd] using h4)
          (by simpa [u1, Locals.upd] using h5)
          (by simpa [u1, Locals.upd] using h6)
          (by simpa [u1, Locals.upd] using h12)
          (by simpa [u1] using hP)
          (by simpa [u1] using hWk)
          hlenPk
          (by
            rw [show (fbFold P po wo cx cy cz drop k W).length = W.length by
              apply fbFold_length
              intro j hj
              constructor <;> omega]
            exact hlenWk0)
          (by
            rw [show (fbFold P po wo cx cy cz drop k W).length = W.length by
              apply fbFold_length
              intro j hj
              constructor <;> omega]
            exact hlenWk1)
          (by omega) (by omega) (by omega) hd
          (by simp [u1, hro])
      let t1 : State := { sB with locals := sB.locals.upd 46 (.int IntTy.u32 1) }
      let t2 : State := { t1 with locals := t1.locals.upd 12 (.int IntTy.u32 (k + 1)) }
      have hc46 : StepCall bboxProg3 sB (.const 46 (.int IntTy.u32 1)) .normal t1 :=
        StepCall.lift StepF.const
      have hadd : StepCall bboxProg3 t1 (.bin 12 .add (some IntTy.u32) 12 46) .normal t2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (k + 1))
        · change sB.locals 12 = some (.int IntTy.u32 k)
          rw [hlocB]
          simpa [u1, Locals.upd] using h12
        · simp [t1, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
          simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using
            wrap_u32_succ k (by omega : k + 1 < 2 ^ 32)
      have hj : StepCall bboxProg3 t2 (.jump 1) (.jump 1) t2 :=
        StepCall.lift (StepF.jump (target := 1))
      have htail : RunsCall bboxProg3 sB fbLoopTail (.jump 1) t2 := by
        unfold fbLoopTail
        exact RunsCall.step hc46 (RunsCall.step hadd (RunsCall.stop hj (by simp)))
      have hrunBody : RunsCall bboxProg3 u1 (fallbackLoop.block 2) (.jump 1) t2 := by
        rw [fallbackLoop_eq2]
        unfold fbLoopBody
        exact RunsCall.append_normal (RunsCall.step hcall RunsCall.nil) htail
      have h12t : t2.locals 12 = some (.int IntTy.u32 (k + 1)) := by simp [t2, Locals.upd]
      have h0t : t2.locals 0 = some (.ptr pb po) := by
        simp [t2, t1, Locals.upd]
        rw [hlocB]
        simpa [u1, Locals.upd] using h0
      have h1t : t2.locals 1 = some (.int IntTy.u32 n) := by
        simp [t2, t1, Locals.upd]
        rw [hlocB]
        simpa [u1, Locals.upd] using h1
      have h2t : t2.locals 2 = some (.ptr wb wo) := by
        simp [t2, t1, Locals.upd]
        rw [hlocB]
        simpa [u1, Locals.upd] using h2
      have h3t : t2.locals 3 = some (.f64 cx) := by
        simp [t2, t1, Locals.upd]
        rw [hlocB]
        simpa [u1, Locals.upd] using h3
      have h4t : t2.locals 4 = some (.f64 cy) := by
        simp [t2, t1, Locals.upd]
        rw [hlocB]
        simpa [u1, Locals.upd] using h4
      have h5t : t2.locals 5 = some (.f64 cz) := by
        simp [t2, t1, Locals.upd]
        rw [hlocB]
        simpa [u1, Locals.upd] using h5
      have h6t : t2.locals 6 = some (.int IntTy.u32 drop) := by
        simp [t2, t1, Locals.upd]
        rw [hlocB]
        simpa [u1, Locals.upd] using h6
      have hPt : t2.mem pb = some P := by
        rw [show t2.mem = sB.mem by simp [t2, t1]]
        rw [hmemOtherB pb hpw]
        simpa [u1] using hP
      have hWt : t2.mem wb = some (fbFold P po wo cx cy cz drop (k + 1) W) := by
        rw [show t2.mem = sB.mem by simp [t2, t1]]
        simpa [fbFold] using hmemB
      have hrot : t2.ro = false := by
        rw [show t2.ro = sB.ro by simp [t2, t1], hroB]
        simp [u1, hro]
      have hk' : (k + 1) + m = n := by omega
      obtain ⟨sF, hrunRest, hmemF, hmemOtherF⟩ :=
        ih (k + 1) t2 hk' h0t h1t h2t h3t h4t h5t h6t h12t hPt hWt hrot
      refine ⟨sF, BlockRunsCall.jump htest (BlockRunsCall.jump hrunBody hrunRest), hmemF, ?_⟩
      intro b hb
      rw [hmemOtherF b hb]
      have htu1 : t2.mem b = u1.mem b := by
        rw [show t2.mem = sB.mem by simp [t2, t1]]
        exact hmemOtherB b hb
      rw [htu1]

theorem fb_loop_refines
    (s : State) (pb po wb wo n cx cy cz drop : Nat) (P W : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.int IntTy.u32 drop))
    (hP : s.mem pb = some P)
    (hW : s.mem wb = some W)
    (hpw : pb ≠ wb)
    (hlenP : po + 12 * n ≤ P.length)
    (hlenW : wo + 2 * n * 8 + 8 ≤ W.length)
    (hn3 : 3 ≤ n)
    (hn32 : n < 2 ^ 32)
    (hprod : 3 * n < 2 ^ 32)
    (h2n : 2 * n + 1 < 2 ^ 32)
    (hd : drop < 3)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall bboxProg3 s fallbackLoop 0 (.ret none) sF ∧
      sF.mem wb = some (fbFold P po wo cx cy cz drop n W) ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) := by
  let u1 : State := { s with locals := s.locals.upd 12 (.int IntTy.u32 0) }
  have hc12 : StepCall bboxProg3 s (.const 12 (.int IntTy.u32 0)) .normal u1 :=
    StepCall.lift StepF.const
  have hj : StepCall bboxProg3 u1 (.jump 1) (.jump 1) u1 :=
    StepCall.lift (StepF.jump (target := 1))
  have hinit : RunsCall bboxProg3 s (fallbackLoop.block 0) (.jump 1) u1 := by
    rw [fallbackLoop_eq0]
    exact RunsCall.step hc12 (RunsCall.stop hj (by simp))
  obtain ⟨sF, hrun, hmemF, hmemOther⟩ :=
    fb_loop_build n n 0 u1 pb po wb wo cx cy cz drop P W (by omega)
      (by simp [u1, Locals.upd, h0]) (by simpa [u1, Locals.upd] using h1)
      (by simpa [u1, Locals.upd] using h2) (by simpa [u1, Locals.upd] using h3)
      (by simpa [u1, Locals.upd] using h4) (by simpa [u1, Locals.upd] using h5)
      (by simpa [u1, Locals.upd] using h6) (by simp [u1, Locals.upd])
      (by simpa [u1] using hP) hpw
      (by simpa [u1, fbFold] using hW)
      hlenP hlenW hn32 hprod h2n hd (by simp [u1, hro])
  refine ⟨sF, BlockRunsCall.jump hinit hrun, hmemF, ?_⟩
  intro b hb
  rw [hmemOther b hb]

end Obj.C0
