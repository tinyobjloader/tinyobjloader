import Obj.C0.FallbackLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! GAP 6: a single projection program containing span selection, drop-axis
selection, and the fallback loop, with composition. `bboxProg3` already holds
`bboxSpanFunc`, `bboxLtFunc`, `bboxRefFunc`, `bboxDropFunc` and `fallbackIter`;
`span_call_summary`/`drop_call_summary` live in `bboxProg2`, which is a prefix. -/

def projUnifiedProg : Prog := bboxProg3

theorem span_call_summaryU (s : State) (dst mxreg mnreg : Reg) (mx mn : Nat)
    (hmx : s.locals mxreg = some (.f64 mx))
    (hmn : s.locals mnreg = some (.f64 mn)) :
    StepCall projUnifiedProg s (.call (some dst) fid_span #[mxreg, mnreg]) .normal
      { s with locals := s.locals.upd dst (.f64 (bboxSpan mx mn)) } :=
  stepCall_weaken_append (p := bboxProg2) (q := #[fallbackIter])
    (span_call_summary s dst mxreg mnreg mx mn hmx hmn)

theorem drop_call_summaryU (s : State) (dst s0reg s1reg s2reg : Reg) (s0 s1 s2 : Nat)
    (hs0 : s.locals s0reg = some (.f64 s0))
    (hs1 : s.locals s1reg = some (.f64 s1))
    (hs2 : s.locals s2reg = some (.f64 s2)) :
    StepCall projUnifiedProg s (.call (some dst) fid_drop #[s0reg, s1reg, s2reg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.u32 (bboxDrop s0 s1 s2)) } :=
  stepCall_weaken_append (p := bboxProg2) (q := #[fallbackIter])
    (drop_call_summary s dst s0reg s1reg s2reg s0 s1 s2 hs0 hs1 hs2)

/-- Span selection followed by drop-axis selection, both in `projUnifiedProg`. -/
theorem proj_span_drop_refines (s : State)
    (mxreg mnreg s0reg s1reg s2reg spanReg dropReg : Reg)
    (mx mn s0 s1 s2 : Nat)
    (hmx : s.locals mxreg = some (.f64 mx)) (hmn : s.locals mnreg = some (.f64 mn))
    (hs0 : s.locals s0reg = some (.f64 s0)) (hs1 : s.locals s1reg = some (.f64 s1))
    (hs2 : s.locals s2reg = some (.f64 s2))
    (hne0 : s0reg ≠ spanReg) (hne1 : s1reg ≠ spanReg) (hne2 : s2reg ≠ spanReg) :
    RunsCall projUnifiedProg s
      [.call (some spanReg) fid_span #[mxreg, mnreg],
       .call (some dropReg) fid_drop #[s0reg, s1reg, s2reg]] .normal
      { s with locals :=
          (s.locals.upd spanReg (.f64 (bboxSpan mx mn))).upd dropReg (.int IntTy.u32 (bboxDrop s0 s1 s2)) } := by
  let u1 := { s with locals := s.locals.upd spanReg (.f64 (bboxSpan mx mn)) }
  have hspan : StepCall projUnifiedProg s (.call (some spanReg) fid_span #[mxreg, mnreg]) .normal u1 :=
    span_call_summaryU s spanReg mxreg mnreg mx mn hmx hmn
  have h0 : u1.locals s0reg = some (.f64 s0) := by simpa [u1, Locals.upd, hne0] using hs0
  have h1 : u1.locals s1reg = some (.f64 s1) := by simpa [u1, Locals.upd, hne1] using hs1
  have h2 : u1.locals s2reg = some (.f64 s2) := by simpa [u1, Locals.upd, hne2] using hs2
  apply RunsCall.step hspan
  apply RunsCall.step _ RunsCall.nil
  apply drop_call_summaryU u1 dropReg s0reg s1reg s2reg s0 s1 s2 h0 h1 h2


/-- Fallback loop in the same projection program. -/
theorem fb_loop_refinesU (s : State) (pb po wb wo n cx cy cz drop : Nat) (P W : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (h6 : s.locals 6 = some (.int IntTy.u32 drop))
    (hP : s.mem pb = some P) (hW : s.mem wb = some W) (hpw : pb ≠ wb)
    (hlenP : po + 12 * n ≤ P.length) (hlenW : wo + 2 * n * 8 + 8 ≤ W.length)
    (hn3 : 3 ≤ n) (hn32 : n < 2 ^ 32) (hprod : 3 * n < 2 ^ 32) (h2n : 2 * n + 1 < 2 ^ 32)
    (hd : drop < 3) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall projUnifiedProg s fallbackLoop 0 (.ret none) sF ∧
      sF.mem wb = some (fbFold P po wo cx cy cz drop n W) ∧
      (∀ b, b ≠ wb → sF.mem b = s.mem b) :=
  fb_loop_refines s pb po wb wo n cx cy cz drop P W h0 h1 h2 h3 h4 h5 h6
    hP hW hpw hlenP hlenW hn3 hn32 hprod h2n hd hro

/-- Span selection, drop-axis selection, and fallback are all available in one
    program (`projUnifiedProg`). -/
theorem proj_program_contains_all : projUnifiedProg = bboxProg3 := rfl


/-- A single projection refinement: span selection, then drop-axis selection,
    then the fallback loop, all in `projUnifiedProg`. -/
theorem project_refines (s : State)
    (mxreg mnreg s0reg s1reg s2reg spanReg : Reg)
    (mx mn s0 s1 s2 : Nat)
    (pb po wb wo n cx cy cz : Nat) (P W : Block)
    (hmx : s.locals mxreg = some (.f64 mx)) (hmn : s.locals mnreg = some (.f64 mn))
    (hs0 : s.locals s0reg = some (.f64 s0)) (hs1 : s.locals s1reg = some (.f64 s1))
    (hs2 : s.locals s2reg = some (.f64 s2))
    (hne0 : s0reg ≠ spanReg) (hne1 : s1reg ≠ spanReg) (hne2 : s2reg ≠ spanReg)
    (hspanF : spanReg ≠ 0 ∧ spanReg ≠ 1 ∧ spanReg ≠ 2 ∧ spanReg ≠ 3 ∧ spanReg ≠ 4 ∧ spanReg ≠ 5 ∧ spanReg ≠ 6)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h3 : s.locals 3 = some (.f64 cx))
    (h4 : s.locals 4 = some (.f64 cy))
    (h5 : s.locals 5 = some (.f64 cz))
    (hP : s.mem pb = some P) (hW : s.mem wb = some W) (hpw : pb ≠ wb)
    (hlenP : po + 12 * n ≤ P.length) (hlenW : wo + 2 * n * 8 + 8 ≤ W.length)
    (hn3 : 3 ≤ n) (hn32 : n < 2 ^ 32) (hprod : 3 * n < 2 ^ 32) (h2n : 2 * n + 1 < 2 ^ 32)
    (hd : bboxDrop s0 s1 s2 < 3) (hro : s.ro = false) :
    ∃ sMid sF,
      RunsCall projUnifiedProg s
        [.call (some spanReg) fid_span #[mxreg, mnreg],
         .call (some 6) fid_drop #[s0reg, s1reg, s2reg]] .normal sMid ∧
      BlockRunsCall projUnifiedProg sMid fallbackLoop 0 (.ret none) sF ∧
      sF.mem wb = some (fbFold P po wo cx cy cz (bboxDrop s0 s1 s2) n W) := by
  obtain ⟨hspan0, hspan1, hspan2, hspan3, hspan4, hspan5, hspan6⟩ := hspanF
  let sMid := { s with locals :=
      (s.locals.upd spanReg (.f64 (bboxSpan mx mn))).upd 6 (.int IntTy.u32 (bboxDrop s0 s1 s2)) }
  have hspan : RunsCall projUnifiedProg s
      [.call (some spanReg) fid_span #[mxreg, mnreg],
       .call (some 6) fid_drop #[s0reg, s1reg, s2reg]] .normal sMid := by
    apply proj_span_drop_refines s mxreg mnreg s0reg s1reg s2reg spanReg 6 mx mn s0 s1 s2
      hmx hmn hs0 hs1 hs2 hne0 hne1 hne2
  have hmid0 : sMid.locals 0 = some (.ptr pb po) := by simpa [sMid, Locals.upd, Ne.symm hspan0] using h0
  have hmid1 : sMid.locals 1 = some (.int IntTy.u32 n) := by simpa [sMid, Locals.upd, Ne.symm hspan1] using h1
  have hmid2 : sMid.locals 2 = some (.ptr wb wo) := by simpa [sMid, Locals.upd, Ne.symm hspan2] using h2
  have hmid3 : sMid.locals 3 = some (.f64 cx) := by simpa [sMid, Locals.upd, Ne.symm hspan3] using h3
  have hmid4 : sMid.locals 4 = some (.f64 cy) := by simpa [sMid, Locals.upd, Ne.symm hspan4] using h4
  have hmid5 : sMid.locals 5 = some (.f64 cz) := by simpa [sMid, Locals.upd, Ne.symm hspan5] using h5
  have hmid6 : sMid.locals 6 = some (.int IntTy.u32 (bboxDrop s0 s1 s2)) := by simp [sMid, Locals.upd]
  have hmidP : sMid.mem pb = some P := by simpa [sMid] using hP
  have hmidW : sMid.mem wb = some W := by simpa [sMid] using hW
  obtain ⟨sF, hrun, hout, _⟩ :=
    fb_loop_refinesU sMid pb po wb wo n cx cy cz (bboxDrop s0 s1 s2) P W
      hmid0 hmid1 hmid2 hmid3 hmid4 hmid5 hmid6 hmidP hmidW hpw hlenP hlenW
      hn3 hn32 hprod h2n hd (by simpa [sMid] using hro)
  exact ⟨sMid, sF, hspan, hrun, hout⟩

end Obj.C0
