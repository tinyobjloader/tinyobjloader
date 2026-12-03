import Obj.C0.NoCallInd

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

def NoCallIndInstr (i : Instr) : Prop := noCallIndInstrB i = true

theorem noCallIndInstr_callInd {dst f args} :
    ¬ NoCallIndInstr (.callInd dst f args) := by
  simp [NoCallIndInstr, noCallIndInstrB]

theorem blockRunsCall_shiftAppend {p q : Prog} {s fn l o s'}
    (hp : ∀ f fn, Prog.getFunc p f = some fn → ∀ l i, i ∈ Func.block fn l → NoCallIndInstr i)
    (hpfn : ∀ l i, i ∈ Func.block fn l → NoCallIndInstr i)
    (h : BlockRunsCall p s fn l o s') :
    BlockRunsCall (q ++ p.map (shiftFunc q.size)) s (shiftFunc q.size fn) l o s' := by
  refine @BlockRunsCall.rec p
    (fun s ins o s' _ => NoCallIndInstr ins →
      StepCall (q ++ p.map (shiftFunc q.size)) s (shiftInstr q.size ins) o s')
    (fun s xs o s' _ => (∀ i ∈ xs, NoCallIndInstr i) →
      RunsCall (q ++ p.map (shiftFunc q.size)) s (xs.map (shiftInstr q.size)) o s')
    (fun s fn l o s' _ =>
      (∀ l i, i ∈ Func.block fn l → NoCallIndInstr i) →
      BlockRunsCall (q ++ p.map (shiftFunc q.size)) s (shiftFunc q.size fn) l o s')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s fn l o s' h hpfn
  · intro _ _ _ _ hf hni
    exact StepCall.lift (by cases hf <;> constructor <;> assumption)
  · intro _ _ _ _ _ _ _ hargs hf hlen hbody ih hni
    exact StepCall.callNone hargs (getFunc_shiftAppend p q _ _ hf)
      (by simpa [shiftFunc] using hlen)
      (ih (fun l i hi => hp _ _ hf l i hi))
  · intro _ _ _ _ _ _ _ _ hargs hf hlen hbody ih hni
    exact StepCall.callSome hargs (getFunc_shiftAppend p q _ _ hf)
      (by simpa [shiftFunc] using hlen)
      (ih (fun l i hi => hp _ _ hf l i hi))
  · intro _ _ _ _ _ _ _ _ _ hf hargs hfn hlen hbody ih hni
    exact absurd hni noCallIndInstr_callInd
  · intro _ _ _ _ _ _ _ _ _ _ hf hargs hfn hlen hbody ih hni
    exact absurd hni noCallIndInstr_callInd
  · intro _ hni
    exact RunsCall.nil
  · intro _ _ _ _ _ _ hst t ih1 ih2 hni
    exact RunsCall.step (ih1 (hni _ (by simp)))
      (ih2 (fun i hi => hni i (by simp [hi])))
  · intro _ _ _ _ _ hst ho ih hni
    exact RunsCall.stop (ih (hni _ (by simp))) ho
  · intro _ _ _ _ _ _ hrun rest ih1 ih2 hpf
    exact BlockRunsCall.normal
      (by simpa [shiftFunc_block] using ih1 (fun i hi => hpf _ i hi))
      (ih2 hpf)
  · intro _ _ _ _ _ _ _ hrun rest ih1 ih2 hpf
    exact BlockRunsCall.jump
      (by simpa [shiftFunc_block] using ih1 (fun i hi => hpf _ i hi))
      (ih2 hpf)
  · intro _ _ _ _ _ hrun ih hpf
    exact BlockRunsCall.ret (by simpa [shiftFunc_block] using ih (fun i hi => hpf _ i hi))
  · intro _ _ _ _ hrun ih hpf
    exact BlockRunsCall.brk (by simpa [shiftFunc_block] using ih (fun i hi => hpf _ i hi))
  · intro _ _ _ _ hrun ih hpf
    exact BlockRunsCall.cont (by simpa [shiftFunc_block] using ih (fun i hi => hpf _ i hi))

theorem hp_n4 :
    ∀ f fn, Prog.getFunc n4CallableProg f = some fn →
      ∀ l i, i ∈ Func.block fn l → NoCallIndInstr i := by
  intro f fn hf l i hi
  rw [Prog.getFunc] at hf
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hf
  unfold NoCallIndInstr
  have hfB : noCallIndFuncB fn = true := by
    rw [← hget]
    simpa using noCallIndProgB_func (p := n4CallableProg) noCallInd_n4Callable hlt
  by_cases hl : l < fn.blocks.size
  · exact noCallIndFuncB_instr hfB hl hi
  · have hb : Func.block fn l = [] := by
      simp [Func.block, Nat.not_lt.mp hl]
    rw [hb] at hi; simp at hi

theorem hpfn_n4 :
    ∀ l i, i ∈ Func.block n4TopFunc l → NoCallIndInstr i := by
  intro l i hi
  exact hp_n4 fid_n4Callable n4TopFunc n4CallableProg_getFunc_n4TopFunc l i hi

theorem n4_call_shifted {s sF : State}
    (hstep : StepCall n4CallableProg s
      (.call none fid_n4Callable n4TopFunc.params) .normal sF) :
    StepCall polyTopProg2U s
      (.call none (fid_n4Callable + n4off) n4TopFunc.params) .normal sF := by
  cases hstep with
  | lift hf => cases hf
  | callNone hargs hf hlen hbody =>
      have hf' := hf
      have hnf : n4CallableProg.getFunc fid_n4Callable = some n4TopFunc := by
        simpa [fid_n4Callable] using n4CallableProg_getFunc_n4TopFunc
      rw [hnf] at hf
      cases hf
      exact StepCall.callNone hargs
        (by
          have := getFunc_shiftAppend n4CallableProg (polyTopProg ++ appendedN3)
            fid_n4Callable n4TopFunc hf'
          simpa [polyTopProg2U, n4off, appendedN4, Nat.add_assoc] using this)
        (by simpa [shiftFunc] using hlen)
        (by
          have := blockRunsCall_shiftAppend (p := n4CallableProg)
            (q := polyTopProg ++ appendedN3) hp_n4 hpfn_n4 hbody
          simpa [polyTopProg2U, n4off, appendedN4, shiftFunc, Nat.add_assoc] using this)

theorem n4_call_shifted_F {s sF : State}
    (hstep : StepCall n4CallableProg s
      (.call none fid_n4Callable n4TopFunc.params) .normal sF) :
    StepCall polyTopProg2F s
      (.call none (fid_n4Callable + n4off) n4TopFunc.params) .normal sF := by
  exact stepCall_weaken_append (p := polyTopProg2U) (q := #[polyTopFunc2])
    (n4_call_shifted hstep)

end Obj.C0
