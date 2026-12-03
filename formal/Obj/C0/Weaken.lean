import Obj.C0.FallbackWrite

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

theorem stepF_weaken {p q : Prog} {s ins o s'} (h : StepF p s ins o s') :
    StepF q s ins o s' := by
  cases h <;> constructor <;> try assumption

theorem getFunc_weaken_append {p q : Prog} {f : Nat} {fn : Func}
    (hf : p.getFunc f = some fn) : (p ++ q).getFunc f = some fn := by
  rw [Prog.getFunc] at hf ⊢
  rw [Array.getElem?_append]
  by_cases hlt : f < p.size
  · have hf' : p[f] = fn := by
      simpa [Array.getElem?_eq_getElem hlt] using hf
    simp [hlt, hf']
  · have : p[f]? = none := by simp [hlt]
    simp [this] at hf

mutual
theorem stepCall_weaken_append {p q : Prog} {s ins o s'} (h : StepCall p s ins o s') :
    StepCall (p ++ q) s ins o s' :=
  match h with
  | StepCall.lift hf => StepCall.lift (stepF_weaken hf)
  | StepCall.callNone hargs hf hlen hbody =>
      StepCall.callNone hargs (getFunc_weaken_append hf) hlen
        (blockRunsCall_weaken_append hbody)
  | StepCall.callSome hargs hf hlen hbody =>
      StepCall.callSome hargs (getFunc_weaken_append hf) hlen
        (blockRunsCall_weaken_append hbody)
  | StepCall.callIndNone hf hargs hfn hlen hbody =>
      StepCall.callIndNone hf hargs (getFunc_weaken_append hfn) hlen
        (blockRunsCall_weaken_append hbody)
  | StepCall.callIndSome hf hargs hfn hlen hbody =>
      StepCall.callIndSome hf hargs (getFunc_weaken_append hfn) hlen
        (blockRunsCall_weaken_append hbody)

theorem runsCall_weaken_append {p q : Prog} {s xs o s'} (h : RunsCall p s xs o s') :
    RunsCall (p ++ q) s xs o s' :=
  match h with
  | RunsCall.nil => RunsCall.nil
  | RunsCall.step hst rest =>
      RunsCall.step (stepCall_weaken_append hst) (runsCall_weaken_append rest)
  | RunsCall.stop hst ho => RunsCall.stop (stepCall_weaken_append hst) ho

theorem blockRunsCall_weaken_append {p q : Prog} {s fn l o s'}
    (h : BlockRunsCall p s fn l o s') : BlockRunsCall (p ++ q) s fn l o s' :=
  match h with
  | BlockRunsCall.normal hst rest =>
      BlockRunsCall.normal (runsCall_weaken_append hst) (blockRunsCall_weaken_append rest)
  | BlockRunsCall.jump hst rest =>
      BlockRunsCall.jump (runsCall_weaken_append hst) (blockRunsCall_weaken_append rest)
  | BlockRunsCall.ret hst => BlockRunsCall.ret (runsCall_weaken_append hst)
  | BlockRunsCall.brk hst => BlockRunsCall.brk (runsCall_weaken_append hst)
  | BlockRunsCall.cont hst => BlockRunsCall.cont (runsCall_weaken_append hst)
end

end Obj.C0
