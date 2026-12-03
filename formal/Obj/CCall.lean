import Obj.CFull

/-!
# C0 calls and nested function bodies

Calls and basic-block execution are mutually recursive, so callee bodies may
contain further calls. The recursion is in `Prop`; no generated AST is
unfolded and no fuel is needed in proof terms.
-/
namespace Obj.C0

/-- Read a register argument list. -/
def readArgs (l : Locals) (rs : Array Reg) : Option (Array Val) :=
  match rs.toList.mapM l with
  | some vs => some vs.toArray
  | none => none

theorem readArgs_one {l : Locals} {x : Reg} {vx : Val}
    (hx : l x = some vx) : readArgs l #[x] = some #[vx] := by
  simp [readArgs, hx]

theorem readArgs_pair {l : Locals} {x y : Reg} {vx vy : Val}
    (hx : l x = some vx) (hy : l y = some vy) :
    readArgs l #[x, y] = some #[vx, vy] := by
  simp [readArgs, hx, hy]

/-- Fresh call frame: parameters bound positionally to arguments. -/
def frameLocals (params : Array Reg) (args : Array Val) : Locals :=
  fun i =>
    match params.toList.idxOf? i with
    | some k => args.toList[k]?
    | none => none

mutual

/-- One instruction, including direct and indirect calls. Callee bodies are
    interpreted by `BlockRunsCall`. -/
inductive StepCall : Prog → State → Instr → Outcome → State → Prop where
  | lift {p s ins o s'} (h : StepF p s ins o s') : StepCall p s ins o s'
  | callNone {p : Prog} {s : State} {f : Reg} {args : Array Reg}
      {vs : Array Val} {fn : Func} {v : Option Val} {s' : State}
      (hargs : readArgs s.locals args = some vs)
      (hf : p.getFunc f = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRunsCall p ⟨frameLocals fn.params vs, s.mem, s.ro⟩
        fn fn.entry (.ret v) s') :
      StepCall p s (.call none f args) .normal { s with mem := s'.mem }
  | callSome {p : Prog} {s : State} {dst : Reg} {f : Reg} {args : Array Reg}
      {vs : Array Val} {fn : Func} {v : Val} {s' : State}
      (hargs : readArgs s.locals args = some vs)
      (hf : p.getFunc f = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRunsCall p ⟨frameLocals fn.params vs, s.mem, s.ro⟩
        fn fn.entry (.ret (some v)) s') :
      StepCall p s (.call (some dst) f args) .normal
        { s with mem := s'.mem, locals := s.locals.upd dst v }
  | callIndNone {p : Prog} {s : State} {f : Reg} {args : Array Reg}
      {t : IntTy} {fid : Nat} {vs : Array Val} {fn : Func}
      {v : Option Val} {s' : State}
      (hf : s.locals f = some (.int t fid))
      (hargs : readArgs s.locals args = some vs)
      (hfn : p.getFunc fid = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRunsCall p ⟨frameLocals fn.params vs, s.mem, s.ro⟩
        fn fn.entry (.ret v) s') :
      StepCall p s (.callInd none f args) .normal { s with mem := s'.mem }
  | callIndSome {p : Prog} {s : State} {dst : Reg} {f : Reg} {args : Array Reg}
      {t : IntTy} {fid : Nat} {vs : Array Val} {fn : Func}
      {v : Val} {s' : State}
      (hf : s.locals f = some (.int t fid))
      (hargs : readArgs s.locals args = some vs)
      (hfn : p.getFunc fid = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRunsCall p ⟨frameLocals fn.params vs, s.mem, s.ro⟩
        fn fn.entry (.ret (some v)) s') :
      StepCall p s (.callInd (some dst) f args) .normal
        { s with mem := s'.mem, locals := s.locals.upd dst v }

inductive RunsCall : Prog → State → List Instr → Outcome → State → Prop where
  | nil {p s} : RunsCall p s [] .normal s
  | step {p s s' s'' ins rest o}
      (h : StepCall p s ins .normal s')
      (t : RunsCall p s' rest o s'') :
      RunsCall p s (ins :: rest) o s''
  | stop {p s s' ins rest o}
      (h : StepCall p s ins o s') (ho : o ≠ .normal) :
      RunsCall p s (ins :: rest) o s'

inductive BlockRunsCall : Prog → State → Func → Label → Outcome → State → Prop where
  | normal {p s fn l s' o s''}
      (h : RunsCall p s (fn.block l) .normal s')
      (rest : BlockRunsCall p s' fn (l + 1) o s'') :
      BlockRunsCall p s fn l o s''
  | jump {p s fn l l' s' o s''}
      (h : RunsCall p s (fn.block l) (.jump l') s')
      (rest : BlockRunsCall p s' fn l' o s'') :
      BlockRunsCall p s fn l o s''
  | ret {p s fn l v s'} (h : RunsCall p s (fn.block l) (.ret v) s') :
      BlockRunsCall p s fn l (.ret v) s'
  | brk {p s fn l s'} (h : RunsCall p s (fn.block l) .brk s') :
      BlockRunsCall p s fn l .brk s'
  | cont {p s fn l s'} (h : RunsCall p s (fn.block l) .cont s') :
      BlockRunsCall p s fn l .cont s'

end

namespace RunsCall
@[simp] theorem nil_normal {p : Prog} {s : State} : RunsCall p s [] .normal s := RunsCall.nil

theorem append_normal {p s xs s'} (hx : RunsCall p s xs .normal s') :
    ∀ {ys s'' o}, RunsCall p s' ys o s'' → RunsCall p s (xs ++ ys) o s'' := by
  induction xs generalizing s with
  | nil =>
      intro ys s'' o hy
      cases hx
      exact hy
  | cons x xs ih =>
      intro ys s'' o hy
      cases hx with
      | step h t => exact RunsCall.step h (ih t hy)
      | stop h ho => exact (ho rfl).elim
end RunsCall



namespace RunsF
/-- Lift relational flat execution into the call-aware relation. -/
theorem toRunsCall {p s xs o s'} (h : RunsF p s xs o s') : RunsCall p s xs o s' := by
  induction h with
  | nil => exact RunsCall.nil
  | step h t ih => exact RunsCall.step (StepCall.lift h) ih
  | stop h ho => exact RunsCall.stop (StepCall.lift h) ho
end RunsF

namespace BlockRuns
/-- Lift basic-block execution into the call-aware block relation. -/
theorem toCall {p s fn l o s'} (h : BlockRuns p s fn l o s') :
    BlockRunsCall p s fn l o s' := by
  induction h with
  | normal h rest ih => exact BlockRunsCall.normal (RunsF.toRunsCall h) ih
  | jump h rest ih => exact BlockRunsCall.jump (RunsF.toRunsCall h) ih
  | ret h => exact BlockRunsCall.ret (RunsF.toRunsCall h)
  | brk h => exact BlockRunsCall.brk (RunsF.toRunsCall h)
  | cont h => exact BlockRunsCall.cont (RunsF.toRunsCall h)
end BlockRuns

end Obj.C0
