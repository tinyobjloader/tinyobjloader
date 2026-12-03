import Obj.CFull

/-!
# Executable C0 instruction interpreter

The proof relation `StepF` is intentionally relational. This module provides an
executable counterpart for evaluation and future soundness/completeness proofs.
-/
namespace Obj.C0

def execInstr (_p : Prog) (s : State) : Instr → Res (Outcome × State)
  | .skip => .ok (.normal, s)
  | .const dst v => .ok (.normal, { s with locals := s.locals.upd dst v })
  | .mov dst src =>
      match s.locals src with
      | some v => .ok (.normal, { s with locals := s.locals.upd dst v })
      | none => .ub
  | .load dst ty addr =>
      match s.locals addr with
      | some pv =>
          match Memory.load s.mem ty pv with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | none => .ub
  | .store ty addr src =>
      match s.locals addr, s.locals src with
      | some pv, some v =>
          if s.ro then .ub
          else
            match Memory.store s.mem ty pv v with
            | .ok m' => .ok (.normal, { s with mem := m' })
            | .ub => .ub
            | .timeout => .timeout
      | _, _ => .ub
  | .field dst src off =>
      match s.locals src with
      | some pv =>
          match Memory.ptrAddN s.mem pv off with
          | .ok p' => .ok (.normal, { s with locals := s.locals.upd dst p' })
          | .ub => .ub
          | .timeout => .timeout
      | none => .ub
  | .index dst base idx elem =>
      match s.locals base, s.locals idx with
      | some pb, some (.int _ n) =>
          match Memory.ptrAddN s.mem pb (n * elem) with
          | .ok p' => .ok (.normal, { s with locals := s.locals.upd dst p' })
          | .ub => .ub
          | .timeout => .timeout
      | _, _ => .ub
  | .bin dst op t a b =>
      match s.locals a, s.locals b with
      | some va, some vb =>
          match Memory.evalBin op t va vb with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | _, _ => .ub
  | .un dst op t src =>
      match s.locals src with
      | some va =>
          match Memory.evalUn op t va with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | none => .ub
  | .cast dst t src =>
      match s.locals src with
      | some va =>
          match Memory.evalCast t va with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | none => .ub
  | .fbin dst op t a b =>
      match s.locals a, s.locals b with
      | some va, some vb =>
          match Memory.evalFBin t op va vb with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | _, _ => .ub
  | .ffma dst a b c =>
      match s.locals a, s.locals b, s.locals c with
      | some va, some vb, some vc =>
          match Memory.evalFma va vb vc with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | _, _, _ => .ub
  | .fun dst op t src =>
      match s.locals src with
      | some va =>
          match Memory.evalFUn t op va with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | none => .ub
  | .fcast dst t src =>
      match s.locals src with
      | some va =>
          match Memory.evalFCast t va with
          | .ok v => .ok (.normal, { s with locals := s.locals.upd dst v })
          | .ub => .ub
          | .timeout => .timeout
      | none => .ub
  | .jump target => .ok (.jump target, s)
  | .branch cond ifTrue ifFalse =>
      match s.locals cond with
      | some v =>
          match Memory.truthy v with
          | .ok b => .ok (.jump (if b then ifTrue else ifFalse), s)
          | .ub => .ub
          | .timeout => .timeout
      | none => .ub
  | .ret none => .ok (.ret none, s)
  | .ret (some r) =>
      match s.locals r with
      | some v => .ok (.ret (some v), s)
      | none => .ub
  | .brk => .ok (.brk, s)
  | .cont => .ok (.cont, s)
  | .call _ _ _ => .ub
  | .callInd _ _ _ => .ub

/-- Execute a list of instructions with explicit fuel. -/
def runList : Nat → Prog → State → List Instr → Res (Outcome × State)
  | 0, _p, _, _ => .timeout
  | _ + 1, _p, s, [] => .ok (.normal, s)
  | fuel + 1, p, s, ins :: rest =>
      match execInstr p s ins with
      | .ok (.normal, s') => runList fuel p s' rest
      | .ok r => .ok r
      | .ub => .ub
      | .timeout => .timeout

@[simp] theorem execInstr_skip (p : Prog) (s : State) :
    execInstr p s .skip = .ok (.normal, s) := rfl

@[simp] theorem runList_nil (fuel : Nat) (p : Prog) (s : State) :
    runList (fuel + 1) p s [] = .ok (.normal, s) := rfl

/-- Every `StepF` derivation is an executable instruction result. -/
theorem StepF.exec {p s ins o s'} (h : StepF p s ins o s') :
    execInstr p s ins = .ok (o, s') := by
  cases h <;> simp_all [execInstr]

end Obj.C0
