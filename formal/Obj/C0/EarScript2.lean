import Obj.C0.EarScript
import Obj.C0.EarRotGen

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # The ear loop with guard / relax escalation

`ScriptOK2` is `ScriptOK` with the guard state `(g, relax)` threaded.  At each loop top the guard
chain either leaves the state alone (`guard ≤ remaining`), *escalates* (`guard > remaining`,
`relax < 2`: `relax := relax + 1`, `guard := 0`, and the decision uses `eps_scaled`), or *forces a
clip* (`guard > remaining`, `relax = 2`: `relax := 0`, `guard := 0`, the current corner is clipped
whatever the geometry).  A clip resets `guard` and `relax`; a rotation bumps `guard`. -/

theorem guardForced_le (rem g relax : Nat) : guardForced rem g relax ≤ 1 := by
  unfold guardForced
  split <;> (try split) <;> omega

section Spec2
variable (no po ro p2o wind eps : Nat) (P2 : Block)

def ScriptOK2 : List Bool → DS → Nat → Nat → Prop
  | [], _, _, _ => True
  | true :: sc, σ, g, r =>
      (guardForced σ.rem g r = 1 ∨ clipVal no ro p2o wind (epsR σ.rem g r eps) P2 σ = 1) ∧
      ScriptOK2 sc (dsClip no po ro p2o wind eps P2 σ) 0 0
  | false :: sc, σ, g, r =>
      guardForced σ.rem g r = 0 ∧ RotCondDS no ro p2o wind (epsR σ.rem g r eps) P2 σ ∧
      ScriptOK2 sc (dsRot no po σ) ((if σ.rem < g then 0 else g) + 1) (guardRelax σ.rem g r)

end Spec2

instance decRotCondDS (no ro p2o wind eps : Nat) (P2 : Block) (σ : DS) :
    Decidable (RotCondDS no ro p2o wind eps P2 σ) := by
  unfold RotCondDS; infer_instance

instance decScriptOK2 (no po ro p2o wind eps : Nat) (P2 : Block) :
    ∀ (sc : List Bool) (σ : DS) (g r : Nat), Decidable (ScriptOK2 no po ro p2o wind eps P2 sc σ g r)
  | [], σ, g, r => isTrue trivial
  | true :: sc, σ, g, r =>
      have := decScriptOK2 no po ro p2o wind eps P2 sc (dsClip no po ro p2o wind eps P2 σ) 0 0
      inferInstanceAs (Decidable ((guardForced σ.rem g r = 1 ∨
        clipVal no ro p2o wind (epsR σ.rem g r eps) P2 σ = 1) ∧ _))
  | false :: sc, σ, g, r =>
      have := decScriptOK2 no po ro p2o wind eps P2 sc (dsRot no po σ)
        ((if σ.rem < g then 0 else g) + 1) (guardRelax σ.rem g r)
      inferInstanceAs (Decidable (guardForced σ.rem g r = 0 ∧
        RotCondDS no ro p2o wind (epsR σ.rem g r eps) P2 σ ∧ _))

end Obj.C0
