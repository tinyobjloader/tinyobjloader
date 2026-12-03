import Obj.C0.PolyTop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! The proved n>=5 case is stable under appending extra functions to
`polyTopProg`; appended entries cannot disturb `polyTopProg`'s fids. This is
the mechanism that would let n3/n4 callables be added to a unified program
without renumbering `run2dTopFunc`. -/

theorem poly_top_ge5_appended {appended : Prog} (s : State) (n : Nat)
    (c : PolyMemCtx s n) (hn5 : 5 ≤ n) :
    ∃ sF, BlockRunsCall (polyTopProg ++ appended) s polyTopFunc 0 (.ret none) sF ∧
      sF.ro = s.ro ∧
      sF.mem c.kb = some (kFold c.K c.ko (n - 2)) ∧
      Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) =
        .ok (.int IntTy.u32 (n - 2)) ∧
      sF.mem c.ob ≠ none ∧
      (kFold c.K c.ko (n - 2)).length = c.K.length := by
  obtain ⟨sF, hrun, hro, hk, hload, hob, hlen⟩ := poly_top_ge5 s n c hn5
  exact ⟨sF, blockRunsCall_weaken_append hrun, hro, hk, hload, hob, hlen⟩

end Obj.C0
