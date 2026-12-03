import Obj.C0.Gap4NoClip

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Lean re-check of the Rocq numeric certificate (`formal/rocq/CrossCheck.v`).
Rocq is only a witness generator; Lean independently verifies every fact. -/

theorem rocq_cert_noClipRaw_value :
    (noClipRaw = 4607182418800017408) := by decide

theorem rocq_cert_noClipRaw_hex :
    ((0x3FF0000000000000 : Nat) = noClipRaw) := by decide

end Obj.C0
