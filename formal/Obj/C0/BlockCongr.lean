import Obj.C0.PolyTopAppendedN4
set_option linter.unusedVariables false
namespace Obj.C0
open Obj.C0.Gen
theorem blockRunsCall_congr_func {p : Prog} {s : State} {fn gn : Func} {l : Nat} {o : Outcome} {s' : State}
    (hfg : ∀ l, Func.block fn l = Func.block gn l)
    (h : BlockRunsCall p s fn l o s') : BlockRunsCall p s gn l o s' :=
  match h with
  | .normal hrun rest =>
      BlockRunsCall.normal (by simpa [hfg l] using hrun)
        (blockRunsCall_congr_func hfg rest)
  | .jump hrun rest =>
      BlockRunsCall.jump (by simpa [hfg l] using hrun)
        (blockRunsCall_congr_func hfg rest)
  | .ret hrun => BlockRunsCall.ret (by simpa [hfg l] using hrun)
  | .brk hrun => BlockRunsCall.brk (by simpa [hfg l] using hrun)
  | .cont hrun => BlockRunsCall.cont (by simpa [hfg l] using hrun)
end Obj.C0
