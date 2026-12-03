import Obj.C0.PolyTopAppendedN4

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-- Boolean no-indirect-call check for a function/instruction list. -/
def noCallIndInstrB : Instr → Bool
  | .callInd _ _ _ => false
  | _ => true

def noCallIndFuncB (fn : Func) : Bool :=
  fn.blocks.toList.all (fun b => b.toList.all noCallIndInstrB)

def noCallIndProgB (p : Prog) : Bool := p.toList.all noCallIndFuncB

theorem noCallInd_n4Callable : noCallIndProgB n4CallableProg = true := by rfl
theorem noCallInd_n3Callable : noCallIndProgB n3CallableProg = true := by rfl
theorem noCallInd_n3Full : noCallIndProgB n3FullProg = true := by rfl

theorem noCallIndProgB_func {p : Prog} (hp : noCallIndProgB p = true)
    {f : Nat} (hf : f < p.size) : noCallIndFuncB (p[f]'(by omega)) = true := by
  have hmem : p[f]'(by omega) ∈ p.toList := Array.getElem_mem_toList (xs := p) hf
  exact (List.all_eq_true.mp hp) (p[f]'(by omega)) hmem

theorem noCallIndFuncB_instr {fn : Func} (h : noCallIndFuncB fn = true)
    {l : Nat} (hl : l < fn.blocks.size) {i : Instr}
    (hi : i ∈ Func.block fn l) : noCallIndInstrB i = true := by
  unfold noCallIndFuncB at h
  have hb : (fn.blocks[l]).toList.all noCallIndInstrB = true := by
    exact (List.all_eq_true.mp h) (fn.blocks[l]) (Array.getElem_mem_toList hl)
  have hi' : i ∈ (fn.blocks[l]).toList := by
    simpa [Func.block, Array.getElem?_eq_getElem hl] using hi
  exact (List.all_eq_true.mp hb) i hi'

end Obj.C0
