import Obj.C0.N3Compose
import Obj.C0.Weaken
import Obj.C0.Orient2d
import Obj.C0.Run2dLoop
import Obj.C0.N3Prepare
import Obj.C0.CoordMax
import Obj.C0.Dabs
import Obj.C0.SpliceLen
import Obj.C0.WorkBind
import Obj.C0.PolyCore4Proof
import Obj.C0.Run2d
import Obj.C0.Area2dLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Callable form of the n==3 refinement

`n3_full_refines` runs `n3FullFunc` as a bare top-level function. Registering
it in `n3FullProg ++ [n3FullFunc]` gives a `StepCall.callNone` summary, which is
what an outer dispatch needs to call the n3 branch.
-/

def fid_n3Callable : Nat := n3FullProg.size
def n3CallableProg : Prog := n3FullProg ++ #[n3FullFunc]


/-- Exact output blocks of the n == 3 branch (as proved by `n3_full_refines`). -/
def n3OutO (O : Block) (oo k : Nat) : Block :=
  let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0)
  let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1)
  splice O2 (oo + emitI2 k * 4) (encodeLE 4 2)

def n3OutK (K : Block) (ko k : Nat) : Block :=
  splice K ko (encodeLE 4 (emitKN k))

def n3OutR (R W : Block) (rof wo : Nat) : Block :=
  let ar := dabsM (orient2d (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40))
  let sc := scale6 (pf64d W wo 0) (pf64d W wo 8) (pf64d W wo 16)
    (pf64d W wo 24) (pf64d W wo 32) (pf64d W wo 40)
  let th := nwMul (nwMul sc sc) relBits
  splice R (rof + 12) (encodeLE 4 (n3Status ar th))

theorem n3_full_call_exact
    (s : State) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    ∃ sF, StepCall n3CallableProg s (.call none fid_n3Callable #[0, 1, 2, 30]) .normal sF ∧
      sF.mem ob = some (n3OutO O oo k) ∧ sF.mem kb = some (n3OutK K ko k) ∧
      sF.mem rb = some (n3OutR R W rof wo) := by
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr wb wo, .ptr rb rof]
  have hf : n3CallableProg.getFunc fid_n3Callable = some n3FullFunc := by
    simp [n3CallableProg, Prog.getFunc, fid_n3Callable]
  have hargs : readArgs s.locals #[0, 1, 2, 30] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h30]
  let frame : State := ⟨frameLocals n3FullFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by
    simp [frame, vs, n3FullFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by
    simp [frame, vs, n3FullFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr wb wo) := by
    simp [frame, vs, n3FullFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf30 : frame.locals 30 = some (.ptr rb rof) := by
    simp [frame, vs, n3FullFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hOf, hKf, hRf⟩ :=
    n3_full_refines frame ob oo kb ko wb wo rb rof O K R W k
      hf0 hf1 hf2 hf30
      (by simp [frame, hO]) (by simp [frame, hK])
      (by simp [frame, hR]) (by simp [frame, hW])
      (by simpa [frame] using hload) hWlen hb0 hb1 hb2 hbk hRoff
      hneOK hneOR hneKR (by simp [frame, hro])
  have hBody' : BlockRunsCall n3CallableProg frame n3FullFunc 0 (.ret none) sB := by
    change BlockRunsCall (n3FullProg ++ #[n3FullFunc]) frame n3FullFunc 0 (.ret none) sB
    exact blockRunsCall_weaken_append (p := n3FullProg) (q := #[n3FullFunc]) hBody
  have hstep : StepCall n3CallableProg s (.call none fid_n3Callable #[0, 1, 2, 30]) .normal
      { s with mem := sB.mem } := by
    exact StepCall.callNone (p := n3CallableProg) (f := fid_n3Callable)
      (args := #[0, 1, 2, 30]) (vs := vs) (fn := n3FullFunc) (v := none)
      (s' := sB) hargs hf rfl hBody'
  refine ⟨{ s with mem := sB.mem }, hstep, ?_, ?_, ?_⟩
  · simpa [n3OutO] using hOf
  · simpa [n3OutK] using hKf
  · simpa [n3OutR] using hRf

/-- Existential form (kept for older callers). -/
theorem n3_full_call
    (s : State) (ob oo kb ko wb wo rb rof : Nat) (O K R W : Block) (k : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr wb wo))
    (h30 : s.locals 30 = some (.ptr rb rof))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hR : s.mem rb = some R) (hW : s.mem wb = some W)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hWlen : wo + 48 ≤ W.length)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb)
    (hro : s.ro = false) :
    ∃ sF, StepCall n3CallableProg s (.call none fid_n3Callable #[0, 1, 2, 30]) .normal sF ∧
      ∃ OB KB RB, sF.mem ob = some OB ∧ sF.mem kb = some KB ∧ sF.mem rb = some RB := by
  obtain ⟨sF, h, a, b, c⟩ := n3_full_call_exact s ob oo kb ko wb wo rb rof O K R W k
    h0 h1 h2 h30 hO hK hR hW hload hWlen hb0 hb1 hb2 hbk hRoff hneOK hneOR hneKR hro
  exact ⟨sF, h, _, _, _, a, b, c⟩

end Obj.C0
