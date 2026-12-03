import Obj.C0.N4Top

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! Callable form of the n==4 refinement. `n4TopFunc.params` carries all
registers the refinement assumes, so no function conversion is needed. -/

def fid_n4Callable : Nat := n4TopProg.size
def n4CallableProg : Prog := n4TopProg ++ #[n4TopFunc]


/-- Exact output blocks of the n == 4 branch (as proved by `n4_full_refines`). -/
def n4OutO (O : Block) (oo k : Nat) (q0 q1 q2 q3 q4 q5 q6 q7 eps : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat) : Block :=
  if splitStatus
      (convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps)
      (convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps)
      (diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) = 0 then
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 3)
    let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 1)
    let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2)
    splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)
  else
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 2)
    let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 0)
    let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2)
    splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)

def n4OutK (K : Block) (ko k : Nat) : Block :=
  splice (splice K ko (encodeLE 4 (emitKN k))) ko (encodeLE 4 (emitKN (emitKN k)))

def n4OutR (R : Block) (rof : Nat) (q0 q1 q2 q3 q4 q5 q6 q7 eps : Nat) : Block :=
  splice R (rof + 12) (encodeLE 4 (degStatus
    (convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps)
    (convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps)))

theorem n4_full_call
    (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (k eps : Nat)
    (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr rb rof))
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7))
    (h40 : s.locals 40 = some (.f64 p0)) (h41 : s.locals 41 = some (.f64 p1))
    (h42 : s.locals 42 = some (.f64 p2)) (h43 : s.locals 43 = some (.f64 p3))
    (h44 : s.locals 44 = some (.f64 p4)) (h45 : s.locals 45 = some (.f64 p5))
    (h46 : s.locals 46 = some (.f64 p6)) (h47 : s.locals 47 = some (.f64 p7))
    (h48 : s.locals 48 = some (.f64 p8)) (h49 : s.locals 49 = some (.f64 p9))
    (h50 : s.locals 50 = some (.f64 p10)) (h51 : s.locals 51 = some (.f64 p11))
    (h30 : s.locals 30 = some (.f64 eps))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hd0 : convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 0 ∨
           convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps = 1)
    (hd1 : convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 0 ∨
           convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps = 1)
    (ht : diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 0 ∨
          diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 = 1)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb) (hro : s.ro = false) :
    ∃ sF, StepCall n4CallableProg s (.call none fid_n4Callable n4TopFunc.params) .normal sF ∧
      sF.mem ob = some (n4OutO O oo k q0 q1 q2 q3 q4 q5 q6 q7 eps p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) ∧
      sF.mem kb = some (n4OutK K ko k) ∧
      sF.mem rb = some (n4OutR R rof q0 q1 q2 q3 q4 q5 q6 q7 eps) := by
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr rb rof,
    .f64 q0, .f64 q1, .f64 q2, .f64 q3, .f64 q4, .f64 q5, .f64 q6, .f64 q7,
    .f64 eps,
    .f64 p0, .f64 p1, .f64 p2, .f64 p3, .f64 p4, .f64 p5,
    .f64 p6, .f64 p7, .f64 p8, .f64 p9, .f64 p10, .f64 p11]
  have hf : n4CallableProg.getFunc fid_n4Callable = some n4TopFunc := by
    simp [n4CallableProg, Prog.getFunc, fid_n4Callable]
  have hargs : readArgs s.locals n4TopFunc.params = some vs := by
    simp [n4TopFunc, vs, readArgs, h0, h1, h2, h30, h10, h11, h12, h13,
      h14, h15, h16, h17, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51]
  let frame : State := ⟨frameLocals n4TopFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr rb rof) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf30 : frame.locals 30 = some (.f64 eps) := by simp [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hOf, hKf, hRf⟩ :=
    n4_full_refines frame ob oo kb ko rb rof O K R k eps
      q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      hf0 hf1 hf2
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h10)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h11)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h12)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h13)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h14)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h15)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h16)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h17)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h40)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h41)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h42)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h43)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h44)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h45)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h46)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h47)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h48)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h49)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h50)
      (by simpa [frame, vs, n4TopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] using h51)
      (by simpa [frame] using hf30)
      (by simpa [frame] using hO) (by simpa [frame] using hK) (by simpa [frame] using hR)
      (by simpa [frame] using hload) hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff hd0 hd1 ht
      hneOK hneOR hneKR (by simpa [frame] using hro)
  have hBody' : BlockRunsCall n4CallableProg frame n4TopFunc 0 (.ret none) sB := by
    change BlockRunsCall (n4TopProg ++ #[n4TopFunc]) frame n4TopFunc 0 (.ret none) sB
    exact blockRunsCall_weaken_append (p := n4TopProg) (q := #[n4TopFunc]) hBody
  have hstep : StepCall n4CallableProg s (.call none fid_n4Callable n4TopFunc.params) .normal
      { s with mem := sB.mem } := by
    exact StepCall.callNone (p := n4CallableProg) (f := fid_n4Callable)
      (args := n4TopFunc.params) (vs := vs) (fn := n4TopFunc) (v := none)
      (s' := sB) hargs hf rfl hBody'
  refine ⟨{ s with mem := sB.mem }, hstep, ?_, ?_, ?_⟩
  · simpa [n4OutO] using hOf
  · simpa [n4OutK] using hKf
  · simpa [n4OutR] using hRf

end Obj.C0
