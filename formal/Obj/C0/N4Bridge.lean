import Obj.C0.N4Split
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

def n4BridgeFunc : Func where
  params := #[0, 1, 2, 20, 21, 22]
  entry := 0
  blocks := #[
    [.call (some 30) fid_n4Split #[20, 21, 22],
     .const 31 (.int IntTy.u32 2),
     .bin 5 .mod (some IntTy.u32) 30 31,
     .bin 40 .div (some IntTy.u32) 30 31,
     .cast 6 IntTy.i32 40,
     .call none (n4SplitProg.size) #[0, 1, 5, 6, 2],
     .ret none].toArray
  ]

def n4BridgeProg : Prog := n4SplitProg ++ #[n4Func, n4BridgeFunc]
def fid_n4core : Nat := n4SplitProg.size
def fid_n4Bridge : Nat := n4SplitProg.size + 1

theorem n4_core_bridge_summary (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (sp st k : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr rb rof))
    (h5 : s.locals 5 = some (.int IntTy.u32 sp))
    (h6 : s.locals 6 = some (.int IntTy.i32 st))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length) (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb) (hro : s.ro = false) :
    ∃ sF, StepCall n4BridgeProg s (.call none fid_n4core #[0, 1, 5, 6, 2]) .normal sF ∧
      sF.mem ob = some (if sp = 0 then
          let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
          let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
          let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 3);
          let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 1);
          let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2);
          splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)
        else
          let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
          let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
          let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 2);
          let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 0);
          let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2);
          splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)) ∧
      sF.mem kb = some (splice (splice K ko (encodeLE 4 (emitKN k))) ko
        (encodeLE 4 (emitKN (emitKN k)))) ∧
      sF.mem rb = some (splice R (rof + 12) (encodeLE 4 st)) := by
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 sp,
    .int IntTy.i32 st, .ptr rb rof]
  let frame : State := ⟨frameLocals n4Func.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, n4Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, n4Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.int IntTy.u32 sp) := by simp [frame, vs, n4Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.int IntTy.i32 st) := by simp [frame, vs, n4Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.ptr rb rof) := by simp [frame, vs, n4Func, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfO : frame.mem ob = some O := by simp [frame, hO]
  have hfK : frame.mem kb = some K := by simp [frame, hK]
  have hfR : frame.mem rb = some R := by simp [frame, hR]
  have hfload : Memory.load frame.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k) := by simpa [frame] using hload
  have hfro : frame.ro = false := by simp [frame, hro]
  obtain ⟨sF, hrun, hOf, hKf, hRf, _⟩ :=
    n4_refines frame ob oo kb ko rb rof O K R sp st k
      hf0 hf1 hf2 hf3 hf4 hfO hfK hfR hfload hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff
      hneOK hneOR hneKR hfro
  have hrun2 : BlockRunsCall n4BridgeProg frame n4Func 0 (.ret none) sF := by
    change BlockRunsCall (n4SplitProg ++ #[n4Func, n4BridgeFunc]) frame n4Func 0 (.ret none) sF
    exact blockRunsCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc])
      (blockRunsCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc])
        (blockRunsCall_weaken_append (p := n4DecisionProg) (q := #[d02Func])
          (blockRunsCall_weaken_append (p := gtProg) (q := #[combineFunc])
            (blockRunsCall_weaken_append (p := prog) (q := #[gtFunc]) hrun))))
  have hf : n4BridgeProg.getFunc fid_n4core = some n4Func := by
    change (n4SplitProg ++ #[n4Func, n4BridgeFunc])[n4SplitProg.size]? = some n4Func
    simp
  have hargs : readArgs s.locals #[0, 1, 5, 6, 2] =
      some #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 sp, .int IntTy.i32 st, .ptr rb rof] := by
    simp [readArgs, h0, h1, h5, h6, h2]
  have hstep := StepCall.callNone (p := n4BridgeProg) (f := fid_n4core)
    (args := #[0, 1, 5, 6, 2]) (vs := vs) (fn := n4Func) (v := none)
    (s' := sF) hargs hf rfl hrun2
  exact ⟨{ s with mem := sF.mem }, hstep, hOf, hKf, hRf⟩

theorem n4_bridge_refines
    (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (k d02 d13 tie : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr rb rof))
    (h20 : s.locals 20 = some (.int IntTy.u32 d02))
    (h21 : s.locals 21 = some (.int IntTy.u32 d13))
    (h22 : s.locals 22 = some (.int IntTy.u32 tie))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hR : s.mem rb = some R)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length) (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hb0' : oo + emitI (emitKN k) * 4 + 4 ≤ O.length)
    (hb1' : oo + emitI1 (emitKN k) * 4 + 4 ≤ O.length)
    (hb2' : oo + emitI2 (emitKN k) * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hRoff : rof + 12 + 4 ≤ R.length)
    (hd0 : d02 = 0 ∨ d02 = 1) (hd1 : d13 = 0 ∨ d13 = 1)
    (ht : tie = 0 ∨ tie = 1)
    (hneOK : ob ≠ kb) (hneOR : ob ≠ rb) (hneKR : kb ≠ rb) (hro : s.ro = false) :
    let sp := splitStatus d02 d13 tie
    let dg := degStatus d02 d13
    ∃ sF, BlockRunsCall n4BridgeProg s n4BridgeFunc 0 (.ret none) sF ∧
      sF.mem ob = some (if sp = 0 then
          let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
          let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
          let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 3);
          let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 1);
          let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2);
          splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)
        else
          let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0);
          let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 1);
          let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 2);
          let O4 := splice O3 (oo + emitI (emitKN k) * 4) (encodeLE 4 0);
          let O5 := splice O4 (oo + emitI1 (emitKN k) * 4) (encodeLE 4 2);
          splice O5 (oo + emitI2 (emitKN k) * 4) (encodeLE 4 3)) ∧
      sF.mem kb = some (splice (splice K ko (encodeLE 4 (emitKN k))) ko
        (encodeLE 4 (emitKN (emitKN k)))) ∧
      sF.mem rb = some (splice R (rof + 12) (encodeLE 4 dg)) := by
  dsimp only
  let P := n4SplitResult d02 d13 tie
  have hsplit0 := n4_split_call_summary s 30 d02 d13 tie 20 21 22 h20 h21 h22 hd0 hd1 ht
  have hsplit : StepCall n4BridgeProg s (.call (some 30) fid_n4Split #[20,21,22]) .normal
      { s with locals := s.locals.upd 30 (.int IntTy.u32 P) } := by
    change StepCall (n4SplitProg ++ #[n4Func, n4BridgeFunc]) s
      (.call (some 30) fid_n4Split #[20,21,22]) .normal
      { s with locals := s.locals.upd 30 (.int IntTy.u32 P) }
    exact stepCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc]) hsplit0
  let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 P) }
  let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.u32 2) }
  have hc31 : StepCall n4BridgeProg u1 (.const 31 (.int IntTy.u32 2)) .normal u2 :=
    StepCall.lift StepF.const
  let u3 := { u2 with locals := u2.locals.upd 5 (.int IntTy.u32 (P % 2)) }
  have hmod : StepCall n4BridgeProg u2 (.bin 5 .mod (some IntTy.u32) 30 31) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 P) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (P % 2))
    · simp [u3, u2, u1, Locals.upd]
    · simp [u3, u2, u1, Locals.upd]
    · rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp [P, n4SplitResult, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32,
          IntTy.wrap, IntTy.modulus]
  let u4 := { u3 with locals := u3.locals.upd 40 (.int IntTy.u32 (P / 2)) }
  have hdiv : StepCall n4BridgeProg u3 (.bin 40 .div (some IntTy.u32) 30 31) .normal u4 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 P) (vb := .int IntTy.u32 2)
      (v := .int IntTy.u32 (P / 2))
    · simp [u3, u2, u1, Locals.upd]
    · simp [u3, u2, u1, Locals.upd]
    · rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp [P, n4SplitResult, Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32,
          IntTy.wrap, IntTy.modulus]
  let u5 := { u4 with locals := u4.locals.upd 6 (.int IntTy.i32 (P / 2)) }
  have hcast : StepCall n4BridgeProg u4 (.cast 6 IntTy.i32 40) .normal u5 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.u32 (P / 2)) (v := .int IntTy.i32 (P / 2))
    · simp [u5, u4, Locals.upd]
    · rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp [P, n4SplitResult, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.u32, IntTy.i32]
  have hparts := n4_split_result_parts d02 d13 tie hd0 hd1 ht
  have hpm : P % 2 = splitStatus d02 d13 tie := by simpa [P] using hparts.1
  have hpd : P / 2 = degStatus d02 d13 := by simpa [P] using hparts.2
  obtain ⟨u6, hcore, hOf, hKf, hRf⟩ :=
    n4_core_bridge_summary u5 ob oo kb ko rb rof O K R (splitStatus d02 d13 tie)
      (degStatus d02 d13) k
      (by simp [u5, u4, u3, u2, u1, Locals.upd, h0])
      (by simp [u5, u4, u3, u2, u1, Locals.upd, h1])
      (by simp [u5, u4, u3, u2, u1, Locals.upd, h2])
      (by simp [u5, u4, u3, u2, u1, Locals.upd, hpm])
      (by simp [u5, u4, u3, u2, u1, Locals.upd, hpd])
      (by simp [u5, u4, u3, u2, u1, hO]) (by simp [u5, u4, u3, u2, u1, hK])
      (by simp [u5, u4, u3, u2, u1, hR])
      (by simpa [u5, u4, u3, u2, u1] using hload)
      hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff hneOK hneOR hneKR
      (by simp [u5, u4, u3, u2, u1, hro])
  have hret : StepCall n4BridgeProg u6 (.ret none) (.ret none) u6 := StepCall.lift StepF.retNone
  have hrun : BlockRunsCall n4BridgeProg s n4BridgeFunc 0 (.ret none) u6 := by
    unfold n4BridgeFunc
    exact BlockRunsCall.ret (RunsCall.step hsplit <| RunsCall.step hc31 <|
      RunsCall.step hmod <| RunsCall.step hdiv <| RunsCall.step hcast <|
      RunsCall.step hcore (RunsCall.stop hret (by simp)))
  exact ⟨u6, hrun, hOf, hKf, hRf⟩

end Obj.C0
