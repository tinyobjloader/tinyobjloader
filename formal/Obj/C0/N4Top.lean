import Obj.C0.DiagTie
import Obj.C0.N4Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Full n==4: compute decisions from memory and call the bridge

Registers: 10..17 = 8 p2d f64 values, 40..51 = 12 point f64 values,
30 = eps. Results: d02 (64), d13 (65), tie (66).
-/

def fid_orient_top : Nat := n4BridgeProg.size
def fid_bridge_top : Nat := n4BridgeProg.size + 1
def fid_diagTie_top : Nat := n4BridgeProg.size + 2

def n4TopFunc : Func where
  params := #[0, 1, 2, 10, 11, 12, 13, 14, 15, 16, 17, 30,
    40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  entry := 0
  blocks := #[
    [.call (some 60) fid_orient_top #[10, 11, 12, 13, 14, 15],
     .call (some 61) fid_orient_top #[10, 11, 14, 15, 16, 17],
     .call (some 62) fid_orient_top #[12, 13, 14, 15, 16, 17],
     .call (some 63) fid_orient_top #[12, 13, 16, 17, 10, 11],
     .mov 70 60, .mov 71 61, .mov 72 30,
     .call (some 20) fid_d02 #[70, 71, 72],
     .cast 20 IntTy.u32 20,
     .mov 70 62, .mov 71 63,
     .call (some 21) fid_d02 #[70, 71, 72],
     .cast 21 IntTy.u32 21,
     .call (some 22) fid_diagTie_top #[40,41,42,43,44,45,46,47,48,49,50,51],
     .call none fid_bridge_top #[0, 1, 2, 20, 21, 22],
     .ret none].toArray
  ]

def n4TopProg : Prog := n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc, diagTieFunc]

theorem orient2d_top_summary (s : State) (dst : Reg)
    (r0 r1 r2 r3 r4 r5 : Reg) (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals r0 = some (.f64 a0)) (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0)) (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0)) (h5 : s.locals r5 = some (.f64 c1)) :
    StepCall n4TopProg s
      (.call (some dst) fid_orient_top #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)) } := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hrun2 : BlockRunsCall n4TopProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF := by
    change BlockRunsCall (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc, diagTieFunc]) frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF
    exact blockRunsCall_weaken_append (p := n4BridgeProg) (q := #[orient2dFunc, n4BridgeFunc, diagTieFunc])
      (blockRunsCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc])
        (blockRunsCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc])
          (blockRunsCall_weaken_append (p := n4DecisionProg) (q := #[d02Func])
            (blockRunsCall_weaken_append (p := gtProg) (q := #[combineFunc])
              (blockRunsCall_weaken_append (p := prog) (q := #[gtFunc]) hrun)))))
  have hf : n4TopProg.getFunc fid_orient_top = some orient2dFunc := by
    change (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc, diagTieFunc])[n4BridgeProg.size]? = some orient2dFunc
    simp
  have hstep := StepCall.callSome (p := n4TopProg) (dst := dst) (f := fid_orient_top)
    (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := orient2dFunc)
    (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) hf rfl hrun2
  simpa [frame, hmem] using hstep

theorem n4_top_orients_refines
    (s : State) (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7)) :
    ∃ sF, RunsCall n4TopProg s
      [.call (some 60) fid_orient_top #[10, 11, 12, 13, 14, 15],
       .call (some 61) fid_orient_top #[10, 11, 14, 15, 16, 17],
       .call (some 62) fid_orient_top #[12, 13, 14, 15, 16, 17],
       .call (some 63) fid_orient_top #[12, 13, 16, 17, 10, 11]] .normal sF ∧
      sF.locals 60 = some (.f64 (orient2d q0 q1 q2 q3 q4 q5)) ∧
      sF.locals 61 = some (.f64 (orient2d q0 q1 q4 q5 q6 q7)) ∧
      sF.locals 62 = some (.f64 (orient2d q2 q3 q4 q5 q6 q7)) ∧
      sF.locals 63 = some (.f64 (orient2d q2 q3 q6 q7 q0 q1)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ x, x ≠ 60 → x ≠ 61 → x ≠ 62 → x ≠ 63 → sF.locals x = s.locals x) := by
  let u1 := { s with locals := s.locals.upd 60 (.f64 (orient2d q0 q1 q2 q3 q4 q5)) }
  have h1 : StepCall n4TopProg s (.call (some 60) fid_orient_top #[10,11,12,13,14,15]) .normal u1 := by
    simpa [u1] using orient2d_top_summary s 60 10 11 12 13 14 15 q0 q1 q2 q3 q4 q5 h10 h11 h12 h13 h14 h15
  let u2 := { u1 with locals := u1.locals.upd 61 (.f64 (orient2d q0 q1 q4 q5 q6 q7)) }
  have h2 : StepCall n4TopProg u1 (.call (some 61) fid_orient_top #[10,11,14,15,16,17]) .normal u2 := by
    simpa [u2, u1, Locals.upd] using orient2d_top_summary u1 61 10 11 14 15 16 17
      q0 q1 q4 q5 q6 q7
      (by simpa [u1, Locals.upd] using h10) (by simpa [u1, Locals.upd] using h11)
      (by simpa [u1, Locals.upd] using h14) (by simpa [u1, Locals.upd] using h15)
      (by simpa [u1, Locals.upd] using h16) (by simpa [u1, Locals.upd] using h17)
  let u3 := { u2 with locals := u2.locals.upd 62 (.f64 (orient2d q2 q3 q4 q5 q6 q7)) }
  have h3 : StepCall n4TopProg u2 (.call (some 62) fid_orient_top #[12,13,14,15,16,17]) .normal u3 := by
    simpa [u3, u2, Locals.upd] using orient2d_top_summary u2 62 12 13 14 15 16 17
      q2 q3 q4 q5 q6 q7
      (by simpa [u2, u1, Locals.upd] using h12) (by simpa [u2, u1, Locals.upd] using h13)
      (by simpa [u2, u1, Locals.upd] using h14) (by simpa [u2, u1, Locals.upd] using h15)
      (by simpa [u2, u1, Locals.upd] using h16) (by simpa [u2, u1, Locals.upd] using h17)
  let u4 := { u3 with locals := u3.locals.upd 63 (.f64 (orient2d q2 q3 q6 q7 q0 q1)) }
  have h4 : StepCall n4TopProg u3 (.call (some 63) fid_orient_top #[12,13,16,17,10,11]) .normal u4 := by
    simpa [u4, u3, Locals.upd] using orient2d_top_summary u3 63 12 13 16 17 10 11
      q2 q3 q6 q7 q0 q1
      (by simpa [u3, u2, u1, Locals.upd] using h12) (by simpa [u3, u2, u1, Locals.upd] using h13)
      (by simpa [u3, u2, u1, Locals.upd] using h16) (by simpa [u3, u2, u1, Locals.upd] using h17)
      (by simpa [u3, u2, u1, Locals.upd] using h10) (by simpa [u3, u2, u1, Locals.upd] using h11)
  refine ⟨u4, (RunsCall.step h1 <| RunsCall.step h2 <|
    RunsCall.step h3 <| RunsCall.step h4 RunsCall.nil), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [u4, u3, u2, u1]
  · simp [u4, u3, u2, u1]
  · intro x hx0 hx1 hx2 hx3
    simp [u4, u3, u2, u1, Locals.upd, hx0, hx1, hx2, hx3]

theorem d02_top_summary (s : State) (dst : Reg) (o1 o2 eps : Nat)
    (r1 r2 r3 : Reg) (hro : s.ro = false)
    (h1 : s.locals r1 = some (.f64 o1))
    (h2 : s.locals r2 = some (.f64 o2))
    (h3 : s.locals r3 = some (.f64 eps)) :
    StepCall n4TopProg s (.call (some dst) fid_d02 #[r1, r2, r3]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (convexDecision o1 o2 eps)) } := by
  have hbase := d02_call_summary_regs s dst o1 o2 eps r1 r2 r3 h1 h2 h3 hro
  change StepCall (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc, diagTieFunc]) s
    (.call (some dst) fid_d02 #[r1, r2, r3]) .normal
    { s with locals := s.locals.upd dst (.int IntTy.i32 (convexDecision o1 o2 eps)) }
  exact stepCall_weaken_append (p := n4BridgeProg) (q := #[orient2dFunc, n4BridgeFunc, diagTieFunc])
    (stepCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc])
      (stepCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc]) hbase))

theorem diagTie_top_summary (s : State) (dst : Reg)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 : Reg)
    (h0 : s.locals r0 = some (.f64 p0)) (h1 : s.locals r1 = some (.f64 p1))
    (h2 : s.locals r2 = some (.f64 p2)) (h3 : s.locals r3 = some (.f64 p3))
    (h4 : s.locals r4 = some (.f64 p4)) (h5 : s.locals r5 = some (.f64 p5))
    (h6 : s.locals r6 = some (.f64 p6)) (h7 : s.locals r7 = some (.f64 p7))
    (h8 : s.locals r8 = some (.f64 p8)) (h9 : s.locals r9 = some (.f64 p9))
    (h10 : s.locals r10 = some (.f64 p10)) (h11 : s.locals r11 = some (.f64 p11)) :
    StepCall n4TopProg s
      (.call (some dst) fid_diagTie_top #[r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.u32 (diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11)) } := by
  let vs : Array Val := #[.f64 p0, .f64 p1, .f64 p2, .f64 p3, .f64 p4, .f64 p5,
    .f64 p6, .f64 p7, .f64 p8, .f64 p9, .f64 p10, .f64 p11]
  let frame : State := ⟨frameLocals diagTieFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 p0) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 p1) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 p2) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 p3) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 p4) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 p5) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf6 : frame.locals 6 = some (.f64 p6) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf7 : frame.locals 7 = some (.f64 p7) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf8 : frame.locals 8 = some (.f64 p8) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf9 : frame.locals 9 = some (.f64 p9) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf10 : frame.locals 10 = some (.f64 p10) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf11 : frame.locals 11 = some (.f64 p11) := by simp [frame, vs, diagTieFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ := diag_tie_refines_gen n4TopProg frame p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11
  have hrun2 : BlockRunsCall n4TopProg frame diagTieFunc 0
      (.ret (some (.int IntTy.u32 (diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11)))) sF := hrun
  have hf : n4TopProg.getFunc fid_diagTie_top = some diagTieFunc := by
    change (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc, diagTieFunc])[fid_diagTie_top]? = some diagTieFunc
    simp [fid_diagTie_top]
  have hstep := StepCall.callSome (p := n4TopProg) (dst := dst) (f := fid_diagTie_top)
    (args := #[r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]) (vs := vs) (fn := diagTieFunc)
    (v := .int IntTy.u32 (diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]) hf rfl hrun2
  simpa [frame, hmem] using hstep

theorem bridge_top_summary (s : State) (ob oo kb ko rb rof : Nat) (O K R : Block)
    (k d02 d13 tie : Nat) (rd02 rd13 rtie : Reg)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr rb rof))
    (h20 : s.locals rd02 = some (.int IntTy.u32 d02))
    (h21 : s.locals rd13 = some (.int IntTy.u32 d13))
    (h22 : s.locals rtie = some (.int IntTy.u32 tie))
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
    ∃ sF, StepCall n4TopProg s (.call none fid_bridge_top #[0, 1, 2, rd02, rd13, rtie]) .normal sF ∧
      sF.mem ob = some (if splitStatus d02 d13 tie = 0 then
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
      sF.mem rb = some (splice R (rof + 12) (encodeLE 4 (degStatus d02 d13))) := by
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr rb rof,
    .int IntTy.u32 d02, .int IntTy.u32 d13, .int IntTy.u32 tie]
  let frame : State := ⟨frameLocals n4BridgeFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, n4BridgeFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, n4BridgeFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr rb rof) := by simp [frame, vs, n4BridgeFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf20 : frame.locals 20 = some (.int IntTy.u32 d02) := by simp [frame, vs, n4BridgeFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf21 : frame.locals 21 = some (.int IntTy.u32 d13) := by simp [frame, vs, n4BridgeFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf22 : frame.locals 22 = some (.int IntTy.u32 tie) := by simp [frame, vs, n4BridgeFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfO : frame.mem ob = some O := by simp [frame, hO]
  have hfK : frame.mem kb = some K := by simp [frame, hK]
  have hfR : frame.mem rb = some R := by simp [frame, hR]
  have hfload : Memory.load frame.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k) := by simpa [frame] using hload
  have hfro : frame.ro = false := by simp [frame, hro]
  obtain ⟨sB, hbody, hOf, hKf, hRf⟩ :=
    n4_bridge_refines frame ob oo kb ko rb rof O K R k d02 d13 tie
      hf0 hf1 hf2 hf20 hf21 hf22 hfO hfK hfR hfload hb0 hb1 hb2 hb0' hb1' hb2'
      hbk hk1lt hRoff hd0 hd1 ht hneOK hneOR hneKR hfro
  have hf : n4TopProg.getFunc fid_bridge_top = some n4BridgeFunc := by
    change (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc, diagTieFunc])[n4BridgeProg.size + 1]? = some n4BridgeFunc
    simp [fid_bridge_top]
  have hargs : readArgs s.locals #[0, 1, 2, rd02, rd13, rtie] =
      some #[.ptr ob oo, .ptr kb ko, .ptr rb rof,
        .int IntTy.u32 d02, .int IntTy.u32 d13, .int IntTy.u32 tie] := by
    simp [readArgs, h0, h1, h2, h20, h21, h22]
  have hbody2 : BlockRunsCall n4TopProg frame n4BridgeFunc 0 (.ret none) sB := by
    change BlockRunsCall (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc, diagTieFunc]) frame n4BridgeFunc 0 (.ret none) sB
    exact blockRunsCall_weaken_append (p := n4BridgeProg) (q := #[orient2dFunc, n4BridgeFunc, diagTieFunc]) hbody
  have hstep := StepCall.callNone (p := n4TopProg) (f := fid_bridge_top)
    (args := #[0, 1, 2, rd02, rd13, rtie]) (vs := vs) (fn := n4BridgeFunc) (v := none)
    (s' := sB) hargs hf rfl hbody2
  exact ⟨{ s with mem := sB.mem }, hstep, hOf, hKf, hRf⟩

theorem n4_full_refines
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
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length) (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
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
    ∃ sF, BlockRunsCall n4TopProg s n4TopFunc 0 (.ret none) sF ∧
      sF.mem ob = some (if splitStatus
          (convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps)
          (convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps)
          (diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) = 0 then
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
      sF.mem rb = some (splice R (rof + 12)
        (encodeLE 4 (degStatus
          (convexDecision (orient2d q0 q1 q2 q3 q4 q5) (orient2d q0 q1 q4 q5 q6 q7) eps)
          (convexDecision (orient2d q2 q3 q4 q5 q6 q7) (orient2d q2 q3 q6 q7 q0 q1) eps)))) := by
  let o012 := orient2d q0 q1 q2 q3 q4 q5
  let o023 := orient2d q0 q1 q4 q5 q6 q7
  let o123 := orient2d q2 q3 q4 q5 q6 q7
  let o130 := orient2d q2 q3 q6 q7 q0 q1
  let d02v := convexDecision o012 o023 eps
  let d13v := convexDecision o123 o130 eps
  let tiev := diagTie p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  let u1 := { s with locals := s.locals.upd 60 (.f64 o012) }
  have st1 : StepCall n4TopProg s (.call (some 60) fid_orient_top #[10,11,12,13,14,15]) .normal u1 := by
    simpa [u1, o012, Locals.upd] using orient2d_top_summary s 60 10 11 12 13 14 15 q0 q1 q2 q3 q4 q5 h10 h11 h12 h13 h14 h15
  let u2 := { u1 with locals := u1.locals.upd 61 (.f64 o023) }
  have st2 : StepCall n4TopProg u1 (.call (some 61) fid_orient_top #[10,11,14,15,16,17]) .normal u2 := by
    simpa [u2, u1, Locals.upd, o023] using orient2d_top_summary u1 61 10 11 14 15 16 17
      q0 q1 q4 q5 q6 q7
      (by simpa [u1, Locals.upd] using h10) (by simpa [u1, Locals.upd] using h11)
      (by simpa [u1, Locals.upd] using h14) (by simpa [u1, Locals.upd] using h15)
      (by simpa [u1, Locals.upd] using h16) (by simpa [u1, Locals.upd] using h17)
  let u3 := { u2 with locals := u2.locals.upd 62 (.f64 o123) }
  have st3 : StepCall n4TopProg u2 (.call (some 62) fid_orient_top #[12,13,14,15,16,17]) .normal u3 := by
    simpa [u3, u2, Locals.upd, o123] using orient2d_top_summary u2 62 12 13 14 15 16 17
      q2 q3 q4 q5 q6 q7
      (by simpa [u2, u1, Locals.upd] using h12) (by simpa [u2, u1, Locals.upd] using h13)
      (by simpa [u2, u1, Locals.upd] using h14) (by simpa [u2, u1, Locals.upd] using h15)
      (by simpa [u2, u1, Locals.upd] using h16) (by simpa [u2, u1, Locals.upd] using h17)
  let u4 := { u3 with locals := u3.locals.upd 63 (.f64 o130) }
  have st4 : StepCall n4TopProg u3 (.call (some 63) fid_orient_top #[12,13,16,17,10,11]) .normal u4 := by
    simpa [u4, u3, Locals.upd, o130] using orient2d_top_summary u3 63 12 13 16 17 10 11
      q2 q3 q6 q7 q0 q1
      (by simpa [u3, u2, u1, Locals.upd] using h12) (by simpa [u3, u2, u1, Locals.upd] using h13)
      (by simpa [u3, u2, u1, Locals.upd] using h16) (by simpa [u3, u2, u1, Locals.upd] using h17)
      (by simpa [u3, u2, u1, Locals.upd] using h10) (by simpa [u3, u2, u1, Locals.upd] using h11)
  let hor : RunsCall n4TopProg s
      [.call (some 60) fid_orient_top #[10, 11, 12, 13, 14, 15],
       .call (some 61) fid_orient_top #[10, 11, 14, 15, 16, 17],
       .call (some 62) fid_orient_top #[12, 13, 14, 15, 16, 17],
       .call (some 63) fid_orient_top #[12, 13, 16, 17, 10, 11]] .normal u4 :=
    RunsCall.step st1 <| RunsCall.step st2 <| RunsCall.step st3 <| RunsCall.step st4 RunsCall.nil
  let u5 := { u4 with locals := u4.locals.upd 70 (.f64 o012) }
  have hm70 : StepCall n4TopProg u4 (.mov 70 60) .normal u5 := by
    apply StepCall.lift; apply StepF.mov
    simp [u5, u4, u3, u2, u1, Locals.upd, o012]
  let u6 := { u5 with locals := u5.locals.upd 71 (.f64 o023) }
  have hm71 : StepCall n4TopProg u5 (.mov 71 61) .normal u6 := by
    apply StepCall.lift; apply StepF.mov
    simp [u6, u5, u4, u3, u2, u1, Locals.upd, o023]
  let u7 := { u6 with locals := u6.locals.upd 72 (.f64 eps) }
  have hm72 : StepCall n4TopProg u6 (.mov 72 30) .normal u7 := by
    apply StepCall.lift; apply StepF.mov
    simpa [u7, u6, u5, u4, u3, u2, u1, Locals.upd] using h30
  let u8 := { u7 with locals := u7.locals.upd 20 (.int IntTy.i32 d02v) }
  have hd02a : StepCall n4TopProg u7 (.call (some 20) fid_d02 #[70, 71, 72]) .normal u8 := by
    simpa [u8, d02v] using d02_top_summary u7 20 o012 o023 eps 70 71 72
      (by simp [u7, u6, u5, u4, u3, u2, u1, hro, Locals.upd])
      (by simp [u7, u6, u5, u4, u3, Locals.upd]) (by simp [u7, u6, Locals.upd])
      (by simp [u7, Locals.upd])
  let u9 := { u8 with locals := u8.locals.upd 20 (.int IntTy.u32 d02v) }
  have hc20 : StepCall n4TopProg u8 (.cast 20 IntTy.u32 20) .normal u9 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.i32 d02v) (v := .int IntTy.u32 d02v)
    · simp [u9, u8, Locals.upd]
    · rcases hd0 with hd0h | hd0h <;> simp [d02v, o012, o023, hd0h, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
  let u10 := { u9 with locals := u9.locals.upd 70 (.f64 o123) }
  have hm70b : StepCall n4TopProg u9 (.mov 70 62) .normal u10 := by
    apply StepCall.lift; apply StepF.mov
    simp [u10, u9, u8, u7, u6, u5, u4, u3, Locals.upd, o123]
  let u11 := { u10 with locals := u10.locals.upd 71 (.f64 o130) }
  have hm71b : StepCall n4TopProg u10 (.mov 71 63) .normal u11 := by
    apply StepCall.lift; apply StepF.mov
    simp [u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd, o130]
  let u12 := { u11 with locals := u11.locals.upd 21 (.int IntTy.i32 d13v) }
  have hd02b : StepCall n4TopProg u11 (.call (some 21) fid_d02 #[70, 71, 72]) .normal u12 := by
    simpa [u12, d13v] using d02_top_summary u11 21 o123 o130 eps 70 71 72
      (by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hro, Locals.upd])
      (by simp [u11, u10, u9, Locals.upd]) (by simp [u11, u10, Locals.upd])
      (by simp [u11, u10, u9, u8, u7, Locals.upd])
  let u13 := { u12 with locals := u12.locals.upd 21 (.int IntTy.u32 d13v) }
  have hc21 : StepCall n4TopProg u12 (.cast 21 IntTy.u32 21) .normal u13 := by
    apply StepCall.lift
    apply StepF.cast (va := .int IntTy.i32 d13v) (v := .int IntTy.u32 d13v)
    · simp [u13, u12, Locals.upd]
    · rcases hd1 with hd1h | hd1h <;> simp [d13v, o123, o130, hd1h, Memory.evalCast, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.u32]
  let u14 := { u13 with locals := u13.locals.upd 22 (.int IntTy.u32 tiev) }
  have htie : StepCall n4TopProg u13
      (.call (some 22) fid_diagTie_top #[40,41,42,43,44,45,46,47,48,49,50,51]) .normal u14 := by
    simpa [u14, tiev] using diagTie_top_summary u13 22 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      40 41 42 43 44 45 46 47 48 49 50 51
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h40, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h41, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h42, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h43, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h44, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h45, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h46, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h47, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h48, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h49, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h50, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h51, Locals.upd])
  obtain ⟨u15, hbr, hOf, hKf, hRf⟩ :=
    bridge_top_summary u14 ob oo kb ko rb rof O K R k d02v d13v tiev 20 21 22
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h0, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h1, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, h2, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, Locals.upd, d02v])
      (by simp [u14, u13, u12, Locals.upd, d13v])
      (by simp [u14, Locals.upd, tiev])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hO, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hK, Locals.upd])
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hR, Locals.upd])
      (by simpa [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Locals.upd] using hload)
      hb0 hb1 hb2 hb0' hb1' hb2' hbk hk1lt hRoff
      (by simpa [d02v, o012, o023] using hd0)
      (by simpa [d13v, o123, o130] using hd1)
      (by simpa [tiev] using ht) hneOK hneOR hneKR
      (by simp [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hro, Locals.upd])
  have hret : StepCall n4TopProg u15 (.ret none) (.ret none) u15 := StepCall.lift StepF.retNone
  have hrest : RunsCall n4TopProg u4
      [.mov 70 60, .mov 71 61, .mov 72 30,
       .call (some 20) fid_d02 #[70, 71, 72],
       .cast 20 IntTy.u32 20,
       .mov 70 62, .mov 71 63,
       .call (some 21) fid_d02 #[70, 71, 72],
       .cast 21 IntTy.u32 21,
       .call (some 22) fid_diagTie_top #[40,41,42,43,44,45,46,47,48,49,50,51],
       .call none fid_bridge_top #[0, 1, 2, 20, 21, 22],
       .ret none] (.ret none) u15 := by
    exact RunsCall.step hm70 <| RunsCall.step hm71 <| RunsCall.step hm72 <|
      RunsCall.step hd02a <| RunsCall.step hc20 <| RunsCall.step hm70b <|
      RunsCall.step hm71b <| RunsCall.step hd02b <| RunsCall.step hc21 <|
      RunsCall.step htie <| RunsCall.step hbr (RunsCall.stop hret (by simp))
  have hrun : BlockRunsCall n4TopProg s n4TopFunc 0 (.ret none) u15 := by
    unfold n4TopFunc
    exact BlockRunsCall.ret (hor.append_normal hrest)
  exact ⟨u15, hrun, by simpa [d02v, d13v, tiev, o012, o023, o123, o130] using hOf,
    hKf, by simpa [d02v, d13v, o012, o023, o123, o130] using hRf⟩

end Obj.C0
