import Obj.C0.EarGeom
import Obj.C0.Orient2d
import Obj.C0.EarFlatDecision
import Obj.C0.SpliceLen
import Obj.C0.EarOneIter
import Obj.C0.EarFinish

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Memory-bearing ear loop body

One loop-body step calls the proved `earOneIterFunc` (emit + relink) and then
decrements `remaining` in the caller. This is the memory-bearing counterpart
of `earCoreFunc`'s remaining-only body.
-/

def fid_memIter : Nat := prog.size + 2

theorem fid_memIter_correct :
    earOneIterProg.getFunc fid_memIter = some earOneIterFunc := by
  simp [earOneIterProg, earClipStepProg, fid_memIter, Prog.getFunc]


def fid_earOrient2d : Nat := earOneIterProg.size + 1

def earMemLoopFunc : Func where
  params := #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81]
  entry := 0
  blocks := #[
    [.const 30 (.int IntTy.u32 1),
     .bin 31 .sub (some IntTy.u32) 30 60,
     .bin 32 .mul (some IntTy.u32) 62 31,
     .bin 33 .band (some IntTy.u32) 60 61,
     .bin 34 .add (some IntTy.u32) 63 30,
     .bin 35 .mul (some IntTy.u32) 34 33,
     .bin 36 .mul (some IntTy.u32) 63 31,
     .bin 37 .bor (some IntTy.u32) 35 36,
     .bin 39 .sub (some IntTy.u32) 30 61,
     .bin 38 .band (some IntTy.u32) 60 39,
     .mov 63 37,
     .const 50 (.int IntTy.u32 3),
     .bin 51 .gt (some IntTy.u32) 12 50,
     .branch 51 5 2].toArray,
    [.call (some 70) 9 #[65],
     .fbin 71 .mul .f64 66 65,
     .fbin 72 .le .f64 70 67,
     .fbin 73 .gt .f64 71 67,
     .const 74 (.int IntTy.i32 1),
     .bin 75 .sub (some IntTy.i32) 74 68,
     .bin 76 .band (some IntTy.i32) 73 75,
     .bin 77 .bor (some IntTy.i32) 72 76,
     .mov 38 77,
     .branch 38 3 4].toArray,
    [.mov 20 15,
     .index 30 2 20 4,
     .load 21 (.int IntTy.u32) 30,
     .index 31 2 21 4,
     .load 22 (.int IntTy.u32) 31,
     .call none 8 #[0, 1, 20, 21, 22],
     .ret none].toArray,
    [.call none fid_memIter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22],
     .const 64 (.int IntTy.u32 1),
     .bin 12 .sub (some IntTy.u32) 12 64,
     .jump 0].toArray,
    [.mov 21 22,
     .mov 15 22,
     .index 30 2 21 4,
     .load 22 (.int IntTy.u32) 30,
     .const 64 (.int IntTy.u32 1),
     .bin 62 .add (some IntTy.u32) 62 64,
     .jump 0].toArray,
    [.mov 82 0, .mov 83 1, .mov 84 2, .mov 85 3,
     .index 86 81 20 8, .load 0 (.f64) 86, .field 87 86 4, .load 1 (.f64) 87,
     .index 86 81 21 8, .load 2 (.f64) 86, .field 87 86 4, .load 3 (.f64) 87,
     .index 86 81 22 8, .load 4 (.f64) 86, .field 87 86 4, .load 5 (.f64) 87,
     .call (some 88) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
     .mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
     .mov 65 88,
     .jump 1].toArray
  ]

theorem earMemLoopFunc_block4 : earMemLoopFunc.block 4 =
  [Instr.mov 21 22, Instr.mov 15 22, .index 30 2 21 4,
   .load 22 (.int IntTy.u32) 30, .const 64 (Val.int IntTy.u32 1),
   .bin 62 BinOp.add (some IntTy.u32) 62 64, .jump 0] := rfl

theorem earMemLoopFunc_block5 : earMemLoopFunc.block 5 =
  [Instr.mov 82 0, Instr.mov 83 1, Instr.mov 84 2, Instr.mov 85 3,
   .index 86 81 20 8, .load 0 (.f64) 86, .field 87 86 4, .load 1 (.f64) 87,
   .index 86 81 21 8, .load 2 (.f64) 86, .field 87 86 4, .load 3 (.f64) 87,
   .index 86 81 22 8, .load 4 (.f64) 86, .field 87 86 4, .load 5 (.f64) 87,
   .call (some 88) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
   .mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
   .mov 65 88, .jump 1] := rfl

def earMemLoopProg : Prog := earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]
def fid_earFlatDecisionCanon : Nat := earOneIterProg.size + 2
def fid_p2dPointCanon : Nat := earOneIterProg.size + 3

theorem fid_earFlatDecisionCanon_correct :
    earMemLoopProg.getFunc fid_earFlatDecisionCanon = some earFlatDecisionFunc := by
  simp [earMemLoopProg, fid_earFlatDecisionCanon, Prog.getFunc]

theorem fid_earOrient2d_correct :
    earMemLoopProg.getFunc fid_earOrient2d = some orient2dFunc := by
  simp [earMemLoopProg, fid_earOrient2d, Prog.getFunc]

theorem fid_p2dPointCanon_correct :
    earMemLoopProg.getFunc fid_p2dPointCanon = some p2dPointFunc := by
  simp [earMemLoopProg, fid_p2dPointCanon, Prog.getFunc]

theorem ear_p2d_point_call (s : State) (p2b p2o i : Nat) (P2 : Block)
    (h0 : s.locals 0 = some (.ptr p2b p2o))
    (h1 : s.locals 1 = some (.int IntTy.u32 i))
    (hP2 : s.mem p2b = some P2)
    (hbound : p2o + i * 8 + 12 ≤ P2.length) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earMemLoopProg s p2dPointFunc 0 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (pf64d P2 p2o (i * 8))) ∧
      sF.locals 3 = some (.f64 (pf64d P2 p2o (i * 8 + 4))) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  let p : Val := .ptr p2b (p2o + i * 8)
  let s1 : State := { s with locals := s.locals.upd 4 p }
  have hidx : StepCall earMemLoopProg s (.index 4 0 1 8) .normal s1 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr p2b p2o) (t := IntTy.u32) (n := i) (p' := p)
    · simpa [s1] using h0
    · simpa [s1] using h1
    · simp [p, Memory.ptrAddN, hP2]
      omega
  let s2 : State := { s1 with locals := s1.locals.upd 2 (.f64 (pf64d P2 p2o (i * 8))) }
  have hld2 : StepCall earMemLoopProg s1 (.load 2 (.f64) 4) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := p) (v := .f64 (pf64d P2 p2o (i * 8)))
    · simp [s2, s1, Locals.upd]
    · have hb : p2o + i * 8 + 8 ≤ P2.length := by omega
      have hb' : p2o + (i * 8 + 8) ≤ P2.length := by omega
      simp [p, Memory.load, readBytes, pf64d, hP2, hb, hb', s1]
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.ptr p2b (p2o + i * 8 + 4)) }
  have hfld : StepCall earMemLoopProg s2 (.field 5 4 4) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := p) (p' := .ptr p2b (p2o + i * 8 + 4))
    · rfl
    · simp [p, s2, s1, Memory.ptrAddN, hP2]
      omega
  let s4 : State := { s3 with locals := s3.locals.upd 3 (.f64 (pf64d P2 p2o (i * 8 + 4))) }
  have hld3 : StepCall earMemLoopProg s3 (.load 3 (.f64) 5) .normal s4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + i * 8 + 4)) (v := .f64 (pf64d P2 p2o (i * 8 + 4)))
    · simp [s4, s3, Locals.upd]
    · have hb : p2o + i * 8 + 4 + 8 ≤ P2.length := by omega
      have hb' : p2o + (i * 8 + 4) + 8 ≤ P2.length := by omega
      have hb'' : p2o + (i * 8 + 4) = p2o + i * 8 + 4 := by omega
      simp [Memory.load, readBytes, pf64d, hP2, hb, hb', hb'', s3, s2, s1]
  have hret : StepCall earMemLoopProg s4 (.ret none) (.ret none) s4 :=
    StepCall.lift StepF.retNone
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_⟩
  · exact BlockRunsCall.ret (by
      unfold p2dPointFunc
      exact RunsCall.step hidx (RunsCall.step hld2
        (RunsCall.step hfld (RunsCall.step hld3
          (RunsCall.stop (rest := []) hret (by simp))))))
  · rfl
  · rfl
  · rfl
  · rfl

def earOFoldStep (O : Block) (oo k prev cur next : Nat) : Block :=
  let O1 := splice O (oo + emitI k * 4) (encodeLE 4 prev)
  let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 cur)
  splice O2 (oo + emitI2 k * 4) (encodeLE 4 next)

structure EarIterResult (s sf : State) (ob oo kb ko nb no pb po : Nat)
    (O K N P : Block) (rem k prev cur b c : Nat) : Prop where
  remLocal : sf.locals 12 = some (.int IntTy.u32 (rem - 1))
  progress : (rem - 1) < rem
  blocks : ∃ NF PF, sf.mem ob = some (earOFoldStep O oo k prev cur b) ∧
    sf.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
    sf.mem nb = some NF ∧ sf.mem pb = some PF ∧
    ((sf.mem ob).getD ([] : Block)).length = O.length ∧
    ((sf.mem kb).getD ([] : Block)).length = K.length ∧
    ((sf.mem nb).getD ([] : Block)).length = N.length ∧
    ((sf.mem pb).getD ([] : Block)).length = P.length ∧
    Memory.load sf.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 (emitKN k)) ∧
    Cell NF (no + cur * 4) 4 b ∧ Cell NF (no + b * 4) 4 c
  pres : LocalPres sf s
  roSame : sf.ro = s.ro
  memOther : ∀ b, b ≠ ob → b ≠ kb → b ≠ nb → b ≠ pb → sf.mem b = s.mem b

theorem ear_mem_body_step
    (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur next d rem : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hnidx : no + prev * 4 + 4 ≤ N.length) (hcellCur : Cell N (no + cur * 4) 4 next)
    (hcellNext : Cell N (no + next * 4) 4 d)
    (hposA : no + cur * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cur * 4)
    (hposB : no + next * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + next * 4)
    (hpidx : po + next * 4 + 4 ≤ P.length)
    (hrem : 3 < rem) (hrem32 : rem < 2 ^ 32)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 3) (.jump 0) sF ∧
      EarIterResult s sF ob oo kb ko nb no pb po O K N P rem k prev cur next d := by
  -- call earOneIterFunc through a frame
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr nb no, .ptr pb po,
    .int IntTy.u32 rem, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 prev, .int IntTy.u32 cur, .int IntTy.u32 next]
  have hf0 : earOneIterProg.getFunc fid_memIter = some earOneIterFunc := by
    simp [earOneIterProg, earClipStepProg, Prog.getFunc, fid_memIter]
  have hf : earMemLoopProg.getFunc fid_memIter = some earOneIterFunc := by
    exact getFunc_weaken_append (p := earOneIterProg) (q := #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) hf0
  have hargs : readArgs s.locals #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3, h12, h13, h14, h20, h21, h22]
  let frame : State := ⟨frameLocals earOneIterFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr nb no) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.ptr pb po) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12 : frame.locals 12 = some (.int IntTy.u32 rem) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf20 : frame.locals 20 = some (.int IntTy.u32 prev) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf21 : frame.locals 21 = some (.int IntTy.u32 cur) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf22 : frame.locals 22 = some (.int IntTy.u32 next) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hOf, hKf, hNf, hPf, hOther, hLt⟩ :=
    ear_one_iter_refines frame ob oo kb ko nb no pb po O K N P k prev cur next rem
      hf0 hf1 hf2 hf3 hf12 (by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
      (by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
      hf20 hf21 hf22
      (by simp [frame, hneON, hneKN, hO]) (by simp [frame, hneKN, hneKP, hK])
      (by simp [frame, hneON, hneNP, hN]) (by simp [frame, hneOP, hneKP, hP])
      (by simpa [frame] using hload) hb0 hb1 hb2 hbk hnidx hpidx
      hrem hrem32 hneOK hneON hneOP hneKN hneKP hneNP (by simp [frame, hro])
  have hBody' : BlockRunsCall earMemLoopProg frame earOneIterFunc 0 (.ret none) sB := by
    change BlockRunsCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) frame earOneIterFunc 0 (.ret none) sB
    exact blockRunsCall_weaken_append (p := earOneIterProg) (q := #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) hBody
  have hcall : StepCall earMemLoopProg s
      (.call none fid_memIter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) .normal
      { s with mem := sB.mem } := by
    exact StepCall.callNone (p := earMemLoopProg) (f := fid_memIter)
      (args := #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) (vs := vs)
      (fn := earOneIterFunc) (v := none) (s' := sB) hargs hf rfl hBody'
  -- decrement in caller
  let u1 := { s with mem := sB.mem }
  have hu12 : u1.locals 12 = some (.int IntTy.u32 rem) := by simpa [u1] using h12
  let u2 := { u1 with locals := u1.locals.upd 64 (.int IntTy.u32 1) }
  have hc32 : StepCall earMemLoopProg u1 (.const 64 (.int IntTy.u32 1)) .normal u2 :=
    StepCall.lift StepF.const
  let u3 := { u2 with locals := u2.locals.upd 12 (.int IntTy.u32 (rem - 1)) }
  have hsub : StepCall earMemLoopProg u2 (.bin 12 .sub (some IntTy.u32) 12 64) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (rem - 1))
    · simpa [u3, u2, u1, Locals.upd] using hu12
    · rfl
    · exact u32_sub_eval rem 1 (rem - 1) (by omega) rfl (by omega)
  have hj0 : StepCall earMemLoopProg u3 (.jump 0) (.jump 0) u3 :=
    StepCall.lift (StepF.jump (target := 0))
  refine ⟨u3, ?_, ?_⟩
  · exact RunsCall.step hcall (RunsCall.step hc32
      (RunsCall.step hsub (RunsCall.stop (rest := []) hj0 (by simp))))
  · refine ⟨rfl, Nat.sub_lt (by omega) (by decide), ?_, ?_, ?_, ?_⟩
    · exact ⟨_, _, by simpa [earOFoldStep, u3, u2, u1] using hOf,
        by simpa [u3, u2, u1] using hKf,
        by simpa [u3, u2, u1] using hNf,
        by simpa [u3, u2, u1] using hPf,
        by rw [show u3.mem ob = sB.mem ob by rfl, hOf]
           apply splice3_length <;> simp [encodeLE_length, hb0, hb1, hb2],
        by rw [show u3.mem kb = sB.mem kb by rfl, hKf]
           simpa [encodeLE_length] using splice_length K ko (encodeLE 4 (emitKN k)) hbk,
        by rw [show u3.mem nb = sB.mem nb by rfl, hNf]
           simpa [encodeLE_length] using splice_length N (no + prev * 4) (encodeLE 4 next) hnidx,
        by rw [show u3.mem pb = sB.mem pb by rfl, hPf]
           simpa [encodeLE_length] using splice_length P (po + next * 4) (encodeLE 4 prev) hpidx,
        by
          have hcell : Cell (splice K ko (encodeLE 4 (emitKN k))) ko 4 (emitKN k) := by
            refine ⟨?_, ?_, hk1lt⟩
            · rw [splice_length _ _ _ hbk]; exact hbk
            · simpa [encodeLE_length] using splice_inside K ko (encodeLE 4 (emitKN k)) hbk
          have hrb : readBytes u3.mem kb ko IntTy.u32.bytes =
              .ok (encodeLE IntTy.u32.bytes (emitKN k)) := by
            simpa [u3, u2, u1] using readBytes_cell u1.mem kb ko IntTy.u32.bytes
              (emitKN k) (splice K ko (encodeLE 4 (emitKN k)))
              (by simpa [u1] using hKf) (by simpa [IntTy.u32, IntTy.bytes] using hcell)
          rw [Memory.load, hrb]
          simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
          simpa using hk1lt,
        by
          have hsp : no + prev * 4 + 4 ≤ N.length := by simpa [encodeLE_length] using hnidx
          apply cell_splice_other N (no + prev * 4) (encodeLE 4 next) (no + cur * 4) 4 next
          · simpa [encodeLE_length] using hsp
          · exact hcellCur
          · simpa [encodeLE_length] using hposA,
        by
          have hsp : no + prev * 4 + 4 ≤ N.length := by simpa [encodeLE_length] using hnidx
          apply cell_splice_other N (no + prev * 4) (encodeLE 4 next) (no + next * 4) 4 d
          · simpa [encodeLE_length] using hsp
          · exact hcellNext
          · simpa [encodeLE_length] using hposB⟩
    · exact ⟨by
        intro r h12' h32'
        simp [u3, u2, u1, Locals.upd, h12', h32']⟩
    · rfl
    · intro b hbo hbk hbn hbp
      simpa [u3, u2, u1] using hOther b hbo hbk hbn hbp


/-! The label-1 decision block computes the geometric clip bit from
degenerate inputs (`raw = wind = eps = 0`, `blocked = 0`), so the pure
`clipDecision` gives a clip. The executed flat instructions produce the same
bit, and the branch selects the clip body (label 3). -/

theorem ear_mem_decision_step (s : State)
    (h65 : s.locals 65 = some (.f64 0)) (h66 : s.locals 66 = some (.f64 0))
    (h67 : s.locals 67 = some (.f64 0)) (h68 : s.locals 68 = some (.int IntTy.i32 0))
    (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧
      sD.locals 38 = some (.int IntTy.i32 1) ∧
      (∀ r, r ≠ 38 → r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → r ≠ 74 → r ≠ 75 → r ≠ 76 → r ≠ 77 →
        sD.locals r = s.locals r) ∧ sD.mem = s.mem ∧ sD.ro = s.ro := by
  let u4 := s
  let u5 := { u4 with locals := u4.locals.upd 70 (.f64 (dabsM 0)) }
  have hDabs0 : StepCall prog u4 (.call (some 70) 9 #[65]) .normal u5 := by
    simpa [u5] using tobj_dabs_call_summary u4 70 65 0 (by simpa [u4] using h65) (by simpa [u4] using hro)
  have hDabs : StepCall earMemLoopProg u4 (.call (some 70) 9 #[65]) .normal u5 := by
    change StepCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc])
      u4 (.call (some 70) 9 #[65]) .normal u5
    exact stepCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) hDabs0
  let u6 := { u5 with locals := u5.locals.upd 71 (.f64 (fmulBits 0 0)) }
  have hmul : StepCall earMemLoopProg u5 (.fbin 71 .mul .f64 66 65) .normal u6 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 0) (vb := .f64 0) (v := .f64 (fmulBits 0 0))
    · simpa [u6, u5, u4, Locals.upd] using h66
    · simpa [u6, u5, u4, Locals.upd] using h65
    · simp [Memory.evalFBin, fmulBits]
  let deg : Nat := if fle (dabsM 0) 0 = true then 1 else 0
  have hlt00 : ¬ Float.lt (Memory.f64Of 0) (Memory.f64Of 0) := by decide
  have hdabs0 : dabsM 0 = 0 := by simp [dabsM, hlt00]
  have hfle00 : fle 0 0 = true := by decide
  have hle00 : (Memory.f64Of 0).le (Memory.f64Of 0) = true := by decide
  have hdeg : deg = 1 := by simp [deg, hdabs0, hfle00]
  let u7 := { u6 with locals := u6.locals.upd 72 (.int IntTy.i32 deg) }
  have hle : StepCall earMemLoopProg u6 (.fbin 72 .le .f64 70 67) .normal u7 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (dabsM 0)) (vb := .f64 0) (v := .int IntTy.i32 deg)
    · simp [u7, u6, u5, Locals.upd]
    · simpa [u7, u6, u5, u4, Locals.upd] using h67
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hdabs0, hdeg]
      exact hle00
  let convex : Nat := if fgt' (fmulBits 0 0) 0 = true then 1 else 0
  have hgt00 : ¬ Float.lt (Memory.f64Of 0) (Memory.f64Of 0) := by decide
  have hmul0 : fmulBits 0 0 = 0 := by decide
  have hconv : convex = 0 := by simp [convex, fgt', hmul0, hgt00]
  let u8 := { u7 with locals := u7.locals.upd 73 (.int IntTy.i32 convex) }
  have hgt : StepCall earMemLoopProg u7 (.fbin 73 .gt .f64 71 67) .normal u8 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (fmulBits 0 0)) (vb := .f64 0) (v := .int IntTy.i32 convex)
    · simp [u8, u7, u6, u5, Locals.upd]
    · simpa [u8, u7, u6, u5, u4, Locals.upd] using h67
    · rfl
  let u9 := { u8 with locals := u8.locals.upd 74 (.int IntTy.i32 1) }
  have hc74 : StepCall earMemLoopProg u8 (.const 74 (.int IntTy.i32 1)) .normal u9 := StepCall.lift StepF.const
  let u10 := { u9 with locals := u9.locals.upd 75 (.int IntTy.i32 (1 - 0)) }
  have hsub : StepCall earMemLoopProg u9 (.bin 75 .sub (some IntTy.i32) 74 68) .normal u10 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 1) (vb := .int IntTy.i32 0) (v := .int IntTy.i32 (1 - 0))
    · simp [u10, u9, Locals.upd]
    · simpa [u10, u9, u8, u7, u6, u5, u4, Locals.upd] using h68
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  let u11 := { u10 with locals := u10.locals.upd 76 (.int IntTy.i32 (Nat.land convex (1 - 0))) }
  have hband : StepCall earMemLoopProg u10 (.bin 76 .band (some IntTy.i32) 73 75) .normal u11 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 convex) (vb := .int IntTy.i32 (1 - 0))
      (v := .int IntTy.i32 (Nat.land convex (1 - 0)))
    · simp [u11, u10, u9, u8, Locals.upd]
    · simp [u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd]
    · simp [Memory.evalBin, IntTy.i32]
  let u12 := { u11 with locals := u11.locals.upd 77 (.int IntTy.i32 (Nat.lor deg (Nat.land convex (1 - 0)))) }
  have hbor : StepCall earMemLoopProg u11 (.bin 77 .bor (some IntTy.i32) 72 76) .normal u12 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.i32 deg) (vb := .int IntTy.i32 (Nat.land convex (1 - 0)))
      (v := .int IntTy.i32 (Nat.lor deg (Nat.land convex (1 - 0))))
    · simp [u12, u11, u10, u9, u8, u7, Locals.upd]
    · simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd]
    · simp [Memory.evalBin, IntTy.i32]
  let u13 := { u12 with locals := u12.locals.upd 38 (.int IntTy.i32 (Nat.lor deg (Nat.land convex (1 - 0)))) }
  have hmov : StepCall earMemLoopProg u12 (.mov 38 77) .normal u13 := by
    apply StepCall.lift
    apply StepF.mov
    simp [u13, u12, Locals.upd]
  have hbr : StepCall earMemLoopProg u13 (.branch 38 3 4) (.jump 3) u13 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd, hdeg, hconv]
    · simp [Memory.truthy]
  refine ⟨u13, ?_, ?_, ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.step hDabs <| RunsCall.step hmul <|
      RunsCall.step hle <| RunsCall.step hgt <| RunsCall.step hc74 <|
      RunsCall.step hsub <| RunsCall.step hband <| RunsCall.step hbor <|
      RunsCall.step hmov <| RunsCall.stop (rest := []) hbr (by simp)
  · simp [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd, hdeg, hconv]
  · intro r h38 h70 h71 h72 h73 h74 h75 h76 h77
    simp [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, Locals.upd,
      h38, h70, h71, h72, h73, h74, h75, h76, h77]
  · simp [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4]
  · simp [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4]

/-! Callable `orient2d` in the canonical ear program, ready for a future
geometric decision block. -/

theorem ear_orient2d_call (dst : Nat)
    (s : State) (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals 0 = some (.f64 a0))
    (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0))
    (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0))
    (h5 : s.locals 5 = some (.f64 c1)) :
    ∃ sF, StepCall earMemLoopProg s
      (.call (some dst) fid_earOrient2d #[0, 1, 2, 3, 4, 5]) .normal sF ∧
      sF.locals dst = some (.f64 (orient2d a0 a1 b0 b1 c0 c1)) ∧ sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ dst → sF.locals r = s.locals r) := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  have hargs : readArgs s.locals #[0, 1, 2, 3, 4, 5] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3, h4, h5]
  have hf : earMemLoopProg.getFunc fid_earOrient2d = some orient2dFunc := fid_earOrient2d_correct
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hmemB⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hBody'' : BlockRunsCall earMemLoopProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB := by
    change BlockRunsCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB
    exact blockRunsCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc]) hBody
  have hstep : StepCall earMemLoopProg s
      (.call (some dst) fid_earOrient2d #[0, 1, 2, 3, 4, 5]) .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)), mem := sB.mem } := by
    exact StepCall.callSome (p := earMemLoopProg) (dst := dst) (f := fid_earOrient2d)
      (args := #[0, 1, 2, 3, 4, 5]) (vs := vs) (fn := orient2dFunc)
      (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sB) hargs hf rfl hBody''
  refine ⟨{ s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)), mem := sB.mem },
    hstep, ?_, ?_, ?_, ?_⟩
  · simp [Locals.upd]
  · simpa [frame] using hmemB
  · rfl
  · intro r hr
    simp [Locals.upd, hr]



/-! The clip body (label 3) emits a triangle and decrements `remaining`, while
the no-clip body (label 4) advances `cur` to the stored next vertex, loads the
following vertex, and increments the guard without emitting. Both bodies are
proved separately (`ear_mem_body_step` and `ear_mem_no_clip_step`), and the
decision block selects between them. -/


/-! The executed decision register equals the pure `clipDecision` clip bit for
the degenerate inputs used by the canonical loop. -/

theorem ear_mem_decision_matches_clipDecision (s : State) (hro : s.ro = false)
    (h65 : s.locals 65 = some (.f64 0)) (h66 : s.locals 66 = some (.f64 0))
    (h67 : s.locals 67 = some (.f64 0)) (h68 : s.locals 68 = some (.int IntTy.i32 0))
    (hclip : (clipDecision 0 0 0 0).1 = 1) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧
      sD.locals 38 = some (.int IntTy.i32 (clipDecision 0 0 0 0).1) := by
  obtain ⟨sD, hRun, h38, _, _, _⟩ := ear_mem_decision_step s h65 h66 h67 h68 hro
  refine ⟨sD, hRun, ?_⟩
  simpa [hclip] using h38



/-! The no-clip body (label 4): advance `cur` to `next` and increment the
guard counter, without emitting a triangle or changing the buffers. -/

theorem ear_mem_no_clip_step (s : State) (nb no : Nat) (N : Block)
    (cur next d guard : Nat)
    (h2 : s.locals 2 = some (.ptr nb no))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h62 : s.locals 62 = some (.int IntTy.u32 guard))
    (hN : s.mem nb = some N)
    (hcell : Cell N (no + next * 4) 4 d)
    (hg32 : guard + 1 < 2 ^ 32) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 4) (.jump 0) sF ∧
      sF.locals 21 = some (.int IntTy.u32 next) ∧
      sF.locals 15 = some (.int IntTy.u32 next) ∧
      sF.locals 22 = some (.int IntTy.u32 d) ∧
      sF.locals 62 = some (.int IntTy.u32 (guard + 1)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 15 → r ≠ 21 → r ≠ 22 → r ≠ 30 → r ≠ 62 → r ≠ 64 → sF.locals r = s.locals r) := by
  have hnonext : no + next * 4 ≤ N.length := by
    obtain ⟨h1, _, _⟩ := hcell
    omega
  let u1 := { s with locals := s.locals.upd 21 (.int IntTy.u32 next) }
  have hmov : StepCall earMemLoopProg s (.mov 21 22) .normal u1 :=
    StepCall.lift (StepF.mov h22)
  let u1b := { u1 with locals := u1.locals.upd 15 (.int IntTy.u32 next) }
  have hmov15 : StepCall earMemLoopProg u1 (.mov 15 22) .normal u1b := by
    exact StepCall.lift (StepF.mov (by simpa [u1b, u1, Locals.upd] using h22))
  have hptr : Memory.ptrAddN u1b.mem (.ptr nb no) (next * 4) =
      .ok (.ptr nb (no + next * 4)) := by
    simpa [u1b, u1] using ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N)
      (q := next * 4) hN hnonext
  let u2 := { u1b with locals := u1b.locals.upd 30 (.ptr nb (no + next * 4)) }
  have hidx : StepCall earMemLoopProg u1b (.index 30 2 21 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := next)
      (p' := .ptr nb (no + next * 4))
    · simpa [u2, u1b, u1, Locals.upd] using h2
    · rfl
    · simpa [u2, Locals.upd] using hptr
  have hload : Memory.load u2.mem (.int IntTy.u32) (.ptr nb (no + next * 4)) =
      .ok (.int IntTy.u32 d) := by
    have hcells : Cell N (no + next * 4) IntTy.u32.bytes d := by
      simpa [IntTy.u32, IntTy.bytes] using hcell
    have hrb : readBytes u2.mem nb (no + next * 4) IntTy.u32.bytes =
        .ok (encodeLE IntTy.u32.bytes d) := by
      simpa [u2, u1b, u1] using readBytes_cell u2.mem nb (no + next * 4) IntTy.u32.bytes d N
        (by simpa [u2, u1b, u1] using hN) hcells
    rw [Memory.load, hrb]
    simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
    obtain ⟨_, _, hv⟩ := hcell
    simpa using hv
  let u3 := { u2 with locals := u2.locals.upd 22 (.int IntTy.u32 d) }
  have hld22 : StepCall earMemLoopProg u2 (.load 22 (.int IntTy.u32) 30) .normal u3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr nb (no + next * 4)) (v := .int IntTy.u32 d)
    · rfl
    · simpa [u3, Locals.upd] using hload
  let u4 := { u3 with locals := u3.locals.upd 64 (.int IntTy.u32 1) }
  have hc64 : StepCall earMemLoopProg u3 (.const 64 (.int IntTy.u32 1)) .normal u4 :=
    StepCall.lift StepF.const
  let u5 := { u4 with locals := u4.locals.upd 62 (.int IntTy.u32 (guard + 1)) }
  have hadd : StepCall earMemLoopProg u4 (.bin 62 .add (some IntTy.u32) 62 64) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 guard) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (guard + 1))
    · simpa [u5, u4, u3, u2, u1b, u1, Locals.upd] using h62
    · rfl
    · exact u32_add_eval guard 1 (guard + 1) rfl hg32
  have hj : StepCall earMemLoopProg u5 (.jump 0) (.jump 0) u5 :=
    StepCall.lift (StepF.jump (target := 0))
  refine ⟨u5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [earMemLoopFunc_block4]
    exact RunsCall.step hmov (RunsCall.step hmov15 (RunsCall.step hidx
      (RunsCall.step hld22 (RunsCall.step hc64 (RunsCall.step hadd
        (RunsCall.stop (rest := []) hj (by simp)))))))
  · rfl
  · rfl
  · rfl
  · simp [u5, u4, u3, u2, u1b, u1, Locals.upd]
  · rfl
  · rfl
  · intro r h15 h21' h22' h30 h62' h64
    simp [u5, u4, u3, u2, u1b, u1, Locals.upd, h15, h21', h22', h30, h62', h64]

end Obj.C0
