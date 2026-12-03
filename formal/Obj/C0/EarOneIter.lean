import Obj.C0.EarFinish
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: one folded loop iteration

The loop body is `earClipStepFunc` (emit + relink + `remaining--`); the guard
branches to it while `remaining > 3` and back to the guard afterwards. This
module composes the guard-continue proof with `ear_clip_step_refines` into one
`BlockRunsCall` whose outcome is `.jump 0` (loop back).
-/

def earOneIterFunc : Func where
  params := #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]
  entry := 0
  blocks := #[
    [.call none (prog.size + 1) #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22],
     .ret none].toArray
  ]

def earOneIterProg : Prog := earClipStepProg ++ #[earOneIterFunc]
def fid_earOneIter : Nat := earClipStepProg.size
def fid_clip_in_iter : Nat := prog.size + 1

theorem fid_clip_in_iter_correct :
    earClipStepProg.getFunc fid_clip_in_iter = some earClipStepFunc := by
  simp [earClipStepProg, fid_clip_in_iter, Prog.getFunc]


theorem ear_one_iter_refines
    (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur next rem : Nat)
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
    (hbk : ko + 4 ≤ K.length)
    (hnidx : no + prev * 4 + 4 ≤ N.length)
    (hpidx : po + next * 4 + 4 ≤ P.length)
    (hrem : 3 < rem) (hrem32 : rem < 2 ^ 32)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hro : s.ro = false) :
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 prev)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 cur)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 next)
    let K1 := splice K ko (encodeLE 4 (emitKN k))
    let N1 := splice N (no + prev * 4) (encodeLE 4 next)
    let P1 := splice P (po + next * 4) (encodeLE 4 prev)
    ∃ sF, BlockRunsCall earOneIterProg s earOneIterFunc 0 (.ret none) sF ∧
      sF.mem ob = some O3 ∧ sF.mem kb = some K1 ∧
      sF.mem nb = some N1 ∧ sF.mem pb = some P1 ∧
      (∀ b, b ≠ ob → b ≠ kb → b ≠ nb → b ≠ pb → sF.mem b = s.mem b) ∧
      (rem - 1) < rem := by
  dsimp only
  -- clip step through a call
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr nb no, .ptr pb po,
    .int IntTy.u32 rem, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 prev, .int IntTy.u32 cur, .int IntTy.u32 next]
  let frame : State := ⟨frameLocals earClipStepFunc.params vs, s.mem, s.ro⟩
  have hf : earClipStepProg.getFunc fid_clip_in_iter = some earClipStepFunc := by
    simp [earClipStepProg, Prog.getFunc, fid_clip_in_iter]
  have hargs : readArgs s.locals #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3, h12, h13, h14, h20, h21, h22]
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr nb no) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.ptr pb po) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12 : frame.locals 12 = some (.int IntTy.u32 rem) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf20 : frame.locals 20 = some (.int IntTy.u32 prev) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf21 : frame.locals 21 = some (.int IntTy.u32 cur) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf22 : frame.locals 22 = some (.int IntTy.u32 next) := by simp [frame, vs, earClipStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨w1, hBody, hOf, hKf, hNf, hPf, hLoc12, hLoc15, hLoc13, hLoc14, hOther, hLt⟩ :=
    ear_clip_step_refines frame ob oo kb ko nb no pb po O K N P k prev cur next rem
      hf0 hf1 hf2 hf3 hf20 hf21 hf22 hf12
      (by simp [frame, hneON, hneKN, hO]) (by simp [frame, hneKN, hneKP, hK])
      (by simp [frame, hneON, hneNP, hN]) (by simp [frame, hneOP, hneKP, hP])
      (by simpa [frame] using hload) hb0 hb1 hb2 hbk hnidx hpidx
      (by omega : 0 < rem) hrem32
      hneOK hneON hneOP hneKN hneKP hneNP (by simp [frame, hro])
  let w2 : State := { s with mem := w1.mem }
  have hStep : StepCall earClipStepProg s
      (.call none fid_clip_in_iter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) .normal w2 := by
    exact StepCall.callNone (p := earClipStepProg) (f := fid_clip_in_iter)
      (args := #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) (vs := vs)
      (fn := earClipStepFunc) (v := none) (s' := w1) hargs hf rfl hBody
  have hStep2 : StepCall earOneIterProg s
      (.call none fid_clip_in_iter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) .normal w2 := by
    change StepCall (earClipStepProg ++ #[earOneIterFunc]) s
      (.call none fid_clip_in_iter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) .normal w2
    exact stepCall_weaken_append (p := earClipStepProg) (q := #[earOneIterFunc]) hStep
  have hj0 : StepCall earOneIterProg w2 (.jump 0) (.jump 0) w2 :=
    StepCall.lift (StepF.jump (target := 0))
  have hret : StepCall earOneIterProg w2 (.ret none) (.ret none) w2 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earOneIterProg s earOneIterFunc 0 (.ret none) w2 := by
    unfold earOneIterFunc
    exact BlockRunsCall.ret (RunsCall.step hStep2
      (RunsCall.stop (rest := []) hret (by simp)))
  refine ⟨w2, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [w2] using hOf
  · simpa [w2] using hKf
  · simpa [w2] using hNf
  · simpa [w2] using hPf
  · intro b hbo hbk hbn hbp
    simpa [w2] using hOther b hbo hbk hbn hbp
  · simpa using hLt

end Obj.C0
