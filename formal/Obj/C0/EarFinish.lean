import Obj.C0.EarLoopGuard
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: loop exit + final triangle emit

When `remaining ≤ 3` the loop guards exits to the final block which emits the
survivor triangle. This composes `ear_loop_guard_exit` with
`ear_final_refines` into one `BlockRunsCall`.
-/

def earFinishFunc : Func where
  params := #[0, 1, 2, 12, 15]
  entry := 0
  blocks := #[
    [.const 30 (.int IntTy.u32 3),
     .bin 31 .gt (some IntTy.u32) 12 30,
     .branch 31 1 2].toArray,
    [.jump 0].toArray,
    [.call none prog.size #[0, 1, 2, 15],
     .ret none].toArray
  ]

def earFinishProg : Prog := earFinalProg ++ #[earFinishFunc]
def fid_earFinish : Nat := earFinalProg.size
def fid_final_in_finish : Nat := prog.size

theorem ear_finish_refines
    (s : State) (ob oo kb ko nb no : Nat) (O K N : Block)
    (n k a b c : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h15 : s.locals 15 = some (.int IntTy.u32 a))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N)
    (hcellB : Cell N (no + a * 4) 4 b)
    (hcellC : Cell N (no + b * 4) 4 c)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hn : n ≤ 3)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneKN : kb ≠ nb)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earFinishProg s earFinishFunc 0 (.ret none) sF ∧
      sF.mem ob = some (let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a);
        let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b);
        splice O2 (oo + emitI2 k * 4) (encodeLE 4 c)) ∧
      sF.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
      sF.mem nb = some N := by
  -- guard block
  let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 3) }
  have hc30 : StepCall earFinishProg s (.const 30 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.i32 0) }
  have hcmp : StepCall earFinishProg u1 (.bin 31 .gt (some IntTy.u32) 12 30) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h12
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega
  have hbr : StepCall earFinishProg u2 (.branch 31 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  -- final emit call, weakened into the combined program
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr nb no, .int IntTy.u32 a]
  let frame : State := ⟨frameLocals earFinalFunc.params vs, u2.mem, u2.ro⟩
  have hf : earFinalProg.getFunc prog.size = some earFinalFunc := by
    simp [earFinalProg, Prog.getFunc]
  have hargs : readArgs u2.locals #[0, 1, 2, 15] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h15, u2, u1, Locals.upd]
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, earFinalFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, earFinalFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr nb no) := by simp [frame, vs, earFinalFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf15 : frame.locals 15 = some (.int IntTy.u32 a) := by simp [frame, vs, earFinalFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨w1, hFinal, hOf, hKf, hNf⟩ :=
    ear_final_refines frame ob oo kb ko nb no O K N k a b c
      hf0 hf1 hf2 hf15
      (by simpa [frame, u2, u1, hneON, hneKN] using hO) (by simpa [frame, u2, u1] using hK)
      (by simpa [frame, u2, u1, hneON, hneKN] using hN)
      hcellB hcellC (by simpa [frame, u2, u1] using hload)
      hb0 hb1 hb2 hbk hneOK hneON hneKN (by simpa [frame, u2, u1] using hro)
  let w2 : State := { u2 with mem := w1.mem }
  have hFinalStep : StepCall earFinalProg u2
      (.call none fid_final_in_finish #[0, 1, 2, 15]) .normal w2 := by
    exact StepCall.callNone (p := earFinalProg) (f := prog.size)
      (args := #[0, 1, 2, 15]) (vs := vs) (fn := earFinalFunc) (v := none)
      (s' := w1) hargs hf rfl hFinal
  have hFinal2 : StepCall earFinishProg u2
      (.call none fid_final_in_finish #[0, 1, 2, 15]) .normal w2 := by
    change StepCall (earFinalProg ++ #[earFinishFunc]) u2
      (.call none fid_final_in_finish #[0, 1, 2, 15]) .normal w2
    exact stepCall_weaken_append (p := earFinalProg) (q := #[earFinishFunc]) hFinalStep
  have hret : StepCall earFinishProg w2 (.ret none) (.ret none) w2 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earFinishProg s earFinishFunc 0 (.ret none) w2 := by
    unfold earFinishFunc
    exact BlockRunsCall.jump
      (RunsCall.step hc30 (RunsCall.step hcmp
        (RunsCall.stop (rest := []) hbr (by simp))))
      (BlockRunsCall.ret (RunsCall.step hFinal2
        (RunsCall.stop (rest := []) hret (by simp))))
  exact ⟨w2, hrun, by simpa [w2] using hOf, by simpa [w2] using hKf,
    by simpa [w2] using hNf⟩

end Obj.C0
