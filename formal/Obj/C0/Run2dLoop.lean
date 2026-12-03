import Obj.C0.Run2d
import Obj.C0.Weaken

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

def fanStepProg : Prog := prog ++ #[fanStepFunc]
def fid_fanStep : Nat := prog.size

theorem fid_fanStep_correct :
    fanStepProg.getFunc fid_fanStep = some fanStepFunc := by
  simp [fanStepProg, fid_fanStep, Prog.getFunc]


theorem fan_step_call_summary (s : State) (ob oo kb ko k : Nat) (O K : Block)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h12 : s.locals 12 = some (.int IntTy.u32 k))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hk32 : k < 2 ^ 32) (hk1_32 : k + 1 < 2 ^ 32)
    (hne : ob ≠ kb)
    (hro : s.ro = false) :
    let k1 := emitKN k
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 0)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 k)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 k1)
    let K1 := splice K ko (encodeLE 4 k1)
    ∃ sM, StepCall fanStepProg s (.call none fid_fanStep #[0, 1, 12]) .normal sM ∧
      sM.mem ob = some O3 ∧
      sM.mem kb = some K1 ∧
      sM.locals = s.locals ∧
      sM.ro = s.ro ∧
      (∀ x, x ≠ ob → x ≠ kb → sM.mem x = s.mem x) := by
  dsimp only
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 k]
  let frame : State := ⟨frameLocals fanStepFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by
    simp [frame, vs, fanStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by
    simp [frame, vs, fanStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12 : frame.locals 12 = some (.int IntTy.u32 k) := by
    simp [frame, vs, fanStepFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfO : frame.mem ob = some O := by simp [frame, hO]
  have hfK : frame.mem kb = some K := by simp [frame, hK]
  have hfload : Memory.load frame.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 k) := by simpa [frame] using hload
  have hfro : frame.ro = false := by simp [frame, hro]
  obtain ⟨sF, hrun, hO3, hK1, hloc1, hotherF⟩ :=
    fan_step_refines frame ob oo kb ko k O K
      hf0 hf1 hf12 hfO hfK hfload hb0 hb1 hb2 hbk hk32 hk1_32 hne hfro
  have hf : fanStepProg.getFunc fid_fanStep = some fanStepFunc := by
    change (prog ++ #[fanStepFunc])[prog.size]? = some fanStepFunc
    simp
  have hrun2 : BlockRunsCall fanStepProg frame fanStepFunc 0 (.ret none) sF := by
    change BlockRunsCall (prog ++ #[fanStepFunc]) frame fanStepFunc 0 (.ret none) sF
    exact blockRunsCall_weaken_append hrun
  have hstep := StepCall.callNone (p := fanStepProg) (f := fid_fanStep)
    (args := #[0, 1, 12]) (vs := vs) (fn := fanStepFunc) (v := none) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h12]) hf rfl hrun2
  refine ⟨{ s with mem := sF.mem }, hstep, ?_, ?_, rfl, rfl, ?_⟩
  · simpa using hO3
  · simpa using hK1
  · intro x hxob hxkb
    rw [hotherF x hxob hxkb]

/-!
# run2d fan loop (full)

Iterates the fan step for emit indices `1 .. n-2`. The invariant tracks both
the output block (`fanFold`) and the evolving `k`-counter block (`kFold`).
-/

/-- Output after `done` emits at indices `1..done`. -/
def fanFold (O : Block) (oo : Nat) (done : Nat) : Block :=
  match done with
  | 0 => O
  | d + 1 =>
      let Op := fanFold O oo d
      let kk := d + 1
      let O1 := splice Op (oo + emitI kk * 4) (encodeLE 4 0)
      let O2 := splice O1 (oo + emitI1 kk * 4) (encodeLE 4 kk)
      splice O2 (oo + emitI2 kk * 4) (encodeLE 4 (emitKN kk))

theorem fanFold_length (O : Block) (oo done : Nat)
    (hlen : ∀ j ≤ done,
      oo + emitI (j + 1) * 4 + 4 ≤ O.length ∧
      oo + emitI1 (j + 1) * 4 + 4 ≤ O.length ∧
      oo + emitI2 (j + 1) * 4 + 4 ≤ O.length) :
    (fanFold O oo done).length = O.length := by
  induction done generalizing O with
  | zero => rfl
  | succ d ih =>
      dsimp [fanFold]
      have hlenm : ∀ j ≤ d,
          oo + emitI (j + 1) * 4 + 4 ≤ O.length ∧
          oo + emitI1 (j + 1) * 4 + 4 ≤ O.length ∧
          oo + emitI2 (j + 1) * 4 + 4 ≤ O.length := by
        intro j hj; exact hlen j (by omega)
      have hOp : (fanFold O oo d).length = O.length := ih O hlenm
      have hO1 : (splice (fanFold O oo d) (oo + emitI (d + 1) * 4)
          (encodeLE 4 0)).length = O.length := by
        rw [splice_length (fanFold O oo d) (oo + emitI (d + 1) * 4) (encodeLE 4 0)]
        · exact hOp
        · rw [hOp]; exact (hlen d (by omega)).1
      have hO2 : (splice (splice (fanFold O oo d) (oo + emitI (d + 1) * 4) (encodeLE 4 0))
          (oo + emitI1 (d + 1) * 4) (encodeLE 4 (d + 1))).length = O.length := by
        rw [splice_length (splice (fanFold O oo d) (oo + emitI (d + 1) * 4) (encodeLE 4 0))
            (oo + emitI1 (d + 1) * 4) (encodeLE 4 (d + 1))]
        · exact hO1
        · rw [hO1]; exact (hlen d (by omega)).2.1
      rw [splice_length
            (splice (splice (fanFold O oo d) (oo + emitI (d + 1) * 4) (encodeLE 4 0))
              (oo + emitI1 (d + 1) * 4) (encodeLE 4 (d + 1)))
            (oo + emitI2 (d + 1) * 4) (encodeLE 4 (emitKN (d + 1)))]
      · exact hO2
      · rw [hO2]; exact (hlen d (by omega)).2.2

/-- The `*k` counter block after `done` emits (counter = done+1). -/
def kFold (K : Block) (ko : Nat) (done : Nat) : Block :=
  match done with
  | 0 => K
  | d + 1 => splice (kFold K ko d) ko (encodeLE 4 (d + 2))

theorem kFold_length (K : Block) (ko done : Nat)
    (hbk : ko + 4 ≤ K.length) : (kFold K ko done).length = K.length := by
  induction done with
  | zero => rfl
  | succ d ih =>
      dsimp [kFold]
      rw [splice_length (kFold K ko d) ko (encodeLE 4 (d + 2))]
      · exact ih
      · rw [ih]; exact hbk

theorem kFold_take (K : Block) (ko done : Nat)
    (hbk : ko + 4 ≤ K.length)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1) :
    List.take 4 (List.drop ko (kFold K ko done)) = encodeLE 4 (done + 1) := by
  induction done with
  | zero => simpa [kFold] using hcnt
  | succ d ih =>
      dsimp [kFold]
      have hlen : (kFold K ko d).length = K.length := kFold_length K ko d hbk
      have hb : ko + 4 ≤ (kFold K ko d).length := by rw [hlen]; exact hbk
      have hs := splice_inside (kFold K ko d) ko (encodeLE 4 (d + 2)) hb
      simpa [encodeLE_length] using hs

theorem kFold_load (M : Mem) (kb ko done : Nat) (K : Block)
    (hM : M kb = some (kFold K ko done))
    (hbk : ko + 4 ≤ K.length)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1)
    (hv : done + 1 < 2 ^ 32) :
    Memory.load M (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 (done + 1)) := by
  have hb : ko + 4 ≤ (kFold K ko done).length := by
    rw [kFold_length K ko done hbk]
    exact hbk
  simp [Memory.load, readBytes, hM, kFold_take K ko done hbk hcnt, IntTy.u32, IntTy.bytes, hb]
  rw [decodeLE_encodeLE]
  exact Nat.mod_eq_of_lt hv

theorem kFold_succ (K : Block) (ko done : Nat)
    (hkn : emitKN (done + 1) = done + 2) :
    splice (kFold K ko done) ko (encodeLE 4 (emitKN (done + 1))) =
      kFold K ko (done + 1) := by
  simp [kFold, hkn]

def fanLoop : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    [.const 12 (.int IntTy.u32 1), .jump 1].toArray,
    [.const 14 (.int IntTy.u32 1),
     .bin 15 .add (some IntTy.u32) 12 14,
     .bin 16 .lt (some IntTy.u32) 15 2,
     .branch 16 2 3].toArray,
    ([.call none fid_fanStep #[0, 1, 12],
      .const 13 (.int IntTy.u32 1),
      .bin 12 .add (some IntTy.u32) 12 13,
      .jump 1] : List Instr).toArray,
    [.ret none].toArray
  ]

theorem fanLoop_eq0 : fanLoop.block 0 = [.const 12 (.int IntTy.u32 1), .jump 1] := rfl
theorem fanLoop_eq1 : fanLoop.block 1 =
    [.const 14 (.int IntTy.u32 1), .bin 15 .add (some IntTy.u32) 12 14,
     .bin 16 .lt (some IntTy.u32) 15 2, .branch 16 2 3] := rfl
theorem fanLoop_eq2 : fanLoop.block 2 =
    [.call none fid_fanStep #[0, 1, 12], .const 13 (.int IntTy.u32 1),
     .bin 12 .add (some IntTy.u32) 12 13, .jump 1] := rfl
theorem fanLoop_eq3 : fanLoop.block 3 = [.ret none] := rfl

theorem fan_loop_build
    (m n done : Nat) (s : State) (ob oo kb ko : Nat) (O K : Block)
    (hk : done + (m + 1) = n - 1)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n))
    (h12 : s.locals 12 = some (.int IntTy.u32 (done + 1)))
    (hO : s.mem ob = some (fanFold O oo done))
    (hK : s.mem kb = some (kFold K ko done))
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1)
    (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN (j + 1) = j + 2)
    (hb0 : ∀ j ≤ n, oo + emitI (j + 1) * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n, oo + emitI1 (j + 1) * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n, oo + emitI2 (j + 1) * 4 + 4 ≤ O.length)
    (hk32 : done + 1 < 2 ^ 32) (hk1_32 : done + 2 < 2 ^ 32)
    (hn32 : n < 2 ^ 32)
    (hne : ob ≠ kb)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall fanStepProg s fanLoop 1 (.ret none) sF ∧
      sF.mem ob = some (fanFold O oo (n - 2)) ∧
      sF.mem kb = some (kFold K ko (n - 2)) ∧
      (∀ x, x ≠ ob → x ≠ kb → sF.mem x = s.mem x) := by
  induction m generalizing s done O K with
  | zero =>
      have hk0 : done + 2 = n := by omega
      let u1 : State := { s with locals := s.locals.upd 14 (.int IntTy.u32 1) }
      let u2 : State := { u1 with locals := u1.locals.upd 15 (.int IntTy.u32 (done + 2)) }
      let u3 : State := { u2 with locals := u2.locals.upd 16 (.int IntTy.i32 0) }
      have hc14 : StepCall fanStepProg s (.const 14 (.int IntTy.u32 1)) .normal u1 :=
        StepCall.lift StepF.const
      have hadd15 : StepCall fanStepProg u1 (.bin 15 .add (some IntTy.u32) 12 14) .normal u2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 (done + 1)) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (done + 2))
        · simpa [u2, u1, Locals.upd] using h12
        · simp [u2, u1, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
          simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using wrap_u32_succ (done + 1) hk1_32
      have hlt16 : StepCall fanStepProg u2 (.bin 16 .lt (some IntTy.u32) 15 2) .normal u3 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 (done + 2)) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 0)
        · simp [u3, u2, Locals.upd]
        · simpa [u3, u2, u1, Locals.upd] using h2
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hk0]
      have hbr : StepCall fanStepProg u3 (.branch 16 2 3) (.jump 3) u3 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u3, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall fanStepProg s (fanLoop.block 1) (.jump 3) u3 := by
        rw [fanLoop_eq1]
        exact RunsCall.step hc14 (RunsCall.step hadd15 (RunsCall.step hlt16
          (RunsCall.stop hbr (by simp))))
      have hret : StepCall fanStepProg u3 (.ret none) (.ret none) u3 := StepCall.lift StepF.retNone
      have hrunRet : RunsCall fanStepProg u3 (fanLoop.block 3) (.ret none) u3 := by
        rw [fanLoop_eq3]
        exact RunsCall.stop hret (by simp)
      refine ⟨u3, BlockRunsCall.jump htest (BlockRunsCall.ret hrunRet), ?_, ?_, ?_⟩
      · have hnd : n - 2 = done := by omega
        rw [hnd]
        simpa [u3, u2, u1] using hO
      · have hnd : n - 2 = done := by omega
        rw [hnd]
        simpa [u3, u2, u1] using hK
      · intro x hxob hxkb
        simp [u3, u2, u1, hxob, hxkb]
  | succ m ih =>
      have hklt : done + 2 < n := by omega
      let u1 : State := { s with locals := s.locals.upd 14 (.int IntTy.u32 1) }
      let u2 : State := { u1 with locals := u1.locals.upd 15 (.int IntTy.u32 (done + 2)) }
      let u3 : State := { u2 with locals := u2.locals.upd 16 (.int IntTy.i32 1) }
      have hc14 : StepCall fanStepProg s (.const 14 (.int IntTy.u32 1)) .normal u1 :=
        StepCall.lift StepF.const
      have hadd15 : StepCall fanStepProg u1 (.bin 15 .add (some IntTy.u32) 12 14) .normal u2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 (done + 1)) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (done + 2))
        · simpa [u2, u1, Locals.upd] using h12
        · simp [u2, u1, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
          simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using wrap_u32_succ (done + 1) hk1_32
      have hlt16 : StepCall fanStepProg u2 (.bin 16 .lt (some IntTy.u32) 15 2) .normal u3 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 (done + 2)) (vb := .int IntTy.u32 n)
          (v := .int IntTy.i32 1)
        · simp [u3, u2, Locals.upd]
        · simpa [u3, u2, u1, Locals.upd] using h2
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hklt]
          omega
      have hbr : StepCall fanStepProg u3 (.branch 16 2 3) (.jump 2) u3 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [u3, Locals.upd]
        · simp [Memory.truthy]
      have htest : RunsCall fanStepProg s (fanLoop.block 1) (.jump 2) u3 := by
        rw [fanLoop_eq1]
        exact RunsCall.step hc14 (RunsCall.step hadd15 (RunsCall.step hlt16
          (RunsCall.stop hbr (by simp))))
      have hlenO : (fanFold O oo done).length = O.length := by
        apply fanFold_length
        intro j hj; exact ⟨hb0 j (by omega), hb1 j (by omega), hb2 j (by omega)⟩
      have hloadK : Memory.load u3.mem (.int IntTy.u32) (.ptr kb ko) =
          .ok (.int IntTy.u32 (done + 1)) := by
        simpa [u3, u2, u1] using kFold_load s.mem kb ko done K hK hbk hcnt hk32
      obtain ⟨v1, hcall, hO1, hK1, hloc1, hro1, hother1⟩ :=
        fan_step_call_summary u3 ob oo kb ko (done + 1)
          (fanFold O oo done) (kFold K ko done)
          (by simp [u3, u2, u1, Locals.upd, h0])
          (by simp [u3, u2, u1, Locals.upd, h1])
          (by simp [u3, u2, u1, Locals.upd, h12])
          (by simpa [u3, u2, u1] using hO)
          (by simpa [u3, u2, u1] using hK)
          hloadK
          (by rw [hlenO]; exact hb0 done (by omega))
          (by rw [hlenO]; exact hb1 done (by omega))
          (by rw [hlenO]; exact hb2 done (by omega))
          (by rw [kFold_length K ko done hbk]; exact hbk)
          hk32 hk1_32 hne (by simp [u3, u2, u1, hro])
      let w1 := { v1 with locals := v1.locals.upd 13 (.int IntTy.u32 1) }
      let w2 := { w1 with locals := w1.locals.upd 12 (.int IntTy.u32 (done + 2)) }
      have hc13 : StepCall fanStepProg v1 (.const 13 (.int IntTy.u32 1)) .normal w1 :=
        StepCall.lift StepF.const
      have haddK : StepCall fanStepProg w1 (.bin 12 .add (some IntTy.u32) 12 13) .normal w2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 (done + 1)) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (done + 2))
        · change v1.locals 12 = some (.int IntTy.u32 (done + 1))
          rw [hloc1]
          simpa [u3, u2, u1, Locals.upd] using h12
        · simp [w1, Locals.upd]
        · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
          simpa [IntTy.wrap, IntTy.modulus, IntTy.u32] using wrap_u32_succ (done + 1) hk1_32
      have hj1 : StepCall fanStepProg w2 (.jump 1) (.jump 1) w2 :=
        StepCall.lift (StepF.jump (target := 1))
      have hbody : RunsCall fanStepProg u3 (fanLoop.block 2) (.jump 1) w2 := by
        rw [fanLoop_eq2]
        exact RunsCall.step hcall (RunsCall.step hc13 (RunsCall.step haddK
          (RunsCall.stop hj1 (by simp))))
      have hO1v : w2.mem ob = some (fanFold O oo (done + 1)) := by
        rw [show w2.mem = v1.mem by simp [w2, w1]]
        rw [hO1]
        simp [fanFold]
      have hK1v : w2.mem kb = some (kFold K ko (done + 1)) := by
        rw [show w2.mem = v1.mem by simp [w2, w1]]
        rw [hK1]
        rw [kFold_succ K ko done (hkn done (by omega))]
      have h12v : w2.locals 12 = some (.int IntTy.u32 (done + 2)) := by simp [w2, Locals.upd]
      have hloadKv : Memory.load w2.mem (.int IntTy.u32) (.ptr kb ko) =
          .ok (.int IntTy.u32 (done + 2)) := by
        rw [show w2.mem = v1.mem by simp [w2, w1]]
        have hM' : v1.mem kb = some (kFold K ko (done + 1)) := by
          rw [hK1]
          rw [kFold_succ K ko done (hkn done (by omega))]
        exact kFold_load v1.mem kb ko (done + 1) K
          hM' hbk hcnt hk1_32
      have hrov : w2.ro = false := by
        rw [show w2.ro = v1.ro by rfl, hro1]
        simpa [u3, u2, u1] using hro
      have h0v : w2.locals 0 = some (.ptr ob oo) := by
        rw [show w2.locals 0 = v1.locals 0 by simp [w2, w1, Locals.upd]]
        rw [hloc1]
        simpa [u3, u2, u1, Locals.upd] using h0
      have h1v : w2.locals 1 = some (.ptr kb ko) := by
        rw [show w2.locals 1 = v1.locals 1 by simp [w2, w1, Locals.upd]]
        rw [hloc1]
        simpa [u3, u2, u1, Locals.upd] using h1
      have h2v : w2.locals 2 = some (.int IntTy.u32 n) := by
        rw [show w2.locals 2 = v1.locals 2 by simp [w2, w1, Locals.upd]]
        rw [hloc1]
        simpa [u3, u2, u1, Locals.upd] using h2
      have hk' : (done + 1) + (m + 1) = n - 1 := by omega
      obtain ⟨sF, hrunRest, hOF, hKF, hotherF⟩ :=
        ih (done + 1) w2 O K hk' h0v h1v h2v h12v hO1v hK1v hcnt hbk
          hb0 hb1 hb2 (by omega) (by omega) hrov
      refine ⟨sF, BlockRunsCall.jump htest (BlockRunsCall.jump hbody hrunRest), ?_, hKF, ?_⟩
      · simpa using hOF
      · intro x hxob hxkb
        rw [hotherF x hxob hxkb]
        have hv1 : w2.mem x = v1.mem x := by simp [w2, w1]
        rw [hv1]
        exact hother1 x hxob hxkb

theorem fan_loop_refines
    (s : State) (ob oo kb ko n : Nat) (O K : Block)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1)
    (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN (j + 1) = j + 2)
    (hb0 : ∀ j ≤ n, oo + emitI (j + 1) * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n, oo + emitI1 (j + 1) * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n, oo + emitI2 (j + 1) * 4 + 4 ≤ O.length)
    (hn3 : 3 ≤ n) (hn32 : n < 2 ^ 32)
    (hne : ob ≠ kb)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall fanStepProg s fanLoop 0 (.ret none) sF ∧
      sF.mem ob = some (fanFold O oo (n - 2)) ∧
      sF.mem kb = some (kFold K ko (n - 2)) ∧
      (∀ x, x ≠ ob → x ≠ kb → sF.mem x = s.mem x) := by
  let u1 : State := { s with locals := s.locals.upd 12 (.int IntTy.u32 1) }
  have hc12 : StepCall fanStepProg s (.const 12 (.int IntTy.u32 1)) .normal u1 :=
    StepCall.lift StepF.const
  have hj : StepCall fanStepProg u1 (.jump 1) (.jump 1) u1 :=
    StepCall.lift (StepF.jump (target := 1))
  have hinit : RunsCall fanStepProg s (fanLoop.block 0) (.jump 1) u1 := by
    rw [fanLoop_eq0]
    exact RunsCall.step hc12 (RunsCall.stop hj (by simp))
  have hk12 : 0 + ((n - 2) + 1) = n - 1 := by omega
  obtain ⟨sF, hrun, hOF, hKF, hother⟩ :=
    fan_loop_build (n - 2) n 0 u1 ob oo kb ko O K hk12
      (by simp [u1, Locals.upd, h0]) (by simpa [u1, Locals.upd] using h1)
      (by simpa [u1, Locals.upd] using h2) (by simp [u1, Locals.upd])
      (by simpa [u1, fanFold] using hO) (by simpa [u1, kFold] using hK)
      hcnt hbk hkn hb0 hb1 hb2 (by omega) (by omega) hn32 hne (by simp [u1, hro])
  refine ⟨sF, BlockRunsCall.jump hinit hrun, ?_, hKF, ?_⟩
  · simpa using hOF
  · intro x hxob hxkb
    rw [hother x hxob hxkb]

end Obj.C0
