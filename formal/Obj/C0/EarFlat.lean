import Obj.C0.EarProgress
import Obj.C0.WorkBind
import Obj.C0.PolyCore4Proof
import Obj.C0.Weaken
import Obj.C0.Run2d

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: FlatC refinement of one clip/relink step

This is the core of the general `tobj_tess_run2d` branch. One clip iteration:

1. `tobj_tess_emit(out, &k, prev, cur, next)` writes the triangle;
2. `nxt[prev] = next` and `prv[next] = prev` splice `cur` out of the ring;
3. `remaining--`, `cur := next`, `guard := 0`, `relax := 0`.

Registers: 0 = out, 1 = &k, 2 = nxt base, 3 = prv base,
12 = remaining, 13 = guard, 14 = relax,
20 = prev, 21 = cur, 22 = next, 15 = next (new cur), 30/31/32/33 = temps.
-/

def earClipStepFunc : Func where
  params := #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]
  entry := 0
  blocks := #[
    [.call none 8 #[0, 1, 20, 21, 22],
     .index 30 2 20 4,
     .mov 31 22,
     .store (.int IntTy.u32) 30 31,
     .index 32 3 22 4,
     .store (.int IntTy.u32) 32 20,
     .const 33 (.int IntTy.u32 1),
     .bin 12 .sub (some IntTy.u32) 12 33,
     .mov 15 22,
     .const 13 (.int IntTy.u32 0),
     .const 14 (.int IntTy.u32 0),
     .ret none].toArray
  ]

def earClipStepProg : Prog := prog ++ #[fanStepFunc, earClipStepFunc]
def fid_earClipStep : Nat := prog.size + 1

theorem ear_clip_step_refines
    (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur next rem : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length)
    (hnidx : no + prev * 4 + 4 ≤ N.length)
    (hpidx : po + next * 4 + 4 ≤ P.length)
    (hrem : 0 < rem)
    (hrem32 : rem < 2 ^ 32)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hro : s.ro = false) :
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 prev)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 cur)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 next)
    let K1 := splice K ko (encodeLE 4 (emitKN k))
    let N1 := splice N (no + prev * 4) (encodeLE 4 next)
    let P1 := splice P (po + next * 4) (encodeLE 4 prev)
    ∃ sF, BlockRunsCall earClipStepProg s earClipStepFunc 0 (.ret none) sF ∧
      sF.mem ob = some O3 ∧ sF.mem kb = some K1 ∧
      sF.mem nb = some N1 ∧ sF.mem pb = some P1 ∧
      sF.locals 12 = some (.int IntTy.u32 (rem - 1)) ∧
      sF.locals 15 = some (.int IntTy.u32 next) ∧
      sF.locals 13 = some (.int IntTy.u32 0) ∧
      sF.locals 14 = some (.int IntTy.u32 0) ∧
      (∀ b, b ≠ ob → b ≠ kb → b ≠ nb → b ≠ pb → sF.mem b = s.mem b) ∧
      (rem - 1) < rem := by
  dsimp only
  -- 1. emit triangle (over the extended program)
  obtain ⟨w1, hEmit, hO3, hK1, hloc1, hro1, hother1⟩ :=
    emit_call_summary_regs s ob oo kb ko prev cur next k O K 20 21 22
      (by simpa using h0) (by simpa using h1)
      (by simpa using h20) (by simpa using h21) (by simpa using h22)
      (by simpa using hO) (by simpa using hK) (by simpa using hload)
      hb0 hb1 hb2 hbk hneOK (by simpa using hro)
  let u1 : State := { s with mem := w1.mem }
  have hu1loc : u1.locals = s.locals := by simp [u1, hloc1]
  have hu1ro : u1.ro = false := by simpa [u1, hro1] using hro
  have hu1nb : u1.mem nb = some N := by
    change w1.mem nb = some N
    rw [hother1 nb (Ne.symm hneON) (Ne.symm hneKN)]
    exact hN
  have hu1pb : u1.mem pb = some P := by
    change w1.mem pb = some P
    rw [hother1 pb (Ne.symm hneOP) (Ne.symm hneKP)]
    exact hP
  have hw1eq : w1 = u1 := by
    cases w1 with
    | mk wl wm wr =>
        dsimp [u1] at *
        rw [hloc1, hro1]
  have hu1l0 : u1.locals 0 = some (.ptr ob oo) := by simpa [hu1loc] using h0
  have hu1l2 : u1.locals 2 = some (.ptr nb no) := by simpa [hu1loc] using h2
  have hu1l3 : u1.locals 3 = some (.ptr pb po) := by simpa [hu1loc] using h3
  have hu1l20 : u1.locals 20 = some (.int IntTy.u32 prev) := by simpa [hu1loc] using h20
  have hu1l21 : u1.locals 21 = some (.int IntTy.u32 cur) := by simpa [hu1loc] using h21
  have hu1l22 : u1.locals 22 = some (.int IntTy.u32 next) := by simpa [hu1loc] using h22
  have hu1l12 : u1.locals 12 = some (.int IntTy.u32 rem) := by simpa [hu1loc] using h12
  have hEmit2 : StepCall earClipStepProg s
      (.call none 8 #[0, 1, 20, 21, 22]) .normal u1 := by
    have hEmit' := hEmit
    rw [hw1eq] at hEmit'
    simpa [earClipStepProg] using stepCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc]) hEmit' 
  -- 2. nxt[prev] = next
  have hnptr : Memory.ptrAddN u1.mem (.ptr nb no) (prev * 4) =
      .ok (.ptr nb (no + prev * 4)) := by
    simpa using ptrAddN_eq (m := u1.mem) (b := nb) (o := no) (R := N)
      (q := prev * 4) hu1nb (by omega)
  let u2 := { u1 with locals := u1.locals.upd 30 (.ptr nb (no + prev * 4)) }
  have hidxN : StepCall earClipStepProg u1 (.index 30 2 20 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := prev)
      (p' := .ptr nb (no + prev * 4))
    · simpa [u2, Locals.upd] using hu1l2
    · simpa [u2, Locals.upd] using hu1l20
    · simpa [u2, Locals.upd] using hnptr
  let u3 := { u2 with locals := u2.locals.upd 31 (.int IntTy.u32 next) }
  have hmov31 : StepCall earClipStepProg u2 (.mov 31 22) .normal u3 := by
    apply StepCall.lift
    apply StepF.mov
    simpa [u3, u2, Locals.upd] using hu1l22
  have hnstore : Memory.store u3.mem (.int IntTy.u32)
      (.ptr nb (no + prev * 4)) (.int IntTy.u32 next) =
      .ok (u3.mem.upd nb (splice N (no + prev * 4) (encodeLE 4 next))) := by
    simpa [Memory.store, IntTy.bytes, IntTy.u32] using
      writeBytes_eq u3.mem nb (no + prev * 4) N hu1nb (encodeLE 4 next)
        (by simpa using hnidx)
  let u4 := { u3 with mem := u3.mem.upd nb (splice N (no + prev * 4) (encodeLE 4 next)) }
  have hstN : StepCall earClipStepProg u3
      (.store (.int IntTy.u32) 30 31) .normal u4 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr nb (no + prev * 4))
      (v := .int IntTy.u32 next)
      (m' := u3.mem.upd nb (splice N (no + prev * 4) (encodeLE 4 next)))
    · simp [u3, u2, Locals.upd]
    · simp [u3, Locals.upd]
    · simpa [u4, u3, u2, hu1ro]
    · exact hnstore
  -- 3. prv[next] = prev
  have hu4pb : u4.mem pb = some P := by simp [u4, u3, u2, hu1pb, Ne.symm hneNP]
  have hpptr : Memory.ptrAddN u4.mem (.ptr pb po) (next * 4) =
      .ok (.ptr pb (po + next * 4)) := by
    simpa using ptrAddN_eq (m := u4.mem) (b := pb) (o := po) (R := P)
      (q := next * 4) hu4pb (by omega)
  let u5 := { u4 with locals := u4.locals.upd 32 (.ptr pb (po + next * 4)) }
  have hidxP : StepCall earClipStepProg u4 (.index 32 3 22 4) .normal u5 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := next)
      (p' := .ptr pb (po + next * 4))
    · simpa [u5, u4, u3, u2, Locals.upd] using hu1l3
    · simpa [u5, u4, u3, u2, Locals.upd] using hu1l22
    · simpa [u5] using hpptr
  have hpstore : Memory.store u5.mem (.int IntTy.u32)
      (.ptr pb (po + next * 4)) (.int IntTy.u32 prev) =
      .ok (u5.mem.upd pb (splice P (po + next * 4) (encodeLE 4 prev))) := by
    simpa [Memory.store, IntTy.bytes, IntTy.u32] using
      writeBytes_eq u5.mem pb (po + next * 4) P hu4pb (encodeLE 4 prev)
        (by simpa using hpidx)
  let u6 := { u5 with mem := u5.mem.upd pb (splice P (po + next * 4) (encodeLE 4 prev)) }
  have hstP : StepCall earClipStepProg u5
      (.store (.int IntTy.u32) 32 20) .normal u6 := by
    apply StepCall.lift
    apply StepF.store (pv := .ptr pb (po + next * 4))
      (v := .int IntTy.u32 prev)
      (m' := u5.mem.upd pb (splice P (po + next * 4) (encodeLE 4 prev)))
    · simp [u5, Locals.upd]
    · simpa [u5, u4, u3, u2, Locals.upd] using hu1l20
    · simpa [u6, u5, hu1ro]
    · exact hpstore
  -- 4. remaining--
  let u7 := { u6 with locals := u6.locals.upd 33 (.int IntTy.u32 1) }
  have hc33 : StepCall earClipStepProg u6 (.const 33 (.int IntTy.u32 1)) .normal u7 :=
    StepCall.lift StepF.const
  let u8 := { u7 with locals := u7.locals.upd 12 (.int IntTy.u32 (rem - 1)) }
  have hsub : StepCall earClipStepProg u7
      (.bin 12 .sub (some IntTy.u32) 12 33) .normal u8 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (rem - 1))
    · simp [u8, u7, Locals.upd, u6, u5, u4, u3, u2, hu1l12]
    · simp [u8, u7, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u32]
      have hltI : (↑rem - 1 : Int) < 4294967296 := by omega
      have hnonneg : 0 ≤ (↑rem - 1 : Int) := by omega
      rw [Int.emod_eq_of_lt hnonneg hltI]
      omega
  -- 5. cur = next, guard = 0, relax = 0
  let u9 := { u8 with locals := u8.locals.upd 15 (.int IntTy.u32 next) }
  have hmov15 : StepCall earClipStepProg u8 (.mov 15 22) .normal u9 := by
    apply StepCall.lift
    apply StepF.mov
    simp [u9, u8, u7, u6, u5, u4, u3, u2, Locals.upd, hu1l22]
  let u10 := { u9 with locals := u9.locals.upd 13 (.int IntTy.u32 0) }
  have hg0 : StepCall earClipStepProg u9 (.const 13 (.int IntTy.u32 0)) .normal u10 :=
    StepCall.lift StepF.const
  let u11 := { u10 with locals := u10.locals.upd 14 (.int IntTy.u32 0) }
  have hr0 : StepCall earClipStepProg u10 (.const 14 (.int IntTy.u32 0)) .normal u11 :=
    StepCall.lift StepF.const
  have hret : StepCall earClipStepProg u11 (.ret none) (.ret none) u11 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earClipStepProg s earClipStepFunc 0 (.ret none) u11 := by
    unfold earClipStepFunc
    exact BlockRunsCall.ret (RunsCall.step hEmit2 <| RunsCall.step hidxN <|
      RunsCall.step hmov31 <| RunsCall.step hstN <| RunsCall.step hidxP <|
      RunsCall.step hstP <| RunsCall.step hc33 <| RunsCall.step hsub <|
      RunsCall.step hmov15 <| RunsCall.step hg0 <|
      RunsCall.step hr0 (RunsCall.stop hret (by simp)))
  refine ⟨u11, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ob
    simpa [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hneON, hneOP] using hO3
  · -- kb
    simpa [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hneKN, hneKP] using hK1
  · -- nb
    simp [u11, u10, u9, u8, u7, u6, u5, u4, hneNP, hu1nb]
  · -- pb
    simp [u11, u10, u9, u8, u7, u6, u5, hu4pb]
  · simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, Locals.upd]
  · simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, Locals.upd]
  · simp [u11, u10, u9, Locals.upd]
  · simp [u11, u10, Locals.upd]
  · intro b hbo hbk hbn hbp
    simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, hbo, hbk, hbn, hbp]
    exact hother1 b hbo hbk
  · exact Nat.sub_lt hrem (by decide)

end Obj.C0
