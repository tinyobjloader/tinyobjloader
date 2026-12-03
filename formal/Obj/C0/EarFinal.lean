import Obj.C0.EarFlat

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: FlatC refinement of the final triangle emit

After `remaining ≤ 3`, the C code emits one triangle from the three survivors:

```
a = cur; b = nxt[a]; c = nxt[b]; tobj_tess_emit(out, &k, a, b, c);
```

Registers: 0 = out, 1 = &k, 2 = nxt base, 15 = cur, 20/21/22 = a/b/c,
30/31 = address temps.
-/

def earFinalFunc : Func where
  params := #[0, 1, 2, 15]
  entry := 0
  blocks := #[
    [.mov 20 15,
     .index 30 2 20 4,
     .load 21 (.int IntTy.u32) 30,
     .index 31 2 21 4,
     .load 22 (.int IntTy.u32) 31,
     .call none 8 #[0, 1, 20, 21, 22],
     .ret none].toArray
  ]

def earFinalProg : Prog := prog ++ #[earFinalFunc]
def fid_earFinal : Nat := prog.size

theorem ear_final_refines
    (s : State) (ob oo kb ko nb no : Nat) (O K N : Block)
    (k a b c : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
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
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneKN : kb ≠ nb)
    (hro : s.ro = false) :
    let O1 := splice O (oo + emitI k * 4) (encodeLE 4 a)
    let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 b)
    let O3 := splice O2 (oo + emitI2 k * 4) (encodeLE 4 c)
    let K1 := splice K ko (encodeLE 4 (emitKN k))
    ∃ sF, BlockRunsCall earFinalProg s earFinalFunc 0 (.ret none) sF ∧
      sF.mem ob = some O3 ∧ sF.mem kb = some K1 ∧
      sF.mem nb = some N := by
  dsimp only
  have hnoa : no + a * 4 ≤ N.length := by
    obtain ⟨h1c, _, _⟩ := hcellB
    omega
  have hnob : no + b * 4 ≤ N.length := by
    obtain ⟨h1c, _, _⟩ := hcellC
    omega
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 a) }
  have hmov20 : StepCall earFinalProg s (.mov 20 15) .normal u1 := by
    exact StepCall.lift (StepF.mov h15)
  have hptrA : Memory.ptrAddN u1.mem (.ptr nb no) (a * 4) =
      .ok (.ptr nb (no + a * 4)) := by
    simpa [u1] using ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N)
      (q := a * 4) hN hnoa
  let u2 := { u1 with locals := u1.locals.upd 30 (.ptr nb (no + a * 4)) }
  have hidxA : StepCall earFinalProg u1 (.index 30 2 20 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := a)
      (p' := .ptr nb (no + a * 4))
    · simpa [u2, Locals.upd, u1] using h2
    · simp [u2, u1, Locals.upd]
    · simpa [u2, Locals.upd] using hptrA
  have hloadB : Memory.load u2.mem (.int IntTy.u32) (.ptr nb (no + a * 4)) =
      .ok (.int IntTy.u32 b) := by
    have hcells : Cell N (no + a * 4) IntTy.u32.bytes b := by
      simpa [IntTy.u32, IntTy.bytes] using hcellB
    have hrb : readBytes u2.mem nb (no + a * 4) IntTy.u32.bytes =
        .ok (encodeLE IntTy.u32.bytes b) := by
      simpa [u2, u1] using readBytes_cell u1.mem nb (no + a * 4) IntTy.u32.bytes b N
        (by simpa [u1] using hN) hcells
    rw [Memory.load, hrb]
    simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
    obtain ⟨_, _, hv⟩ := hcellB
    simpa using hv
  let u3 := { u2 with locals := u2.locals.upd 21 (.int IntTy.u32 b) }
  have hld21 : StepCall earFinalProg u2 (.load 21 (.int IntTy.u32) 30) .normal u3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr nb (no + a * 4)) (v := .int IntTy.u32 b)
    · simp [u3, u2, Locals.upd]
    · simpa [u3, u2, Locals.upd] using hloadB
  have hptrB : Memory.ptrAddN u3.mem (.ptr nb no) (b * 4) =
      .ok (.ptr nb (no + b * 4)) := by
    simpa [u3, u2, u1] using ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N)
      (q := b * 4) hN hnob
  let u4 := { u3 with locals := u3.locals.upd 31 (.ptr nb (no + b * 4)) }
  have hidxB : StepCall earFinalProg u3 (.index 31 2 21 4) .normal u4 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := b)
      (p' := .ptr nb (no + b * 4))
    · simpa [u4, Locals.upd, u3, u2, u1] using h2
    · simpa [u4, Locals.upd, u3, Locals.upd] using (show u3.locals 21 = some (.int IntTy.u32 b) by simp [u3, Locals.upd])
    · simpa [u4, Locals.upd] using hptrB
  have hloadC : Memory.load u4.mem (.int IntTy.u32) (.ptr nb (no + b * 4)) =
      .ok (.int IntTy.u32 c) := by
    have hcells : Cell N (no + b * 4) IntTy.u32.bytes c := by
      simpa [IntTy.u32, IntTy.bytes] using hcellC
    have hrc : readBytes u4.mem nb (no + b * 4) IntTy.u32.bytes =
        .ok (encodeLE IntTy.u32.bytes c) := by
      simpa [u4, u3, u2, u1] using readBytes_cell u1.mem nb (no + b * 4) IntTy.u32.bytes c N
        (by simpa [u1] using hN) hcells
    rw [Memory.load, hrc]
    simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
    obtain ⟨_, _, hv⟩ := hcellC
    simpa using hv
  let u5 := { u4 with locals := u4.locals.upd 22 (.int IntTy.u32 c) }
  have hld22 : StepCall earFinalProg u4 (.load 22 (.int IntTy.u32) 31) .normal u5 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr nb (no + b * 4)) (v := .int IntTy.u32 c)
    · simp [u5, u4, Locals.upd]
    · simpa [u5, u4, Locals.upd] using hloadC
  obtain ⟨w1, hEmit, hO3, hK1, hloc1, hro1, hother1⟩ :=
    emit_call_summary_regs u5 ob oo kb ko a b c k O K 20 21 22
      (by simpa [u5, u4, u3, u2, u1, Locals.upd] using h0)
      (by simpa [u5, u4, u3, u2, u1, Locals.upd] using h1)
      (by simp [u5, u4, u3, u2, u1, Locals.upd])
      (by simp [u5, u4, u3, u2, u1, Locals.upd])
      (by simp [u5, u4, Locals.upd])
      (by simpa [u5, u4, u3, u2, u1, hneON, hneKN] using hO)
      (by simpa [u5, u4, u3, u2, u1, hK])
      (by simpa [u5, u4, u3, u2, u1] using hload)
      hb0 hb1 hb2 hbk hneOK (by simpa using hro)
  have hEmit2 : StepCall earFinalProg u5
      (.call none 8 #[0, 1, 20, 21, 22]) .normal w1 := by
    change StepCall (prog ++ #[earFinalFunc]) u5
      (.call none 8 #[0, 1, 20, 21, 22]) .normal w1
    exact stepCall_weaken_append (p := prog) (q := #[earFinalFunc]) hEmit
  have hret : StepCall earFinalProg w1 (.ret none) (.ret none) w1 :=
    StepCall.lift StepF.retNone
  have hrun : BlockRunsCall earFinalProg s earFinalFunc 0 (.ret none) w1 := by
    unfold earFinalFunc
    exact BlockRunsCall.ret (RunsCall.step hmov20 <| RunsCall.step hidxA <|
      RunsCall.step hld21 <| RunsCall.step hidxB <| RunsCall.step hld22 <|
      RunsCall.step hEmit2 (RunsCall.stop hret (by simp)))
  refine ⟨w1, hrun, ?_, ?_, ?_⟩
  · simpa [u5, u4, u3, u2, u1, hneON, hneKN] using hO3
  · simpa [u5, u4, u3, u2, u1, hK] using hK1
  · have hwN : w1.mem nb = s.mem nb := hother1 nb (Ne.symm hneON) (Ne.symm hneKN)
    simpa [hwN] using hN

end Obj.C0
