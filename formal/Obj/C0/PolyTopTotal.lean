import Obj.C0.PolyTopAll
import Obj.C0.EarTermination

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! # Capstone re-pointed to the wired run2d

`polyTopWFunc` is the polygon-core outer control with its `n >= 5` branch calling the *wired*
`run2d` (`run2dWiredFunc`: flags dispatch, `eps`/`wind`, ring init, reflex fill, fan or ear loop) in
`polyTopWProg = run2dWiredProg ++ #[polyTopWFunc]`.  `poly_top_total_ge5` composes the dispatch with
`run2d_wired_total`: for every `n >= 5` (and no termination or decision hypothesis) the emitted triangle
block is `scOut` of the derived script and the counter ends at `n - 2`. -/

def polyTopWFunc : Func where
  params := #[30, 0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 89]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3), .bin 21 .lt (some IntTy.u32) 30 20, .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.const 22 (.int IntTy.u32 4), .bin 23 .eq (some IntTy.u32) 30 22, .branch 23 3 4].toArray,
    [.ret none].toArray,
    [.const 24 (.int IntTy.u32 3), .bin 25 .eq (some IntTy.u32) 30 24, .branch 25 5 6].toArray,
    [.ret none].toArray,
    [.call none fid_wired
      #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89],
     .ret none].toArray
  ]

def polyTopWProg : Prog := run2dWiredProg ++ #[polyTopWFunc]

theorem polyW_ge3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : 3 ≤ n) :
    ∃ sD, RunsCall polyTopWProg s (polyTopWFunc.block 0) (.jump 2) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 3) }
  have hc : StepCall polyTopWProg s (.const 20 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 21 (.int IntTy.i32 0) }
  have hlt : StepCall polyTopWProg u1 (.bin 21 .lt (some IntTy.u32) 30 20) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hn] <;> omega <;> omega
  have hbr : StepCall polyTopWProg u2 (.branch 21 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hlt
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩

theorem polyW_ne4 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n ≠ 4) :
    ∃ sD, RunsCall polyTopWProg s (polyTopWFunc.block 2) (.jump 4) sD ∧
      sD.mem = s.mem ∧ sD.ro = s.ro ∧ sD.locals 30 = s.locals 30 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        sD.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 22 (.int IntTy.u32 4) }
  have hc : StepCall polyTopWProg s (.const 22 (.int IntTy.u32 4)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 23 (.int IntTy.i32 0) }
  have heq : StepCall polyTopWProg u1 (.bin 23 .eq (some IntTy.u32) 30 22) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 4) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h30
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall polyTopWProg u2 (.branch 23 3 4) (.jump 4) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  exact ⟨u2, RunsCall.step hc (RunsCall.step heq
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, rfl, rfl,
    (by intro r h20 h21 h22 h23 h24 h25; simp [u2, u1, Locals.upd, h20, h21, h22, h23, h24, h25])⟩



/-- **Capstone, `n >= 5`, re-pointed to the total wired `run2d`.** The top-level function dispatches on
`n` and calls the wired `run2d`; no script, decision or termination hypothesis. -/
theorem poly_top_total_ge5 (s : State) (n : Nat)
    (ob oo kb ko nb no pb po p2b p2o rb ro flags mask : Nat) (O K N P P2 R : Block)
    (h30 : s.locals 30 = some (.int IntTy.u32 n))
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n)) (h3 : s.locals 3 = some (.int IntTy.u32 0))
    (h4 : s.locals 4 = some (.ptr nb no)) (h5 : s.locals 5 = some (.ptr pb po))
    (h6 : s.locals 6 = some (.ptr p2b p2o)) (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h13 : s.locals 13 = some (.int IntTy.u32 0)) (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h15 : s.locals 15 = some (.int IntTy.u32 0)) (h27 : s.locals 27 = some (.int IntTy.u32 0))
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (h60 : s.locals 60 = some (.int IntTy.u32 0)) (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 0)) (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h65 : s.locals 65 = some (.f64 0)) (h66 : s.locals 66 = some (.f64 0))
    (h67 : s.locals 67 = some (.f64 0)) (h68 : s.locals 68 = some (.int IntTy.i32 0))
    (a26 a28 : Nat) (h26 : s.locals 26 = some (.int IntTy.u32 a26)) (h28 : s.locals 28 = some (.int IntTy.u32 a28))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K) (hN : s.mem nb = some N)
    (hP : s.mem pb = some P) (hP2 : s.mem p2b = some P2) (hR : s.mem rb = some R)
    (hflags : Nat.land flags mask = 0)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0) (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN j = j + 1)
    (hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length)
    (hn5 : 5 ≤ n) (hn31 : n ≤ 2 ^ 31)
    (hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length)
    (hp2 : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hRl : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length)
    (hreflex : ∃ i < n, fillBit P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) i = 1)
    (hd : ob ≠ kb ∧ nb ≠ pb ∧ ob ≠ nb ∧ ob ≠ pb ∧ kb ≠ nb ∧ kb ≠ pb ∧
      rb ≠ ob ∧ rb ≠ kb ∧ rb ≠ nb ∧ rb ≠ pb ∧ rb ≠ p2b ∧ nb ≠ p2b ∧ pb ≠ p2b ∧
      ob ≠ p2b ∧ kb ≠ p2b)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall polyTopWProg s polyTopWFunc 0 (.ret none) sF ∧
      sF.mem ob = some (scOut oo ko no po ro p2o (run2dWind P2 p2o n) (run2dEps P2 p2o n) P2
        (runAuto (earFuel n) n no po ro p2o N P R P2)
        ⟨ringFoldN N no n n, ringFoldP P po n n,
         fillR R ro P2 p2o n (run2dWind P2 p2o n) (run2dEps P2 p2o n) n, n - 1, 0, n⟩ 0 O K).1 ∧
      sF.mem kb = some (kFold K ko (n - 2)) := by
  obtain ⟨sD1, hD1, hmem1, hro1, h30D1, hloc1⟩ := polyW_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmem2, hro2, h30D2, hloc2⟩ :=
    polyW_ne4 sD1 n (by rw [h30D1]; exact h30) (by omega)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc24 : StepCall polyTopWProg sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 0) }
  have heq : StepCall polyTopWProg u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall polyTopWProg u2 (.branch 25 5 6) (.jump 6) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  have hb4 : RunsCall polyTopWProg sD2 (polyTopWFunc.block 4) (.jump 6) u2 :=
    RunsCall.step hc24 (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hu : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → u2.locals r = s.locals r := by
    intro r h20 h21 h22 h23 h24 h25
    simp [u2, u1, Locals.upd, h24, h25]
    rw [hloc2 r h20 h21 h22 h23 h24 h25, hloc1 r h20 h21 h22 h23 h24 h25]
  have hmemu : u2.mem = s.mem := by simp [u2, u1, hmem2, hmem1]
  have hrou : u2.ro = false := by simp [u2, u1, hro2, hro1, hro]
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n,
    .int IntTy.u32 0, .ptr nb no, .ptr pb po, .ptr p2b p2o,
    .int IntTy.u32 a26, .int IntTy.u32 0, .int IntTy.u32 a28,
    .int IntTy.u32 flags, .int IntTy.u32 mask,
    .int IntTy.u32 n, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
    .f64 0, .f64 0, .f64 0, .int IntTy.i32 0, .ptr rb ro]
  have hargs : readArgs u2.locals #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15,
      60, 61, 62, 63, 65, 66, 67, 68, 89] = some vs := by
    simp [readArgs, vs, hu 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0,
      hu 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1,
      hu 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2,
      hu 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3,
      hu 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4,
      hu 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5,
      hu 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6,
      hu 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h26,
      hu 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h27,
      hu 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h28,
      hu 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h31,
      hu 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h32,
      hu 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12,
      hu 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13,
      hu 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h14,
      hu 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15,
      hu 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h60,
      hu 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h61,
      hu 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h62,
      hu 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h63,
      hu 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h65,
      hu 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h66,
      hu 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h67,
      hu 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h68,
      hu 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h89]
  let F : State := ⟨frameLocals run2dWiredFunc.params vs, u2.mem, u2.ro⟩
  have fl : ∀ r v, (frameLocals run2dWiredFunc.params vs) r = some v → F.locals r = some v := fun _ _ h => h
  obtain ⟨sFc, hrun, hOF, hKF⟩ := run2d_wired_total F n ob oo kb ko nb no pb po p2b p2o rb ro flags mask
    O K N P P2 R
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [F, vs, run2dWiredFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simpa [F, hmemu] using hO) (by simpa [F, hmemu] using hK) (by simpa [F, hmemu] using hN)
    (by simpa [F, hmemu] using hP) (by simpa [F, hmemu] using hP2) (by simpa [F, hmemu] using hR)
    hflags hcnt hbk hkn hb0 hb1 hb2 hn5 hn31 hnidx hpidx hp2 hRl hreflex hd (by simpa [F] using hrou)
  have hf : polyTopWProg.getFunc fid_wired = some run2dWiredFunc :=
    getFunc_weaken_append (p := run2dWiredProg) (q := #[polyTopWFunc]) wired_in_wired
  have hcall : StepCall polyTopWProg u2
      (.call none fid_wired #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15,
        60, 61, 62, 63, 65, 66, 67, 68, 89]) .normal { u2 with mem := sFc.mem } :=
    StepCall.callNone (p := polyTopWProg) (f := fid_wired)
      (args := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89])
      (vs := vs) (fn := run2dWiredFunc) (v := none) (s' := sFc) hargs hf rfl
      (blockRunsCall_weaken_append (p := run2dWiredProg) (q := #[polyTopWFunc]) hrun)
  have hret : StepCall polyTopWProg { u2 with mem := sFc.mem } (.ret none) (.ret none)
      { u2 with mem := sFc.mem } := StepCall.lift StepF.retNone
  have hbody6 : BlockRunsCall polyTopWProg u2 polyTopWFunc 6 (.ret none) { u2 with mem := sFc.mem } :=
    BlockRunsCall.ret (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp)))
  exact ⟨{ u2 with mem := sFc.mem },
    BlockRunsCall.jump hD1 (BlockRunsCall.jump hD2 (BlockRunsCall.jump hb4 hbody6)), hOF, hKF⟩

end Obj.C0
