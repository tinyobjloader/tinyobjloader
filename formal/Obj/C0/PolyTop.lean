import Obj.C0.PolyDispatch

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# polygon-core outer control

A single function that chains the `n < 3`, `n == 4` and `n == 3` tests and
routes to one of four branch blocks: early return, n4, n3, or run2d (n >= 5).
The branch bodies are the separately proved `n3_full_refines`,
`n4_full_refines` and `run2d_refines`; this module proves the routing for the
n < 3 and n >= 5 ranges (the n = 3 / 4 branches are wired in `PolyTopAll.lean`).
-/

def polyTopFunc : Func where
  params := #[30, 0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 89]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3),
     .bin 21 .lt (some IntTy.u32) 30 20,
     .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.const 22 (.int IntTy.u32 4),
     .bin 23 .eq (some IntTy.u32) 30 22,
     .branch 23 3 4].toArray,
    [.ret none].toArray,
    [.const 24 (.int IntTy.u32 3),
     .bin 25 .eq (some IntTy.u32) 30 24,
     .branch 25 5 6].toArray,
    [.ret none].toArray,
    [.call none fid_run2dTop
      #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89],
     .ret none].toArray
  ]

def polyTopProg : Prog := polyDispatchProg ++ #[polyTopFunc]
def fid_polyTop : Nat := polyDispatchProg.size
theorem fid_polyTop_correct : polyTopProg.getFunc fid_polyTop = some polyTopFunc := by
  simp [polyTopProg, fid_polyTop, Prog.getFunc]


theorem polyTop_eq0 : polyTopFunc.block 0 = polyDispatchFunc.block 0 := rfl
theorem polyTop_eq2 : polyTopFunc.block 2 = polyDispatchFunc.block 2 := rfl

theorem poly_top_lt3_gen (g : Func) (hg0 : g.block 0 = polyTopFunc.block 0) (hg1 : g.block 1 = polyTopFunc.block 1)
    (hg2 : g.block 2 = polyTopFunc.block 2) (hg4 : g.block 4 = polyTopFunc.block 4)
    (hg6 : g.block 6 = polyTopFunc.block 6)
    (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n < 3) :
    ∃ sF, BlockRunsCall polyTopProg s g 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨sD, hD, hmemD, hroD, h30D⟩ := poly_dispatch_lt3 s n h30 hn
  have hbody : BlockRunsCall polyTopProg sD g 1 (.ret none) sD := by
    have hret : StepCall polyTopProg sD (.ret none) (.ret none) sD :=
      StepCall.lift StepF.retNone
    exact BlockRunsCall.ret (by rw [hg1]; exact RunsCall.stop (rest := []) hret (by simp))
  have hrun : BlockRunsCall polyTopProg s g 0 (.ret none) sD := by
    rw [← polyTop_eq0, ← hg0] at hD
    exact BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD) hbody
  exact ⟨sD, hrun, hmemD, hroD⟩

theorem poly_top_lt3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n < 3) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  exact poly_top_lt3_gen polyTopFunc rfl rfl rfl rfl rfl s n h30 hn

theorem poly_top_4 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 4) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, _⟩ := poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD, hD2, hmemD, hroD, h30D2⟩ := poly_dispatch_4 sD1 n (by simpa [h30D1] using h30) hn
  have hbody : BlockRunsCall polyTopProg sD polyTopFunc 3 (.ret none) sD := by
    have hret : StepCall polyTopProg sD (.ret none) (.ret none) sD :=
      StepCall.lift StepF.retNone
    exact BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp))
  have hrun : BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sD := by
    rw [← polyTop_eq0] at hD1; rw [← polyTop_eq2] at hD2
    exact BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD1)
      (BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD2) hbody)
  exact ⟨sD, hrun, by rw [hmemD, hmemD1], by rw [hroD, hroD1]⟩

theorem poly_top_3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 3) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, _⟩ := poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmemD2, hroD2, h30D2, _⟩ := poly_dispatch_ne4 sD1 n (by rw [h30D1]; exact h30) (by omega : n ≠ 4)
  -- need a theorem for block 4's n==3 test; prove it inline
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc : StepCall polyTopProg sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 1) }
  have heq : StepCall polyTopProg u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · subst n
      simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall polyTopProg u2 (.branch 25 5 6) (.jump 5) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall polyTopProg sD2 (polyTopFunc.block 4) (.jump 5) u2 :=
    RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hbody : BlockRunsCall polyTopProg u2 polyTopFunc 5 (.ret none) u2 := by
    have hret : StepCall polyTopProg u2 (.ret none) (.ret none) u2 :=
      StepCall.lift StepF.retNone
    exact BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp))
  have hrun : BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) u2 := by
    rw [← polyTop_eq0] at hD1; rw [← polyTop_eq2] at hD2
    exact BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD1)
      (BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD2)
        (BlockRunsCall.jump hD3 hbody))
  exact ⟨u2, hrun, by rw [hmemD2, hmemD1], by rw [hroD2, hroD1]⟩

structure PolyMemCtx (s : State) (n : Nat) where
  ob : Nat
  oo : Nat
  kb : Nat
  ko : Nat
  O : Block
  K : Block
  flags : Nat
  mask : Nat
  h30 : s.locals 30 = some (.int IntTy.u32 n)
  h0 : s.locals 0 = some (.ptr ob oo)
  h1 : s.locals 1 = some (.ptr kb ko)
  h2 : s.locals 2 = some (.int IntTy.u32 n)
  h31 : s.locals 31 = some (.int IntTy.u32 flags)
  h32 : s.locals 32 = some (.int IntTy.u32 mask)
  h12 : s.locals 12 = some (.int IntTy.u32 n)
  h15 : s.locals 15 = some (.int IntTy.u32 0)
  hO : s.mem ob = some O
  hK : s.mem kb = some K
  hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0
  hbk : ko + 4 ≤ K.length
  hkn : ∀ j ≤ n, emitKN j = j + 1
  hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length
  hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length
  hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length
  hn32 : n < 2 ^ 32
  hn31 : n ≤ 2 ^ 31
  hflags : Nat.land flags mask = 0
  hne : ob ≠ kb
  hro : s.ro = false
  nb : Nat
  no : Nat
  pb : Nat
  po : Nat
  N : Block
  P : Block
  prev : Nat
  d : Nat
  cc : Nat
  h3s : s.locals 3 = some (.int IntTy.u32 0)
  h4s : s.locals 4 = some (.ptr nb no)
  h5s : s.locals 5 = some (.ptr pb po)
  h13s : s.locals 13 = some (.int IntTy.u32 0)
  h14s : s.locals 14 = some (.int IntTy.u32 0)
  h26s : s.locals 26 = some (.int IntTy.u32 prev)
  h27s : s.locals 27 = some (.int IntTy.u32 0)
  h28s : s.locals 28 = some (.int IntTy.u32 d)
  h60s : s.locals 60 = some (.int IntTy.u32 0)
  h61s : s.locals 61 = some (.int IntTy.u32 0)
  h62s : s.locals 62 = some (.int IntTy.u32 0)
  h63s : s.locals 63 = some (.int IntTy.u32 0)
  h65s : s.locals 65 = some (.f64 0)
  h66s : s.locals 66 = some (.f64 0)
  h67s : s.locals 67 = some (.f64 0)
  h68s : s.locals 68 = some (.int IntTy.i32 0)
  p2b : Nat
  p2o : Nat
  P2 : Block
  h6s : s.locals 6 = some (.ptr p2b p2o)
  hP2s : s.mem p2b = some P2
  hp2idxs : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length
  hneOP2s : ob ≠ p2b
  hneKP2s : kb ≠ p2b
  hneNP2s : nb ≠ p2b
  hnePP2s : pb ≠ p2b
  hN : s.mem nb = some N
  hP : s.mem pb = some P
  hcellA0 : Cell N (no + 0 * 4) 4 d
  hcellB0 : Cell N (no + d * 4) 4 cc
  hnidx : ∀ j < n, no + j * 4 + 4 ≤ N.length
  hpidx : ∀ j < n, po + j * 4 + 4 ≤ P.length
  hprevn : prev < n
  hdn : d < n
  hccn : cc < n
  hposA : no + 0 * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + 0 * 4
  hposB : no + d * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + d * 4
  hneON : ob ≠ nb
  hneOP : ob ≠ pb
  hneKN : kb ≠ nb
  hneKP : kb ≠ pb
  hneNP : nb ≠ pb
  rxb : Nat
  rxo : Nat
  RX : Block
  h89s : s.locals 89 = some (.ptr rxb rxo)
  hRXs : s.mem rxb = some RX
  hneRO : rxb ≠ ob
  hneRK : rxb ≠ kb
  hneRN : rxb ≠ nb
  hneRP : rxb ≠ pb
  hneRP2 : rxb ≠ p2b
  ksC : Nat
  hfirstC : FirstHit N no n (nxtCell N no d) prev ksC
  hbit01 : ∀ q, (reflexByte RX rxo q >>> (q &&& 7)) % 2 = 0 ∨
                 (reflexByte RX rxo q >>> (q &&& 7)) % 2 = 1
  hRlen : ∀ q < n, rxo + (q >>> 3) + 1 ≤ RX.length
  hclipC : ∀ j < n - 3, ClipCond P2 p2o prev (iterN (nxtCell N no) j 0)
    (nxtCell N no (iterN (nxtCell N no) j 0)) n (run2dWind P2 p2o n) (run2dEps P2 p2o n)
  hwalkC : ∀ j ≤ n - 3 + 1, iterN (nxtCell N no) j 0 ≠ prev
  hwalkNC : ∀ j ≤ n - 3 + 1, iterN (nxtCell N no) j 0 < n
  pp : Nat
  hppn : pp < n
  hcellPp : Cell P (po + prev * 4) 4 pp

theorem poly_top_ge5_gen (g : Func) (hg0 : g.block 0 = polyTopFunc.block 0) (hg1 : g.block 1 = polyTopFunc.block 1)
    (hg2 : g.block 2 = polyTopFunc.block 2) (hg4 : g.block 4 = polyTopFunc.block 4)
    (hg6 : g.block 6 = polyTopFunc.block 6)
    (s : State) (n : Nat) (c : PolyMemCtx s n) (hn5 : 5 ≤ n) :
    ∃ sF, BlockRunsCall polyTopProg s g 0 (.ret none) sF ∧ sF.ro = s.ro ∧
      sF.mem c.kb = some (kFold c.K c.ko (n - 2)) ∧
      Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) =
        .ok (.int IntTy.u32 (n - 2)) ∧
      sF.mem c.ob ≠ none ∧
      (kFold c.K c.ko (n - 2)).length = c.K.length := by
  rcases c with ⟨ob, oo, kb, ko, O, K, flags, mask, h30, h0, h1, h2, h31, h32, h12, h15, hO, hK, hcnt, hbk, hkn, hb0, hb1, hb2, hn32, hn31, hflags, hne, hro, nb, no, pb, po, N, P, prev, d, cc, h3s, h4s, h5s, h13s, h14s, h26s, h27s, h28s, h60s, h61s, h62s, h63s, h65s, h66s, h67s, h68s, p2b, p2o, P2, h6s, hP2s, hp2idxs, hneOP2s, hneKP2s, hneNP2s, hnePP2s, hN, hP, hcellA0, hcellB0, hnidx, hpidx, hprevn, hdn, hccn, hposA, hposB, hneON, hneOP, hneKN, hneKP, hneNP, rxb, rxo, RX, h89s, hRXs, hneRO, hneRK, hneRN, hneRP, hneRP2, ksC, hfirstC, hbit01, hRlen, hclipC, hwalkC, hwalkNC, pp, hppn, hcellPp⟩
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, hlocD1⟩ := poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmemD2, hroD2, h30D2, hlocD2⟩ :=
    poly_dispatch_ne4 sD1 n (by rw [h30D1]; exact h30) (by omega : n ≠ 4)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc24 : StepCall polyTopProg sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 0) }
  have heq : StepCall polyTopProg u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall polyTopProg u2 (.branch 25 5 6) (.jump 6) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall polyTopProg sD2 (g.block 4) (.jump 6) u2 := by
    rw [hg4]
    exact RunsCall.step hc24 (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hD1a : RunsCall polyDispatchProg s (g.block 0) (.jump 2) sD1 := by
    rw [hg0]
    change RunsCall polyDispatchProg s (polyDispatchFunc.block 0) (.jump 2) sD1
    exact hD1
  have hD2a : RunsCall polyDispatchProg sD1 (g.block 2) (.jump 4) sD2 := by
    rw [hg2]
    change RunsCall polyDispatchProg sD1 (polyDispatchFunc.block 2) (.jump 4) sD2
    exact hD2
  have hD1' : RunsCall polyTopProg s (g.block 0) (.jump 2) sD1 := by
    exact runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD1a
  have hD2' : RunsCall polyTopProg sD1 (g.block 2) (.jump 4) sD2 := by
    exact runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD2a
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n,
    .int IntTy.u32 0, .ptr nb no, .ptr pb po, .ptr p2b p2o,
    .int IntTy.u32 prev, .int IntTy.u32 0, .int IntTy.u32 d,
    .int IntTy.u32 flags, .int IntTy.u32 mask,
    .int IntTy.u32 n, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0,
    .f64 0, .f64 0, .f64 0, .int IntTy.i32 0, .ptr rxb rxo]
  have hf0 : run2dFullProg.getFunc fid_run2dTop = some run2dTopFunc := by
    exact fid_run2dTop_scan_correct
  have hf : polyTopProg.getFunc fid_run2dTop = some run2dTopFunc := by
    exact getFunc_weaken_append (p := run2dFullProg ++ #[polyDispatchFunc])
      (q := #[polyTopFunc]) (getFunc_weaken_append (p := run2dFullProg)
        (q := #[polyDispatchFunc]) hf0)
  have h0u : u2.locals 0 = s.locals 0 := by
    calc u2.locals 0 = sD2.locals 0 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 0 := hlocD2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 0 := hlocD1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1u : u2.locals 1 = s.locals 1 := by
    calc u2.locals 1 = sD2.locals 1 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 1 := hlocD2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 1 := hlocD1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2u : u2.locals 2 = s.locals 2 := by
    calc u2.locals 2 = sD2.locals 2 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 2 := hlocD2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 2 := hlocD1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31u : u2.locals 31 = s.locals 31 := by
    calc u2.locals 31 = sD2.locals 31 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 31 := hlocD2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 31 := hlocD1 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32u : u2.locals 32 = s.locals 32 := by
    calc u2.locals 32 = sD2.locals 32 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 32 := hlocD2 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 32 := hlocD1 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12u : u2.locals 12 = s.locals 12 := by
    calc u2.locals 12 = sD2.locals 12 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 12 := hlocD2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 12 := hlocD1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15u : u2.locals 15 = s.locals 15 := by
    calc u2.locals 15 = sD2.locals 15 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 15 := hlocD2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 15 := hlocD1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3u : u2.locals 3 = s.locals 3 := by
    calc u2.locals 3 = sD2.locals 3 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 3 := hlocD2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 3 := hlocD1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4u : u2.locals 4 = s.locals 4 := by
    calc u2.locals 4 = sD2.locals 4 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 4 := hlocD2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 4 := hlocD1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5u : u2.locals 5 = s.locals 5 := by
    calc u2.locals 5 = sD2.locals 5 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 5 := hlocD2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 5 := hlocD1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13u : u2.locals 13 = s.locals 13 := by
    calc u2.locals 13 = sD2.locals 13 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 13 := hlocD2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 13 := hlocD1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14u : u2.locals 14 = s.locals 14 := by
    calc u2.locals 14 = sD2.locals 14 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 14 := hlocD2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 14 := hlocD1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26u : u2.locals 26 = s.locals 26 := by
    calc u2.locals 26 = sD2.locals 26 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 26 := hlocD2 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 26 := hlocD1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27u : u2.locals 27 = s.locals 27 := by
    calc u2.locals 27 = sD2.locals 27 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 27 := hlocD2 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 27 := hlocD1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28u : u2.locals 28 = s.locals 28 := by
    calc u2.locals 28 = sD2.locals 28 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 28 := hlocD2 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 28 := hlocD1 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h60u : u2.locals 60 = s.locals 60 := by
    calc u2.locals 60 = sD2.locals 60 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 60 := hlocD2 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 60 := hlocD1 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h61u : u2.locals 61 = s.locals 61 := by
    calc u2.locals 61 = sD2.locals 61 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 61 := hlocD2 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 61 := hlocD1 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h62u : u2.locals 62 = s.locals 62 := by
    calc u2.locals 62 = sD2.locals 62 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 62 := hlocD2 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 62 := hlocD1 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h63u : u2.locals 63 = s.locals 63 := by
    calc u2.locals 63 = sD2.locals 63 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 63 := hlocD2 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 63 := hlocD1 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h65u : u2.locals 65 = s.locals 65 := by
    calc u2.locals 65 = sD2.locals 65 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 65 := hlocD2 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 65 := hlocD1 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h66u : u2.locals 66 = s.locals 66 := by
    calc u2.locals 66 = sD2.locals 66 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 66 := hlocD2 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 66 := hlocD1 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h67u : u2.locals 67 = s.locals 67 := by
    calc u2.locals 67 = sD2.locals 67 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 67 := hlocD2 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 67 := hlocD1 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h68u : u2.locals 68 = s.locals 68 := by
    calc u2.locals 68 = sD2.locals 68 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 68 := hlocD2 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 68 := hlocD1 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h89u : u2.locals 89 = s.locals 89 := by
    calc u2.locals 89 = sD2.locals 89 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 89 := hlocD2 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 89 := hlocD1 89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6u : u2.locals 6 = s.locals 6 := by
    calc u2.locals 6 = sD2.locals 6 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 6 := hlocD2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 6 := hlocD1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hargs : readArgs u2.locals
      #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3s, h4s, h5s, h6s, h26s, h27s, h28s, h60s, h61s, h62s, h63s, h65s, h66s, h67s, h68s, h89s, h31, h32, h12, h13s, h14s, h15,
      h0u, h1u, h2u, h3u, h4u, h5u, h6u, h26u, h27u, h28u, h60u, h61u, h62u, h63u, h65u, h66u, h67u, h68u, h89u, h31u, h32u, h12u, h13u, h14u, h15u]
  let frame : State := ⟨frameLocals run2dTopFunc.params vs, u2.mem, u2.ro⟩
  have hf0l : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1l : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2l : frame.locals 2 = some (.int IntTy.u32 n) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf31l : frame.locals 31 = some (.int IntTy.u32 flags) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf32l : frame.locals 32 = some (.int IntTy.u32 mask) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12l : frame.locals 12 = some (.int IntTy.u32 n) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf15l : frame.locals 15 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3l : frame.locals 3 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4l : frame.locals 4 = some (.ptr nb no) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5l : frame.locals 5 = some (.ptr pb po) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf6l : frame.locals 6 = some (.ptr p2b p2o) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf13l : frame.locals 13 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf14l : frame.locals 14 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf26l : frame.locals 26 = some (.int IntTy.u32 prev) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf27l : frame.locals 27 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf28l : frame.locals 28 = some (.int IntTy.u32 d) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf60l : frame.locals 60 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf61l : frame.locals 61 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf62l : frame.locals 62 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf63l : frame.locals 63 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf89l : frame.locals 89 = some (.ptr rxb rxo) := by simp [frame, vs, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf65l : frame.locals 65 = some (.f64 0) := by
    simp [frame, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go, vs]
  have hf66l : frame.locals 66 = some (.f64 0) := by
    simp [frame, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go, vs]
  have hf67l : frame.locals 67 = some (.f64 0) := by
    simp [frame, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go, vs]
  have hf68l : frame.locals 68 = some (.int IntTy.i32 0) := by
    simp [frame, run2dTopFunc, run2dTopFuncScan, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go, vs]
  obtain ⟨sR, bR, hRbody, hfanPost, hfanKLoad, hearPost, hbR12, harith, hRro, hkcellR, hlenR, hklenR, _⟩ :=
    run2d_refines frame n ⟨ob, oo, kb, ko, O, K, flags, mask, hf0l, hf1l, hf2l, hf12l, hf15l, hf31l, hf32l, (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hO)), (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hK)), hcnt, hbk, hkn, (by intro j hj; simpa [frame] using hb0 j hj), (by intro j hj; simpa [frame] using hb1 j hj), (by intro j hj; simpa [frame] using hb2 j hj), (by omega : 3 ≤ n), hn32, (by simp [frame, hne]), (by simpa [frame, u2, u1] using (by rw [hroD2, hroD1]; exact hro)), nb, no, pb, po, N, P, prev, d, cc, hf3l, hf4l, hf5l, hf13l, hf14l, hf26l, hf27l, hf28l, hf60l, hf61l, hf62l, hf63l, hf65l, hf66l, hf67l, hf68l, p2b, p2o, P2, hf6l, (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hP2s)), (by intro j hj; simpa [frame] using hp2idxs j hj),
      (by simpa [frame] using hneOP2s), (by simpa [frame] using hneKP2s),
      (by simpa [frame] using hneNP2s), (by simpa [frame] using hnePP2s),
      (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hN)), (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hP)), (by simpa [frame] using hcellA0), (by simpa [frame] using hcellB0), (by intro j hj; simpa [frame] using hnidx j hj), (by intro j hj; simpa [frame] using hpidx j hj), hprevn, hdn, hccn, hposA, hposB, hneON, hneOP, hneKN, hneKP, hneNP⟩
      ⟨rxb, rxo, RX, hf89l, (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hRXs)),
        hneRO, hneRK, hneRN, hneRP, hneRP2, ksC, hfirstC, hbit01, hRlen,
        hclipC, hwalkC, hwalkNC, pp, hppn, hcellPp⟩
  have hRbody' : BlockRunsCall polyTopProg frame run2dTopFunc 0 (.ret none) sR := by
    exact blockRunsCall_weaken_append (p := run2dFullProg ++ #[polyDispatchFunc])
      (q := #[polyTopFunc]) (blockRunsCall_weaken_append (p := run2dFullProg)
        (q := #[polyDispatchFunc]) hRbody)
  have hcall : StepCall polyTopProg u2
      (.call none fid_run2dTop #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89]) .normal { u2 with mem := sR.mem } := by
    exact StepCall.callNone (p := polyTopProg) (f := fid_run2dTop)
      (args := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89]) (vs := vs) (fn := run2dTopFunc) (v := none)
      (s' := sR) hargs hf rfl hRbody'
  have hret : StepCall polyTopProg { u2 with mem := sR.mem } (.ret none) (.ret none)
      { u2 with mem := sR.mem } := StepCall.lift StepF.retNone
  have hbody6 : BlockRunsCall polyTopProg u2 g 6 (.ret none)
      { u2 with mem := sR.mem } := by
    exact BlockRunsCall.ret (by rw [hg6]; exact RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp)))
  refine ⟨{ u2 with mem := sR.mem }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BlockRunsCall.jump hD1' (BlockRunsCall.jump hD2'
      (BlockRunsCall.jump hD3 hbody6))
  · simp [u2, u1, hroD2, hroD1]
  · have hkR : sR.mem kb = some (kFold K ko (n - 2)) := by
      rcases hbR12 with hb1 | hb2
      · exact (hfanPost hb1).2.2
      · exact (hearPost hb2).2
    simpa using hkR
  · have hkF : sR.mem kb = some (kFold K ko (n - 2)) := by
      rcases hbR12 with hb1 | hb2
      · exact (hfanPost hb1).2.2
      · exact (hearPost hb2).2
    have h : (n - 2) + 1 = n - 1 := by omega
    change Memory.load sR.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 (n - 2))
    simpa [h] using kFold_load sR.mem kb ko (n - 2) K hkF hbk hcnt (by omega)
  · have hkF : sR.mem kb = some (kFold K ko (n - 2)) := by
      rcases hbR12 with hb1 | hb2
      · exact (hfanPost hb1).2.2
      · exact (hearPost hb2).2
    rcases hbR12 with hb1 | hb2
    · have hh := (hfanPost hb1).1
      intro hn
      rw [hn] at hh
      cases hh
    · have hh := (hearPost hb2).1
      intro hn
      rw [hn] at hh
      cases hh
  · exact hklenR

theorem poly_top_ge5 (s : State) (n : Nat) (c : PolyMemCtx s n) (hn5 : 5 ≤ n) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧ sF.ro = s.ro ∧
      sF.mem c.kb = some (kFold c.K c.ko (n - 2)) ∧
      Memory.load sF.mem (.int IntTy.u32) (.ptr c.kb c.ko) =
        .ok (.int IntTy.u32 (n - 2)) ∧
      sF.mem c.ob ≠ none ∧
      (kFold c.K c.ko (n - 2)).length = c.K.length := by
  exact poly_top_ge5_gen polyTopFunc rfl rfl rfl rfl rfl s n c hn5

/-! `poly_top_refines` (the old combined statement whose n = 3 / n = 4 branches were
`[.ret none]` stubs claiming `b = 3` / `b = 4` with unchanged memory) has been
retired. The faithful single-entry statement is `poly_top_refines_single` in
`PolyTopAll.lean`, over `polyTopProgAll` / `polyTopFuncAll`.  `polyTopFunc` here
is only the base entry whose blocks 3 and 5 are placeholders that
`polyTopFuncAll` replaces with the wired n4 / n3 calls. -/

end Obj.C0
