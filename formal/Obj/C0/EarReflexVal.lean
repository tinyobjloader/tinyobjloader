import Obj.C0.EarScanPrologue

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-- Registers a `reflexSeg` run may overwrite besides its destination. -/
def reflexSegW : List Nat := [0, 1, 2, 3, 4, 5, 30, 31, 88, 103, 104, 105]

/-- The segment `reflexSeg ia ib ic dst` computes the `update_reflex` bit of
the corner `(i, j, l)` into `dst`. -/
theorem reflex_seg_run (s : State) (ia ib ic dst i j l p2b p2o : Nat) (P2 : Block)
    (x0 x1 y0 y1 z0 z1 wind eps : Nat)
    (hia : s.locals ia = some (.int IntTy.u32 i))
    (hib : s.locals ib = some (.int IntTy.u32 j))
    (hic : s.locals ic = some (.int IntTy.u32 l))
    (hiaW : ia ∉ reflexSegW) (hibW : ib ∉ reflexSegW) (hicW : ic ∉ reflexSegW)
    (hdstW : dst ∉ reflexSegW) (hd66 : dst ≠ 66) (hd67 : dst ≠ 67)
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps))
    (hP2 : s.mem p2b = some P2)
    (hx0 : Cell P2 (p2o + i * 16) 8 x0) (hx1 : Cell P2 (p2o + i * 16 + 8) 8 x1)
    (hy0 : Cell P2 (p2o + j * 16) 8 y0) (hy1 : Cell P2 (p2o + j * 16 + 8) 8 y1)
    (hz0 : Cell P2 (p2o + l * 16) 8 z0) (hz1 : Cell P2 (p2o + l * 16 + 8) 8 z1) :
    ∃ sF, RunsCall earMemLoopProg s (reflexSeg ia ib ic dst) .normal sF ∧
      sF.locals dst = some (.int IntTy.u32
        (reflexBitOf wind eps (orient2d x0 x1 y0 y1 z0 z1))) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ∉ reflexSegW → r ≠ dst → sF.locals r = s.locals r) := by
  simp only [reflexSegW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hiaW hibW hicW hdstW
  obtain ⟨ia0, ia1, ia2, ia3, ia4, ia5, ia30, ia31, ia88, ia103, ia104, ia105⟩ := hiaW
  obtain ⟨ib0, ib1, ib2, ib3, ib4, ib5, ib30, ib31, ib88, ib103, ib104, ib105⟩ := hibW
  obtain ⟨ic0, ic1, ic2, ic3, ic4, ic5, ic30, ic31, ic88, ic103, ic104, ic105⟩ := hicW
  obtain ⟨dd0, dd1, dd2, dd3, dd4, dd5, dd30, dd31, dd88, dd103, dd104, dd105⟩ := hdstW
  obtain ⟨sA, hrA, hA0, hA1, hA81, hAm, hAr, hAf⟩ :=
    p2Load_runs (p := earMemLoopProg) s p2b p2o ia i 0 1 x0 x1 P2 h81 hia hP2 hx0 hx1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAP2 : sA.mem p2b = some P2 := by rw [hAm]; exact hP2
  obtain ⟨sB, hrB, hB2, hB3, hB81, hBm, hBr, hBf⟩ :=
    p2Load_runs (p := earMemLoopProg) sA p2b p2o ib j 2 3 y0 y1 P2 hA81
      (by rw [hAf ib ib30 ib31 ib0 ib1]; exact hib) hAP2 hy0 hy1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBP2 : sB.mem p2b = some P2 := by rw [hBm]; exact hAP2
  obtain ⟨sC, hrC, hC4, hC5, hC81, hCm, hCr, hCf⟩ :=
    p2Load_runs (p := earMemLoopProg) sB p2b p2o ic l 4 5 z0 z1 P2 hB81
      (by rw [hBf ic ic30 ic31 ic2 ic3, hAf ic ic30 ic31 ic0 ic1]; exact hic) hBP2 hz0 hz1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC0 : sC.locals 0 = some (.f64 x0) := by
    rw [hCf 0 (by decide) (by decide) (by decide) (by decide), hBf 0 (by decide) (by decide) (by decide) (by decide)]
    exact hA0
  have hC1 : sC.locals 1 = some (.f64 x1) := by
    rw [hCf 1 (by decide) (by decide) (by decide) (by decide), hBf 1 (by decide) (by decide) (by decide) (by decide)]
    exact hA1
  have hC2 : sC.locals 2 = some (.f64 y0) := by
    rw [hCf 2 (by decide) (by decide) (by decide) (by decide)]; exact hB2
  have hC3 : sC.locals 3 = some (.f64 y1) := by
    rw [hCf 3 (by decide) (by decide) (by decide) (by decide)]; exact hB3
  obtain ⟨sO, hcall, hOraw, hOm, hOr, hOf⟩ :=
    ear_orient2d_call 88 sC x0 x1 y0 y1 z0 z1 hC0 hC1 hC2 hC3 hC4 hC5
  -- frame from `s` to `sO`
  have hfr : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 30 → r ≠ 31 → r ≠ 88 →
      sO.locals r = s.locals r := by
    intro r r0 r1 r2 r3 r4 r5 r30 r31 r88
    rw [hOf r r88, hCf r r30 r31 r4 r5, hBf r r30 r31 r2 r3, hAf r r30 r31 r0 r1]
  have h66O : sO.locals 66 = some (.f64 wind) := by
    rw [hfr 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66
  have h67O : sO.locals 67 = some (.f64 eps) := by
    rw [hfr 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67
  let raw := orient2d x0 x1 y0 y1 z0 z1
  let m1 : State := { sO with locals := sO.locals.upd 103 (.f64 (fmulBits wind raw)) }
  have hmul : StepCall earMemLoopProg sO (.fbin 103 .mul .f64 66 88) .normal m1 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 raw) h66O hOraw
    simp [Memory.evalFBin, fmulBits]
  let m2 : State := { m1 with locals := (m1.locals.upd 104
    (.f64 (Memory.f64Bits (Float.neg (Memory.f64Of eps))))) }
  have hneg : StepCall earMemLoopProg m1 (Instr.fun 104 .neg .f64 67) .normal m2 := by
    apply StepCall.lift
    apply StepF.fun (va := .f64 eps)
    · simpa [m1, Locals.upd] using h67O
    · simp [Memory.evalFUn]
  let m3 : State := { m2 with locals := (m2.locals.upd 105
    (Memory.boolVal (Float.lt (Memory.f64Of (fmulBits wind raw))
      (Memory.f64Of (Memory.f64Bits (Float.neg (Memory.f64Of eps))))))) }
  have hlt : StepCall earMemLoopProg m2 (.fbin 105 .lt .f64 103 104) .normal m3 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (fmulBits wind raw))
      (vb := .f64 (Memory.f64Bits (Float.neg (Memory.f64Of eps))))
    · simp [m2, m1, Locals.upd]
    · simp [m2, Locals.upd]
    · simp [Memory.evalFBin, Memory.fcmp]
  let m4 : State := { m3 with locals := (m3.locals.upd dst
    (.int IntTy.u32 (reflexBitOf wind eps raw))) }
  have hcast : StepCall earMemLoopProg m3 (.cast dst IntTy.u32 105) .normal m4 := by
    apply StepCall.lift
    apply StepF.cast (va := Memory.boolVal (Float.lt (Memory.f64Of (fmulBits wind raw))
      (Memory.f64Of (Memory.f64Bits (Float.neg (Memory.f64Of eps))))))
    · simp [m3, Locals.upd]
    · by_cases hb : Float.lt (Memory.f64Of (fmulBits wind raw))
          (Memory.f64Of (Memory.f64Bits (Float.neg (Memory.f64Of eps)))) = true
      · simp [Memory.evalCast, Memory.boolVal, hb, reflexBitOf, fgt', IntTy.wrap, IntTy.u32] <;> decide
      · simp [Memory.evalCast, Memory.boolVal, hb, reflexBitOf, fgt', IntTy.wrap, IntTy.u32]
  have hseg : reflexSeg ia ib ic dst =
      [.index 30 81 ia 16, .load 0 (.f64) 30, .field 31 30 8, .load 1 (.f64) 31] ++
      ([.index 30 81 ib 16, .load 2 (.f64) 30, .field 31 30 8, .load 3 (.f64) 31] ++
      ([.index 30 81 ic 16, .load 4 (.f64) 30, .field 31 30 8, .load 5 (.f64) 31] ++
      [.call (some 88) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
       .fbin 103 .mul .f64 66 88, Instr.fun 104 .neg .f64 67,
       .fbin 105 .lt .f64 103 104, .cast dst IntTy.u32 105])) := rfl
  refine ⟨m4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseg]
    exact RunsCall.append_normal hrA (RunsCall.append_normal hrB
      (RunsCall.append_normal hrC
        (RunsCall.step hcall (RunsCall.step hmul (RunsCall.step hneg
          (RunsCall.step hlt (RunsCall.step hcast RunsCall.nil)))))))
  · simp [m4, Locals.upd] <;> rfl
  · simp [m4, m3, m2, m1, hOm, hCm, hBm, hAm]
  · simp [m4, m3, m2, m1, hOr, hCr, hBr, hAr]
  · intro r hrW hrd
    simp only [reflexSegW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrW
    obtain ⟨r0, r1, r2, r3, r4, r5, r30, r31, r88, r103, r104, r105⟩ := hrW
    simp [m4, m3, m2, m1, Locals.upd, hrd, r103, r104, r105]
    exact hfr r r0 r1 r2 r3 r4 r5 r30 r31 r88

theorem load_u32_cell' (m : Mem) (blk o v : Nat) (R : Block)
    (hm : m blk = some R) (hc : Cell R o 4 v) :
    Memory.load m (.int IntTy.u32) (.ptr blk o) = .ok (.int IntTy.u32 v) := by
  have hrb : readBytes m blk o IntTy.u32.bytes = .ok (encodeLE IntTy.u32.bytes v) :=
    readBytes_cell m blk o IntTy.u32.bytes v R hm hc
  rw [Memory.load, hrb]
  simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
  simpa [IntTy.u32, IntTy.bytes] using hc.2.2

/-- `index tmp base ireg 4; load dst u32 tmp` reading a `u32` ring cell. -/
theorem idxLoad_u32_runs (s : State) (basr ireg tmp dst blk off i v : Nat) (R : Block)
    (hb : s.locals basr = some (.ptr blk off))
    (hi : s.locals ireg = some (.int IntTy.u32 i))
    (hm : s.mem blk = some R)
    (hc : Cell R (off + i * 4) 4 v) (hdt : dst ≠ tmp) :
    ∃ sF, RunsCall earMemLoopProg s [.index tmp basr ireg 4, .load dst (.int IntTy.u32) tmp]
        .normal sF ∧
      sF.locals dst = some (.int IntTy.u32 v) ∧ sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ tmp → r ≠ dst → sF.locals r = s.locals r) := by
  have hptr : Memory.ptrAddN s.mem (.ptr blk off) (i * 4) = .ok (.ptr blk (off + i * 4)) :=
    ptrAddN_eq s.mem blk off R (i * 4) hm (by have := hc.1; omega)
  let b1 : State := { s with locals := s.locals.upd tmp (.ptr blk (off + i * 4)) }
  have hix : StepCall earMemLoopProg s (.index tmp basr ireg 4) .normal b1 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr blk off) (t := IntTy.u32) (n := i)
      (p' := .ptr blk (off + i * 4))
    · exact hb
    · exact hi
    · exact hptr
  have hl : Memory.load b1.mem (.int IntTy.u32) (.ptr blk (off + i * 4)) =
      .ok (.int IntTy.u32 v) := load_u32_cell' b1.mem blk _ v R hm hc
  let b2 : State := { b1 with locals := b1.locals.upd dst (.int IntTy.u32 v) }
  have hld : StepCall earMemLoopProg b1 (.load dst (.int IntTy.u32) tmp) .normal b2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr blk (off + i * 4)) (v := .int IntTy.u32 v)
    · simp [b1, Locals.upd]
    · exact hl
  refine ⟨b2, RunsCall.step hix (RunsCall.step hld RunsCall.nil), ?_, ?_, ?_, ?_⟩
  · simp [b2, Locals.upd]
  · simp [b2, b1]
  · simp [b2, b1]
  · intro r h1 h2
    simp [b2, b1, Locals.upd, h1, h2]

/-- Registers block 8 may overwrite (pointers 0-3 are restored). -/
def reflexW : List Nat :=
  [0, 1, 2, 3, 4, 5, 30, 31, 82, 83, 84, 85, 88, 93, 94, 101, 102, 103, 104, 105, 107]

/-- Executed block 8: recompute both `update_reflex` bits from the updated ring
and write them into the reflex array. -/
theorem ear_mem_reflex_step
    (s : State) (ob oo kb ko nb no pb po rb ro p2b p2o prev b c pp : Nat)
    (NF PF P2 R R1 : Block) (wind eps vp vn oldp oldn : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h22 : s.locals 22 = some (.int IntTy.u32 b))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hNF : s.mem nb = some NF) (hcc : Cell NF (no + b * 4) 4 c)
    (hPF : s.mem pb = some PF) (hcpp : Cell PF (po + prev * 4) 4 pp)
    (hP2 : s.mem p2b = some P2)
    (n : Nat) (hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length)
    (hppn : pp < n) (hprevn : prev < n) (hbn : b < n) (hcn : c < n)
    (hvp : vp = reflexBitOf wind eps (earRaw P2 p2o pp prev b))
    (hvn : vn = reflexBitOf wind eps (earRaw P2 p2o prev b c))
    (hR : s.mem rb = some R)
    (hcellp : Cell R (ro + (prev >>> 3)) 1 oldp)
    (hR1 : R1 = splice R (ro + (prev >>> 3)) (encodeLE 1
      (if vp = 0 then clearNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32)
       else setNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32))))
    (hcelln : Cell R1 (ro + (b >>> 3)) 1 oldn)
    (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 8) (.jump 9) sF ∧
      sF.mem rb = some (splice R1 (ro + (b >>> 3)) (encodeLE 1
        (if vn = 0 then clearNew oldn ((1 <<< (b &&& 7)) % 2 ^ 32)
         else setNew oldn ((1 <<< (b &&& 7)) % 2 ^ 32)))) ∧
      sF.locals 0 = s.locals 0 ∧ sF.locals 1 = s.locals 1 ∧
      sF.locals 2 = s.locals 2 ∧ sF.locals 3 = s.locals 3 ∧
      (∀ r, r ∉ reflexW → sF.locals r = s.locals r) ∧ sF.ro = s.ro ∧
      (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  have hcellP2x : ∀ q, q < n → Cell P2 (p2o + q * 16) 8 (pf64d P2 p2o (q * 16)) :=
    fun q hq => cell_pf64d P2 p2o (q * 16) (by have := hp2idx q hq; omega)
  have hcellP2y : ∀ q, q < n → Cell P2 (p2o + q * 16 + 8) 8 (pf64d P2 p2o (q * 16 + 8)) :=
    fun q hq => by
      simpa [Nat.add_assoc] using cell_pf64d P2 p2o (q * 16 + 8) (by have := hp2idx q hq; omega)
  let a1 : State := { s with locals := s.locals.upd 82 (.ptr ob oo) }
  have hm82 : StepCall earMemLoopProg s (.mov 82 0) .normal a1 := StepCall.lift (StepF.mov h0)
  let a2 : State := { a1 with locals := a1.locals.upd 83 (.ptr kb ko) }
  have hm83 : StepCall earMemLoopProg a1 (.mov 83 1) .normal a2 :=
    StepCall.lift (StepF.mov (by simpa [a1, Locals.upd] using h1))
  let a3 : State := { a2 with locals := a2.locals.upd 84 (.ptr nb no) }
  have hm84 : StepCall earMemLoopProg a2 (.mov 84 2) .normal a3 :=
    StepCall.lift (StepF.mov (by simpa [a2, a1, Locals.upd] using h2))
  let a4 : State := { a3 with locals := a3.locals.upd 85 (.ptr pb po) }
  have hm85 : StepCall earMemLoopProg a3 (.mov 85 3) .normal a4 :=
    StepCall.lift (StepF.mov (by simpa [a3, a2, a1, Locals.upd] using h3))
  have ha4 : ∀ r, r ≠ 82 → r ≠ 83 → r ≠ 84 → r ≠ 85 → a4.locals r = s.locals r := by
    intro r r82 r83 r84 r85
    simp [a4, a3, a2, a1, Locals.upd, r82, r83, r84, r85]
  have ha4m : a4.mem = s.mem := rfl
  have ha4r : a4.ro = s.ro := rfl
  have ha84 : a4.locals 84 = some (.ptr nb no) := by simp [a4, a3, Locals.upd]
  have ha82 : a4.locals 82 = some (.ptr ob oo) := by simp [a4, a3, a2, a1, Locals.upd]
  have ha83 : a4.locals 83 = some (.ptr kb ko) := by simp [a4, a3, a2, a1, Locals.upd]
  have ha85 : a4.locals 85 = some (.ptr pb po) := by simp [a4, Locals.upd]
  obtain ⟨b1, hrL1, hL1, hL1m, hL1r, hL1f⟩ :=
    idxLoad_u32_runs a4 3 20 101 102 pb po prev pp PF
      (by rw [ha4 3 (by decide) (by decide) (by decide) (by decide)]; exact h3)
      (by rw [ha4 20 (by decide) (by decide) (by decide) (by decide)]; exact h20)
      (by rw [ha4m]; exact hPF) hcpp (by decide)
  obtain ⟨b2, hrS1, hS1, hS1m, hS1r, hS1f⟩ :=
    reflex_seg_run b1 102 20 22 93 pp prev b p2b p2o P2
      (pf64d P2 p2o (pp * 16)) (pf64d P2 p2o (pp * 16 + 8))
      (pf64d P2 p2o (prev * 16)) (pf64d P2 p2o (prev * 16 + 8))
      (pf64d P2 p2o (b * 16)) (pf64d P2 p2o (b * 16 + 8)) wind eps hL1
      (by rw [hL1f 20 (by decide) (by decide), ha4 20 (by decide) (by decide) (by decide) (by decide)]; exact h20)
      (by rw [hL1f 22 (by decide) (by decide), ha4 22 (by decide) (by decide) (by decide) (by decide)]; exact h22)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hL1f 81 (by decide) (by decide), ha4 81 (by decide) (by decide) (by decide) (by decide)]; exact h81)
      (by rw [hL1f 66 (by decide) (by decide), ha4 66 (by decide) (by decide) (by decide) (by decide)]; exact h66)
      (by rw [hL1f 67 (by decide) (by decide), ha4 67 (by decide) (by decide) (by decide) (by decide)]; exact h67)
      (by rw [hL1m, ha4m]; exact hP2)
      (hcellP2x pp hppn) (hcellP2y pp hppn) (hcellP2x prev hprevn) (hcellP2y prev hprevn) (hcellP2x b hbn) (hcellP2y b hbn)
  obtain ⟨b3, hrL2, hL2, hL2m, hL2r, hL2f⟩ :=
    idxLoad_u32_runs b2 84 22 101 107 nb no b c NF
      (by rw [hS1f 84 (by decide) (by decide), hL1f 84 (by decide) (by decide)]; exact ha84)
      (by rw [hS1f 22 (by decide) (by decide), hL1f 22 (by decide) (by decide),
            ha4 22 (by decide) (by decide) (by decide) (by decide)]; exact h22)
      (by rw [hS1m, hL1m, ha4m]; exact hNF) hcc (by decide)
  obtain ⟨b4, hrS2, hS2, hS2m, hS2r, hS2f⟩ :=
    reflex_seg_run b3 20 22 107 94 prev b c p2b p2o P2
      (pf64d P2 p2o (prev * 16)) (pf64d P2 p2o (prev * 16 + 8))
      (pf64d P2 p2o (b * 16)) (pf64d P2 p2o (b * 16 + 8))
      (pf64d P2 p2o (c * 16)) (pf64d P2 p2o (c * 16 + 8)) wind eps
      (by rw [hL2f 20 (by decide) (by decide), hS1f 20 (by decide) (by decide),
            hL1f 20 (by decide) (by decide), ha4 20 (by decide) (by decide) (by decide) (by decide)]; exact h20)
      (by rw [hL2f 22 (by decide) (by decide), hS1f 22 (by decide) (by decide),
            hL1f 22 (by decide) (by decide), ha4 22 (by decide) (by decide) (by decide) (by decide)]; exact h22)
      hL2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hL2f 81 (by decide) (by decide), hS1f 81 (by decide) (by decide),
            hL1f 81 (by decide) (by decide), ha4 81 (by decide) (by decide) (by decide) (by decide)]; exact h81)
      (by rw [hL2f 66 (by decide) (by decide), hS1f 66 (by decide) (by decide),
            hL1f 66 (by decide) (by decide), ha4 66 (by decide) (by decide) (by decide) (by decide)]; exact h66)
      (by rw [hL2f 67 (by decide) (by decide), hS1f 67 (by decide) (by decide),
            hL1f 67 (by decide) (by decide), ha4 67 (by decide) (by decide) (by decide) (by decide)]; exact h67)
      (by rw [hL2m, hS1m, hL1m, ha4m]; exact hP2)
      (hcellP2x prev hprevn) (hcellP2y prev hprevn) (hcellP2x b hbn) (hcellP2y b hbn) (hcellP2x c hcn) (hcellP2y c hcn)
  have hs82 : b4.locals 82 = some (.ptr ob oo) := by
    rw [hS2f 82 (by decide) (by decide), hL2f 82 (by decide) (by decide),
      hS1f 82 (by decide) (by decide), hL1f 82 (by decide) (by decide)]; exact ha82
  have hs83 : b4.locals 83 = some (.ptr kb ko) := by
    rw [hS2f 83 (by decide) (by decide), hL2f 83 (by decide) (by decide),
      hS1f 83 (by decide) (by decide), hL1f 83 (by decide) (by decide)]; exact ha83
  have hs84 : b4.locals 84 = some (.ptr nb no) := by
    rw [hS2f 84 (by decide) (by decide), hL2f 84 (by decide) (by decide),
      hS1f 84 (by decide) (by decide), hL1f 84 (by decide) (by decide)]; exact ha84
  have hs85 : b4.locals 85 = some (.ptr pb po) := by
    rw [hS2f 85 (by decide) (by decide), hL2f 85 (by decide) (by decide),
      hS1f 85 (by decide) (by decide), hL1f 85 (by decide) (by decide)]; exact ha85
  let c1 : State := { b4 with locals := b4.locals.upd 0 (.ptr ob oo) }
  have hr0 : StepCall earMemLoopProg b4 (.mov 0 82) .normal c1 := StepCall.lift (StepF.mov hs82)
  let c2 : State := { c1 with locals := c1.locals.upd 1 (.ptr kb ko) }
  have hr1 : StepCall earMemLoopProg c1 (.mov 1 83) .normal c2 :=
    StepCall.lift (StepF.mov (by simpa [c1, Locals.upd] using hs83))
  let c3 : State := { c2 with locals := c2.locals.upd 2 (.ptr nb no) }
  have hr2 : StepCall earMemLoopProg c2 (.mov 2 84) .normal c3 :=
    StepCall.lift (StepF.mov (by simpa [c2, c1, Locals.upd] using hs84))
  let c4 : State := { c3 with locals := c3.locals.upd 3 (.ptr pb po) }
  have hr3 : StepCall earMemLoopProg c3 (.mov 3 85) .normal c4 :=
    StepCall.lift (StepF.mov (by simpa [c3, c2, c1, Locals.upd] using hs85))
  have hfr : ∀ r, r ∉ reflexW → b4.locals r = s.locals r := by
    intro r hr
    simp only [reflexW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨r0, r1, r2, r3, r4, r5, r30, r31, r82, r83, r84, r85, r88, r93, r94, r101, r102,
      r103, r104, r105, r107⟩ := hr
    rw [hS2f r (by simp [reflexSegW]; omega) r94, hL2f r r101 r107,
      hS1f r (by simp [reflexSegW]; omega) r93, hL1f r r101 r102,
      ha4 r r82 r83 r84 r85]
  have hmb : b4.mem = s.mem := by rw [hS2m, hL2m, hS1m, hL1m, ha4m]
  have hrob : b4.ro = s.ro := by rw [hS2r, hL2r, hS1r, hL1r, ha4r]
  have hv93 : b4.locals 93 = some (.int IntTy.u32 vp) := by
    rw [hS2f 93 (by decide) (by decide), hL2f 93 (by decide) (by decide), hS1, hvp]
    simp [earRaw]
  have hv94 : b4.locals 94 = some (.int IntTy.u32 vn) := by
    rw [hS2, hvn]
    simp [earRaw]
  have h89c : c4.locals 89 = some (.ptr rb ro) := by
    have : b4.locals 89 = s.locals 89 := hfr 89 (by decide)
    simp [c4, c3, c2, c1, Locals.upd, this, h89]
  have h20c : c4.locals 20 = some (.int IntTy.u32 prev) := by
    have : b4.locals 20 = s.locals 20 := hfr 20 (by decide)
    simp [c4, c3, c2, c1, Locals.upd, this, h20]
  have h22c : c4.locals 22 = some (.int IntTy.u32 b) := by
    have : b4.locals 22 = s.locals 22 := hfr 22 (by decide)
    simp [c4, c3, c2, c1, Locals.upd, this, h22]
  have h93c : c4.locals 93 = some (.int IntTy.u32 vp) := by
    simp [c4, c3, c2, c1, Locals.upd, hv93]
  have h94c : c4.locals 94 = some (.int IntTy.u32 vn) := by
    simp [c4, c3, c2, c1, Locals.upd, hv94]
  have hc4m : c4.mem = s.mem := hmb
  have hc4r : c4.ro = s.ro := hrob
  have hRc : c4.mem rb = some R := by rw [hc4m]; exact hR
  have hroc : c4.ro = false := by rw [hc4r]; exact hro
  obtain ⟨sT, hrT, hmemT, hlocT, hroT, hothT⟩ :=
    ear_mem_reflex_tail c4 rb ro prev b vp vn oldp oldn R R1 h89c h20c h22c h93c h94c hRc
      hcellp hR1 hcelln hroc
  have hblock : earMemLoopFunc.block 8 =
      [.mov 82 0, .mov 83 1, .mov 84 2, .mov 85 3] ++
      ([.index 101 3 20 4, .load 102 (.int IntTy.u32) 101] ++
      (reflexSeg 102 20 22 93 ++
      ([.index 101 84 22 4, .load 107 (.int IntTy.u32) 101] ++
      (reflexSeg 20 22 107 94 ++
      ([.mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85] ++ reflexTail))))) := by
    rw [earMemLoopFunc_block8, reflexBlock]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hrun : RunsCall earMemLoopProg s (earMemLoopFunc.block 8) (.jump 9) sT := by
    rw [hblock]
    exact RunsCall.append_normal
      (RunsCall.step hm82 (RunsCall.step hm83 (RunsCall.step hm84
        (RunsCall.step hm85 RunsCall.nil))))
      (RunsCall.append_normal hrL1 (RunsCall.append_normal hrS1
        (RunsCall.append_normal hrL2 (RunsCall.append_normal hrS2
          (RunsCall.append_normal
            (RunsCall.step hr0 (RunsCall.step hr1 (RunsCall.step hr2
              (RunsCall.step hr3 RunsCall.nil))))
            hrT)))))
  refine ⟨sT, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmemT
  · rw [hlocT]; simp [c4, c3, c2, c1, Locals.upd, h0]
  · rw [hlocT]; simp [c4, c3, c2, c1, Locals.upd, h1]
  · rw [hlocT]; simp [c4, c3, c2, c1, Locals.upd, h2]
  · rw [hlocT]; simp [c4, c3, c2, c1, Locals.upd, h3]
  · intro r hr
    have hr' := hr
    simp only [reflexW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨r0, r1, r2, r3, _⟩ := hr'
    rw [hlocT]
    simp [c4, c3, c2, c1, Locals.upd, r0, r1, r2, r3]
    exact hfr r hr
  · rw [hroT, hc4r]
  · intro x hx
    rw [hothT x hx, hc4m]

/-- Block 9: advance `(prev, cur, next)` after a clip (loads from the updated rings). -/
theorem ear_mem_advance_step
    (s : State) (nb no pb po prev b c : Nat) (NF PF : Block)
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h22 : s.locals 22 = some (.int IntTy.u32 b))
    (hNF : s.mem nb = some NF) (hcc : Cell NF (no + b * 4) 4 c)
    (hPF : s.mem pb = some PF) (hcpb : Cell PF (po + b * 4) 4 prev) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 9) (.jump 0) sF ∧
      sF.locals 21 = some (.int IntTy.u32 b) ∧ sF.locals 15 = some (.int IntTy.u32 b) ∧
      sF.locals 20 = some (.int IntTy.u32 prev) ∧ sF.locals 22 = some (.int IntTy.u32 c) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 15 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 30 → r ≠ 31 →
        sF.locals r = s.locals r) := by
  let a1 : State := { s with locals := s.locals.upd 21 (.int IntTy.u32 b) }
  have hm1 : StepCall earMemLoopProg s (.mov 21 22) .normal a1 := StepCall.lift (StepF.mov h22)
  let a2 : State := { a1 with locals := a1.locals.upd 15 (.int IntTy.u32 b) }
  have hm2 : StepCall earMemLoopProg a1 (.mov 15 22) .normal a2 :=
    StepCall.lift (StepF.mov (by simpa [a1, Locals.upd] using h22))
  obtain ⟨a3, hrL1, hL1, hL1m, hL1r, hL1f⟩ :=
    idxLoad_u32_runs a2 3 21 31 20 pb po b prev PF
      (by simpa [a2, a1, Locals.upd] using h3) (by simp [a2, a1, Locals.upd])
      (by simpa [a2, a1] using hPF) hcpb (by decide)
  obtain ⟨a4, hrL2, hL2, hL2m, hL2r, hL2f⟩ :=
    idxLoad_u32_runs a3 2 21 30 22 nb no b c NF
      (by rw [hL1f 2 (by decide) (by decide)]; simpa [a2, a1, Locals.upd] using h2)
      (by rw [hL1f 21 (by decide) (by decide)]; simp [a2, a1, Locals.upd])
      (by rw [hL1m]; simpa [a2, a1] using hNF) hcc (by decide)
  have hj : StepCall earMemLoopProg a4 (.jump 0) (.jump 0) a4 :=
    StepCall.lift (StepF.jump (target := 0))
  refine ⟨a4, ?_, ?_, ?_, ?_, hL2, ?_, ?_, ?_⟩
  · rw [earMemLoopFunc_block9, advanceBlock]
    exact RunsCall.step hm1 (RunsCall.step hm2
      (RunsCall.append_normal hrL1 (RunsCall.append_normal hrL2
        (RunsCall.stop (rest := []) hj (by simp)))))
  · rw [hL2f 21 (by decide) (by decide), hL1f 21 (by decide) (by decide)]
    simp [a2, a1, Locals.upd]
  · rw [hL2f 15 (by decide) (by decide), hL1f 15 (by decide) (by decide)]
    simp [a2, Locals.upd]
  · rw [hL2f 20 (by decide) (by decide)]; exact hL1
  · rw [hL2m, hL1m]
  · rw [hL2r, hL1r]
  · intro r r15 r20 r21 r22 r30 r31
    rw [hL2f r r30 r22, hL1f r r31 r20]
    simp [a2, a1, Locals.upd, r15, r21]

end Obj.C0
