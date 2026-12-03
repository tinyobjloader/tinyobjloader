import Obj.C0.EarGeom
import Obj.C0.Orient2d
import Obj.C0.EarFlatDecision
import Obj.C0.SpliceLen
import Obj.C0.EarOneIter
import Obj.C0.EarFinish
import Obj.C0.EarSetReflex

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

/-- Scan arguments and the `blockedScanFunc` call used by block 6. -/
def scanPrologue : List Instr :=
  [.mov 10 84, .mov 11 89, .mov 13 20, .mov 14 81, .mov 8 66, .mov 9 96,
   .const 6 (.int IntTy.u32 0), .const 7 (.int IntTy.u32 0),
   .index 12 84 22 4, .load 12 (.int IntTy.u32) 12,
   .index 30 81 20 16, .load 0 (.f64) 30, .field 31 30 8, .load 1 (.f64) 31,
   .index 30 81 21 16, .load 2 (.f64) 30, .field 31 30 8, .load 3 (.f64) 31,
   .index 30 81 22 16, .load 4 (.f64) 30, .field 31 30 8, .load 5 (.f64) 31]

/-- `fid_blockedScan` in the canonical layout `earMemLoopProg ++ #[pointInTriFunc, blockedScanFunc]`. -/
def fid_setReflexCanon : Nat := earOneIterProg.size + 4

def fid_blockedScanCanon : Nat := earOneIterProg.size + 7

def fid_epsScale : Nat := earOneIterProg.size + 5

def scanBlock6 : List Instr :=
  [.mov 90 12, .mov 91 13, .mov 92 14] ++
  scanPrologue ++
    [.call (some 16) fid_blockedScanCanon
       #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
     .cast 68 IntTy.i32 16,
     .mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
     .mov 12 90, .mov 13 91, .mov 14 92, .jump 1]

/-- Entry version of the scan block: same as block 6 but jumps back to 0. -/
def scanBlock7 : List Instr :=
  [.mov 90 12, .mov 91 13, .mov 92 14] ++
  scanPrologue ++
    [.call (some 16) fid_blockedScanCanon
       #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
     .cast 68 IntTy.i32 16,
     .mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
     .mov 12 90, .mov 13 91, .mov 14 92, .jump 0]

/-- Self-contained executed scan block: saves locals 0-3 itself and then runs
the full scan (`scanBlock6`), so it can follow the geometry block directly. -/
def scanExec : List Instr :=
  [.mov 82 0, .mov 83 1, .mov 84 2, .mov 85 3] ++ scanBlock6

/-- Scan gate: local 89 is either the dummy zero (legacy top, skip the scan) or
the reflex pointer (scan-enabled top, run the scan block). -/
def scanGate : List Instr := [.branch 89 7 1]

def fid_memIter : Nat := prog.size + 2

theorem fid_memIter_correct :
    earOneIterProg.getFunc fid_memIter = some earOneIterFunc := by
  simp [earOneIterProg, earClipStepProg, fid_memIter, Prog.getFunc]


def fid_earOrient2d : Nat := earOneIterProg.size + 1

/-- Reflex bit of `update_reflex`: `wind * orient2d < -eps`. -/
def reflexBitOf (wind eps raw : Nat) : Nat :=
  if fgt' (Memory.f64Bits (Float.neg (Memory.f64Of eps))) (fmulBits wind raw) then 1 else 0

/-- Compute `wind * orient2d(P[ia], P[ib], P[ic]) < -eps` into `dst`. -/
def reflexSeg (ia ib ic dst : Nat) : List Instr :=
  [.index 30 81 ia 16, .load 0 (.f64) 30, .field 31 30 8, .load 1 (.f64) 31,
   .index 30 81 ib 16, .load 2 (.f64) 30, .field 31 30 8, .load 3 (.f64) 31,
   .index 30 81 ic 16, .load 4 (.f64) 30, .field 31 30 8, .load 5 (.f64) 31,
   .call (some 88) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
   .fbin 103 .mul .f64 66 88, Instr.fun 104 .neg .f64 67,
   .fbin 105 .lt .f64 103 104, .cast dst IntTy.u32 105]

/-- The two reflex writes followed by the loop-back jump. -/
def reflexTail : List Instr :=
  [.call none fid_setReflexCanon #[89, 89, 20, 93],
   .call none fid_setReflexCanon #[89, 89, 22, 94],
   .jump 9]

/-- Block 9 (scan path only): after a clip, `cur := next` and the new `prev` /
`next` are reloaded from the updated rings, as the C loop head does. -/
def advanceBlock : List Instr :=
  [.mov 21 22, .mov 15 22,
   .index 31 3 21 4, .load 20 (.int IntTy.u32) 31,
   .index 30 2 21 4, .load 22 (.int IntTy.u32) 30,
   .jump 0]

/-- Block 8: recompute both reflex values from the updated ring, then write
the reflex bits of `prev` and `next` and loop back. -/
def reflexBlock : List Instr :=
  [.mov 82 0, .mov 83 1, .mov 84 2, .mov 85 3,
   .index 101 3 20 4, .load 102 (.int IntTy.u32) 101] ++ reflexSeg 102 20 22 93 ++
  [.index 101 84 22 4, .load 107 (.int IntTy.u32) 101] ++ reflexSeg 20 22 107 94 ++
  [.mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85] ++ reflexTail

def earMemLoopFunc : Func where
  params := #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81, 89]
  entry := 0
  blocks := #[
    [.bin 30 .gt (some IntTy.u32) 62 12,
     .const 31 (.int IntTy.u32 2),
     .bin 32 .lt (some IntTy.u32) 63 31,
     .cast 50 IntTy.u32 30,
     .cast 51 IntTy.u32 32,
     .const 30 (.int IntTy.u32 1),
     .bin 31 .sub (some IntTy.u32) 30 50,
     .bin 32 .mul (some IntTy.u32) 62 31,
     .bin 33 .band (some IntTy.u32) 50 51,
     .bin 34 .add (some IntTy.u32) 63 30,
     .bin 35 .mul (some IntTy.u32) 34 33,
     .bin 36 .mul (some IntTy.u32) 63 31,
     .bin 37 .bor (some IntTy.u32) 35 36,
     .bin 39 .sub (some IntTy.u32) 30 51,
     .bin 38 .band (some IntTy.u32) 50 39,
     .mov 63 37,
     .mov 62 32,
     .mov 60 38,
     .call (some 96) fid_epsScale #[63, 67],
     .const 50 (.int IntTy.u32 3),
     .bin 51 .gt (some IntTy.u32) 12 50,
     .branch 51 5 2].toArray,
    [.call (some 96) fid_epsScale #[63, 67],
     .call (some 70) 9 #[65],
     .fbin 71 .mul .f64 66 65,
     .fbin 72 .le .f64 70 96,
     .fbin 73 .gt .f64 71 96,
     .cast 78 IntTy.i32 60,
     .bin 72 .bor (some IntTy.i32) 72 78,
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
     .const 62 (.int IntTy.u32 0),
     .const 63 (.int IntTy.u32 0),
     .branch 89 8 0].toArray,
    [.mov 21 22,
     .mov 15 22,
     .index 31 3 21 4,
     .load 20 (.int IntTy.u32) 31,
     .index 30 2 21 4,
     .load 22 (.int IntTy.u32) 30,
     .const 64 (.int IntTy.u32 1),
     .bin 62 .add (some IntTy.u32) 62 64,
     .jump 0].toArray,
    [.mov 82 0, .mov 83 1, .mov 84 2, .mov 85 3,
     .index 86 81 20 16, .load 0 (.f64) 86, .field 87 86 8, .load 1 (.f64) 87,
     .index 86 81 21 16, .load 2 (.f64) 86, .field 87 86 8, .load 3 (.f64) 87,
     .index 86 81 22 16, .load 4 (.f64) 86, .field 87 86 8, .load 5 (.f64) 87,
     .call (some 88) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
     .mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
     .mov 65 88,
     .branch 89 7 1].toArray,
    scanBlock6.toArray,
    scanExec.toArray,
    reflexBlock.toArray,
    advanceBlock.toArray
  ]

theorem earMemLoopFunc_block4 : earMemLoopFunc.block 4 =
  [Instr.mov 21 22, Instr.mov 15 22,
   .index 31 3 21 4, .load 20 (.int IntTy.u32) 31,
   .index 30 2 21 4,
   .load 22 (.int IntTy.u32) 30, .const 64 (Val.int IntTy.u32 1),
   .bin 62 BinOp.add (some IntTy.u32) 62 64, .jump 0] := rfl

theorem earMemLoopFunc_block5 : earMemLoopFunc.block 5 =
  [Instr.mov 82 0, Instr.mov 83 1, Instr.mov 84 2, Instr.mov 85 3,
   .index 86 81 20 16, .load 0 (.f64) 86, .field 87 86 8, .load 1 (.f64) 87,
   .index 86 81 21 16, .load 2 (.f64) 86, .field 87 86 8, .load 3 (.f64) 87,
   .index 86 81 22 16, .load 4 (.f64) 86, .field 87 86 8, .load 5 (.f64) 87,
   .call (some 88) fid_earOrient2d #[0, 1, 2, 3, 4, 5],
   .mov 0 82, .mov 1 83, .mov 2 84, .mov 3 85,
   .mov 65 88, .branch 89 7 1] := rfl

theorem earMemLoopFunc_block6 : earMemLoopFunc.block 6 = scanBlock6 := by
  simp [earMemLoopFunc, Func.block, scanBlock6]

theorem earMemLoopFunc_block7 : earMemLoopFunc.block 7 = scanExec := by
  simp [earMemLoopFunc, Func.block, scanExec]

/-- `eps_scaled = eps_a * (relax == 0 ? 1.0 : relax == 1 ? 1e3 : 1e12)`: relax `0` returns `eps`
unchanged (multiplication by `1.0`), relax `1`/`2` scale by `1e3`/`1e12`. -/
def epsScaleFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.const 2 (.int IntTy.u32 0), .bin 3 .eq (some IntTy.u32) 0 2, .branch 3 1 2].toArray,
    [.ret (some 1)].toArray,
    [.const 2 (.int IntTy.u32 1), .bin 3 .eq (some IntTy.u32) 0 2, .branch 3 3 4].toArray,
    [.const 5 (.f64 4652007308841189376), .fbin 6 .mul .f64 1 5, .ret (some 6)].toArray,
    [.const 5 (.f64 4786511204640096256), .fbin 6 .mul .f64 1 5, .ret (some 6)].toArray
  ]

def earMemLoopProg : Prog := earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]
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
    (hbound : p2o + i * 16 + 16 ≤ P2.length) (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earMemLoopProg s p2dPointFunc 0 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (pf64d P2 p2o (i * 16))) ∧
      sF.locals 3 = some (.f64 (pf64d P2 p2o (i * 16 + 8))) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  let p : Val := .ptr p2b (p2o + i * 16)
  let s1 : State := { s with locals := s.locals.upd 4 p }
  have hidx : StepCall earMemLoopProg s (.index 4 0 1 16) .normal s1 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr p2b p2o) (t := IntTy.u32) (n := i) (p' := p)
    · simpa [s1] using h0
    · simpa [s1] using h1
    · simp [p, Memory.ptrAddN, hP2]
      omega
  let s2 : State := { s1 with locals := s1.locals.upd 2 (.f64 (pf64d P2 p2o (i * 16))) }
  have hld2 : StepCall earMemLoopProg s1 (.load 2 (.f64) 4) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := p) (v := .f64 (pf64d P2 p2o (i * 16)))
    · simp [s2, s1, Locals.upd]
    · have hb : p2o + i * 16 + 8 ≤ P2.length := by omega
      have hb' : p2o + (i * 16 + 8) ≤ P2.length := by omega
      simp [p, Memory.load, readBytes, pf64d, hP2, hb, hb', s1]
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.ptr p2b (p2o + i * 16 + 8)) }
  have hfld : StepCall earMemLoopProg s2 (.field 5 4 8) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := p) (p' := .ptr p2b (p2o + i * 16 + 8))
    · rfl
    · simp [p, s2, s1, Memory.ptrAddN, hP2]
      omega
  let s4 : State := { s3 with locals := s3.locals.upd 3 (.f64 (pf64d P2 p2o (i * 16 + 8))) }
  have hld3 : StepCall earMemLoopProg s3 (.load 3 (.f64) 5) .normal s4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr p2b (p2o + i * 16 + 8)) (v := .f64 (pf64d P2 p2o (i * 16 + 8)))
    · simp [s4, s3, Locals.upd]
    · have hb : p2o + i * 16 + 8 + 8 ≤ P2.length := by omega
      have hb' : p2o + (i * 16 + 8) + 8 ≤ P2.length := by omega
      have hb'' : p2o + (i * 16 + 8) = p2o + i * 16 + 8 := by omega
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
  guardReset : sf.locals 62 = some (.int IntTy.u32 0)
  relaxReset : sf.locals 63 = some (.int IntTy.u32 0)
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
    Cell NF (no + cur * 4) 4 b ∧ Cell NF (no + b * 4) 4 c ∧
    NF = splice N (no + prev * 4) (encodeLE 4 b) ∧
    PF = splice P (po + b * 4) (encodeLE 4 prev)
  pres : LocalPres sf s
  roSame : sf.ro = s.ro
  memOther : ∀ b, b ≠ ob → b ≠ kb → b ≠ nb → b ≠ pb → sf.mem b = s.mem b


theorem fid_setReflexCanon_correct :
    earMemLoopProg.getFunc fid_setReflexCanon = some setReflexFunc := by
  simp [earMemLoopProg, fid_setReflexCanon, Prog.getFunc]

/-- One `setReflexFunc` call from caller registers `89` (reflex pointer),
`ireg` (index) and `vreg` (value). -/
theorem setReflex_call (s : State) (rb ro i v old : Nat) (R : Block)
    (ireg vreg : Reg)
    (h89 : s.locals 89 = some (.ptr rb ro))
    (hi : s.locals ireg = some (.int IntTy.u32 i))
    (hv : s.locals vreg = some (.int IntTy.u32 v))
    (hR : s.mem rb = some R)
    (hcell : Cell R (ro + (i >>> 3)) 1 old)
    (hro : s.ro = false) :
    ∃ mf, StepCall earMemLoopProg s
        (.call none fid_setReflexCanon #[89, 89, ireg, vreg]) .normal
        { s with mem := mf } ∧
      mf rb = some (splice R (ro + (i >>> 3)) (encodeLE 1
        (if v = 0 then clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
         else setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))) ∧
      (∀ x, x ≠ rb → mf x = s.mem x) := by
  let vs : Array Val := #[.ptr rb ro, .ptr rb ro, .int IntTy.u32 i, .int IntTy.u32 v]
  have hargs : readArgs s.locals #[89, 89, ireg, vreg] = some vs := by
    simp [vs, readArgs, h89, hi, hv]
  let frame : State := ⟨frameLocals setReflexFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr rb ro) := by
    simp [frame, vs, setReflexFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.int IntTy.u32 i) := by
    simp [frame, vs, setReflexFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.int IntTy.u32 v) := by
    simp [frame, vs, setReflexFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfR : frame.mem rb = some R := by simpa [frame] using hR
  have hfro : frame.ro = false := by simpa [frame] using hro
  obtain ⟨sF, hrun, hmem, hroF, hoth⟩ :=
    setReflex_run earMemLoopProg frame rb ro i v old R hf0 hf2 hf3 hfR hcell hfro
  refine ⟨sF.mem, ?_, ?_, ?_⟩
  · exact StepCall.callNone (p := earMemLoopProg) (f := fid_setReflexCanon)
      (args := #[89, 89, ireg, vreg]) (vs := vs) (fn := setReflexFunc) (v := none)
      (s' := sF) hargs fid_setReflexCanon_correct rfl hrun
  · simpa using hmem
  · intro x hx; simpa [frame] using hoth x hx


theorem earMemLoopFunc_block8 : earMemLoopFunc.block 8 = reflexBlock := rfl
theorem earMemLoopFunc_block9 : earMemLoopFunc.block 9 = advanceBlock := rfl

/-- Block 8: recompute the reflex bits of `prev` and `next` (values in locals
90/91), then loop back.  `R1` is the reflex block after the `prev` write. -/
theorem ear_mem_reflex_tail
    (s : State) (rb ro prev next vp vn oldp oldn : Nat) (R R1 : Block)
    (h89 : s.locals 89 = some (.ptr rb ro))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h93 : s.locals 93 = some (.int IntTy.u32 vp))
    (h94 : s.locals 94 = some (.int IntTy.u32 vn))
    (hR : s.mem rb = some R)
    (hcellp : Cell R (ro + (prev >>> 3)) 1 oldp)
    (hR1 : R1 = splice R (ro + (prev >>> 3)) (encodeLE 1
      (if vp = 0 then clearNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32)
       else setNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32))))
    (hcelln : Cell R1 (ro + (next >>> 3)) 1 oldn)
    (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s reflexTail (.jump 9) sF ∧
      sF.mem rb = some (splice R1 (ro + (next >>> 3)) (encodeLE 1
        (if vn = 0 then clearNew oldn ((1 <<< (next &&& 7)) % 2 ^ 32)
         else setNew oldn ((1 <<< (next &&& 7)) % 2 ^ 32)))) ∧
      sF.locals = s.locals ∧ sF.ro = s.ro ∧
      (∀ x, x ≠ rb → sF.mem x = s.mem x) := by
  let e1 := setReflex_call s rb ro prev vp oldp R 20 93 h89 h20 h93 hR hcellp hro
  let mf1 := Classical.choose e1
  have hspec1 := Classical.choose_spec e1
  have hcall1 : StepCall earMemLoopProg s
      (.call none fid_setReflexCanon #[89, 89, 20, 93]) .normal { s with mem := mf1 } :=
    hspec1.1
  have hoth1 := hspec1.2.2
  have hmem1 : mf1 rb = some (splice R (ro + (prev >>> 3)) (encodeLE 1
      (if vp = 0 then clearNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32)
       else setNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32)))) := hspec1.2.1
  let s1 : State := { s with mem := mf1 }
  have hs1_89 : s1.locals 89 = some (.ptr rb ro) := h89
  have hs1_20 : s1.locals 20 = some (.int IntTy.u32 prev) := h20
  have hs1_22 : s1.locals 22 = some (.int IntTy.u32 next) := h22
  have hs1_94 : s1.locals 94 = some (.int IntTy.u32 vn) := h94
  have hs1_R : s1.mem rb = some R1 := by rw [show s1.mem = mf1 from rfl, hmem1, ← hR1]
  have hs1_ro : s1.ro = false := hro
  let e2 := setReflex_call s1 rb ro next vn oldn R1 22 94 hs1_89 hs1_22 hs1_94 hs1_R hcelln hs1_ro
  let mf2 := Classical.choose e2
  have hspec2 := Classical.choose_spec e2
  have hcall2 : StepCall earMemLoopProg s1
      (.call none fid_setReflexCanon #[89, 89, 22, 94]) .normal { s1 with mem := mf2 } :=
    hspec2.1
  have hmem2 : mf2 rb = some (splice R1 (ro + (next >>> 3)) (encodeLE 1
      (if vn = 0 then clearNew oldn ((1 <<< (next &&& 7)) % 2 ^ 32)
       else setNew oldn ((1 <<< (next &&& 7)) % 2 ^ 32)))) := hspec2.2.1
  have hoth2 := hspec2.2.2
  have hj : StepCall earMemLoopProg { s1 with mem := mf2 } (.jump 9) (.jump 9)
      { s1 with mem := mf2 } := StepCall.lift (StepF.jump (target := 9))
  refine ⟨{ s with mem := mf2 }, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hcall1 (RunsCall.step hcall2
      (RunsCall.stop (rest := []) hj (by simp)))
  · simpa using hmem2
  · rfl
  · rfl
  · intro x hx
    show mf2 x = s.mem x
    have h2x : mf2 x = mf1 x := hoth2 x hx
    exact h2x.trans (hoth1 x hx)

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
    (v : Val) (b : Bool) (h89 : s.locals 89 = some v)
    (htruthy : Memory.truthy v = .ok b)
    (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 3) (.jump (if b then 8 else 0)) sF ∧
      EarIterResult s sF ob oo kb ko nb no pb po O K N P rem k prev cur next d := by
  -- call earOneIterFunc through a frame
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr nb no, .ptr pb po,
    .int IntTy.u32 rem, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 prev, .int IntTy.u32 cur, .int IntTy.u32 next]
  have hf0 : earOneIterProg.getFunc fid_memIter = some earOneIterFunc := by
    simp [earOneIterProg, earClipStepProg, Prog.getFunc, fid_memIter]
  have hf : earMemLoopProg.getFunc fid_memIter = some earOneIterFunc := by
    exact getFunc_weaken_append (p := earOneIterProg) (q := #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) hf0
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
    change BlockRunsCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) frame earOneIterFunc 0 (.ret none) sB
    exact blockRunsCall_weaken_append (p := earOneIterProg) (q := #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) hBody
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
  let u4 := { u3 with locals := u3.locals.upd 62 (.int IntTy.u32 0) }
  have hc62 : StepCall earMemLoopProg u3 (.const 62 (.int IntTy.u32 0)) .normal u4 :=
    StepCall.lift StepF.const
  let u4' := { u4 with locals := u4.locals.upd 63 (.int IntTy.u32 0) }
  have hc63 : StepCall earMemLoopProg u4 (.const 63 (.int IntTy.u32 0)) .normal u4' :=
    StepCall.lift StepF.const
  have h89u3 : u4'.locals 89 = some v := by
    simp [u4', u4, u3, u2, u1, Locals.upd]
    exact h89
  have hjB : StepCall earMemLoopProg u4' (.branch 89 8 0) (.jump (if b then 8 else 0)) u4' :=
    StepCall.lift (StepF.branch (v := v) (b := b) h89u3 htruthy)
  refine ⟨u4', ?_, ?_⟩
  · exact RunsCall.step hcall (RunsCall.step hc32
      (RunsCall.step hsub (RunsCall.step hc62 (RunsCall.step hc63 (RunsCall.stop (rest := []) hjB (by simp))))))
  · refine ⟨by simp [u4', u4, u3, Locals.upd], by simp [u4', u4, u3, Locals.upd], by simp [u4', u4, u3, Locals.upd], Nat.sub_lt (by omega) (by decide), ?_, ?_, ?_, ?_⟩
    · exact ⟨_, _, by simpa [earOFoldStep, u3, u2, u1] using hOf,
        by simpa [u4', u4, u3, u2, u1] using hKf,
        by simpa [u4', u4, u3, u2, u1] using hNf,
        by simpa [u4', u4, u3, u2, u1] using hPf,
        by rw [show u4'.mem ob = sB.mem ob by rfl, hOf]
           apply splice3_length <;> simp [encodeLE_length, hb0, hb1, hb2],
        by rw [show u4'.mem kb = sB.mem kb by rfl, hKf]
           simpa [encodeLE_length] using splice_length K ko (encodeLE 4 (emitKN k)) hbk,
        by rw [show u4'.mem nb = sB.mem nb by rfl, hNf]
           simpa [encodeLE_length] using splice_length N (no + prev * 4) (encodeLE 4 next) hnidx,
        by rw [show u4'.mem pb = sB.mem pb by rfl, hPf]
           simpa [encodeLE_length] using splice_length P (po + next * 4) (encodeLE 4 prev) hpidx,
        by
          have hcell : Cell (splice K ko (encodeLE 4 (emitKN k))) ko 4 (emitKN k) := by
            refine ⟨?_, ?_, hk1lt⟩
            · rw [splice_length _ _ _ hbk]; exact hbk
            · simpa [encodeLE_length] using splice_inside K ko (encodeLE 4 (emitKN k)) hbk
          have hrb : readBytes u4'.mem kb ko IntTy.u32.bytes =
              .ok (encodeLE IntTy.u32.bytes (emitKN k)) := by
            simpa [u4', u4, u3, u2, u1] using readBytes_cell u1.mem kb ko IntTy.u32.bytes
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
          · simpa [encodeLE_length] using hposB, rfl, rfl⟩
    · exact ⟨by
        intro r h12' h32' h62' h63'
        simp [u4', u4, u3, u2, u1, Locals.upd, h12', h32', h62', h63']⟩
    · rfl
    · intro b hbo hbk hbn hbp
      simpa [u4', u4, u3, u2, u1] using hOther b hbo hbk hbn hbp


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
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc_params, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hmemB⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hBody'' : BlockRunsCall earMemLoopProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB := by
    change BlockRunsCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB
    exact blockRunsCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) hBody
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





/-! The no-clip body (label 4): advance `cur` to `next` and increment the
guard counter, without emitting a triangle or changing the buffers. -/

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Load `prv[next]` into register 20.  This is the step C performs at the top
of every loop iteration (`prev = w->prv[cur]`) and the missing step on the
formal no-clip path. -/
theorem ear_load_prv_step (s : State) (pb po next p' : Nat) (P : Block)
    (h3 : s.locals 3 = some (.ptr pb po))
    (h21 : s.locals 21 = some (.int IntTy.u32 next))
    (hP : s.mem pb = some P)
    (hcell : Cell P (po + next * 4) 4 p') :
    ∃ sF, RunsCall earMemLoopProg s
      [.index 31 3 21 4, .load 20 (.int IntTy.u32) 31] .normal sF ∧
      sF.locals 20 = some (.int IntTy.u32 p') ∧ sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ rr, rr ≠ 20 → rr ≠ 31 → sF.locals rr = s.locals rr) := by
  have hb : po + next * 4 + 4 ≤ P.length := hcell.1
  have hptr : Memory.ptrAddN s.mem (.ptr pb po) (next * 4) =
      .ok (.ptr pb (po + next * 4)) := by
    simpa using ptrAddN_eq (m := s.mem) (b := pb) (o := po) (R := P)
      (q := next * 4) hP (by omega)
  let a1 := { s with locals := s.locals.upd 31 (.ptr pb (po + next * 4)) }
  have hidx : StepCall earMemLoopProg s (.index 31 3 21 4) .normal a1 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := next)
      (p' := .ptr pb (po + next * 4))
    · simpa [a1, Locals.upd] using h3
    · simpa [a1, Locals.upd] using h21
    · simpa [a1, Locals.upd] using hptr
  have hload : Memory.load a1.mem (.int IntTy.u32) (.ptr pb (po + next * 4)) =
      .ok (.int IntTy.u32 p') := by
    unfold Memory.load
    simp only [IntTy.u32, IntTy.bytes]
    rw [readBytes_cell a1.mem pb (po + next * 4) 4 p' P
      (by simpa [a1] using hP) hcell]
    obtain ⟨_, _, hc3⟩ := hcell
    simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hc3]
  let a2 := { a1 with locals := a1.locals.upd 20 (.int IntTy.u32 p') }
  have hld : StepCall earMemLoopProg a1 (.load 20 (.int IntTy.u32) 31) .normal a2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + next * 4)) (v := .int IntTy.u32 p')
    · simp [a1, a2, Locals.upd]
    · simpa [a1, a2] using hload
  refine ⟨a2, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hidx (RunsCall.nil.append_normal
      (RunsCall.step hld RunsCall.nil_normal))
  · simp [a2, a1, Locals.upd]
  · simp [a2, a1]
  · simp [a2, a1]
  · intro rr h20 h31
    simp [a2, a1, Locals.upd, h20, h31]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- The no-clip body with `prev = prv[next]` inserted before the stored-next
load.  The instruction list is exactly the intended new block 4; `p'` is the
`prv` cell at `next`. -/
theorem ear_mem_no_clip_step_prev
    (s : State) (nb no pb po : Nat) (N P : Block)
    (cur next d p' guard : Nat)
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h62 : s.locals 62 = some (.int IntTy.u32 guard))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hcell : Cell N (no + next * 4) 4 d)
    (hcellP : Cell P (po + next * 4) 4 p')
    (hg32 : guard + 1 < 2 ^ 32) :
    ∃ sF, RunsCall earMemLoopProg s
      [.mov 21 22, .mov 15 22, .index 31 3 21 4, .load 20 (.int IntTy.u32) 31,
       .index 30 2 21 4, .load 22 (.int IntTy.u32) 30,
       .const 64 (.int IntTy.u32 1),
       .bin 62 .add (some IntTy.u32) 62 64, .jump 0] (.jump 0) sF ∧
      sF.locals 21 = some (.int IntTy.u32 next) ∧
      sF.locals 15 = some (.int IntTy.u32 next) ∧
      sF.locals 20 = some (.int IntTy.u32 p') ∧
      sF.locals 22 = some (.int IntTy.u32 d) ∧
      sF.locals 62 = some (.int IntTy.u32 (guard + 1)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 15 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 30 → r ≠ 31 →
        r ≠ 62 → r ≠ 64 → sF.locals r = s.locals r) := by
  have hnonext : no + next * 4 ≤ N.length := by
    obtain ⟨h1, _, _⟩ := hcell
    omega
  have hpbound : po + next * 4 ≤ P.length := by
    obtain ⟨h1, _, _⟩ := hcellP
    omega
  let u1 := { s with locals := s.locals.upd 21 (.int IntTy.u32 next) }
  have hmov : StepCall earMemLoopProg s (.mov 21 22) .normal u1 :=
    StepCall.lift (StepF.mov h22)
  let u1b := { u1 with locals := u1.locals.upd 15 (.int IntTy.u32 next) }
  have hmov15 : StepCall earMemLoopProg u1 (.mov 15 22) .normal u1b := by
    exact StepCall.lift (StepF.mov (by simpa [u1b, u1, Locals.upd] using h22))
  -- prev = prv[next]
  have hptrP : Memory.ptrAddN u1b.mem (.ptr pb po) (next * 4) =
      .ok (.ptr pb (po + next * 4)) := by
    simpa [u1b, u1] using ptrAddN_eq (m := s.mem) (b := pb) (o := po) (R := P)
      (q := next * 4) hP hpbound
  let u1c := { u1b with locals := u1b.locals.upd 31 (.ptr pb (po + next * 4)) }
  have hidxP : StepCall earMemLoopProg u1b (.index 31 3 21 4) .normal u1c := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := next)
      (p' := .ptr pb (po + next * 4))
    · simpa [u1c, u1b, u1, Locals.upd] using h3
    · rfl
    · simpa [u1c, u1b, u1, Locals.upd] using hptrP
  have hloadP : Memory.load u1c.mem (.int IntTy.u32) (.ptr pb (po + next * 4)) =
      .ok (.int IntTy.u32 p') := by
    have hrb : readBytes u1c.mem pb (po + next * 4) IntTy.u32.bytes =
        .ok (encodeLE IntTy.u32.bytes p') := by
      simpa [u1c, u1b, u1] using readBytes_cell u1c.mem pb (po + next * 4)
        IntTy.u32.bytes p' P (by simpa [u1c, u1b, u1] using hP) hcellP
    rw [Memory.load, hrb]
    simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
    obtain ⟨_, _, hv⟩ := hcellP
    simpa using hv
  let u1d := { u1c with locals := u1c.locals.upd 20 (.int IntTy.u32 p') }
  have hld20 : StepCall earMemLoopProg u1c (.load 20 (.int IntTy.u32) 31) .normal u1d := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + next * 4)) (v := .int IntTy.u32 p')
    · rfl
    · simpa [u1d, Locals.upd] using hloadP
  -- existing stored-next load, now from u1d
  have hptr : Memory.ptrAddN u1d.mem (.ptr nb no) (next * 4) =
      .ok (.ptr nb (no + next * 4)) := by
    simpa [u1d, u1c, u1b, u1] using ptrAddN_eq (m := s.mem) (b := nb) (o := no) (R := N)
      (q := next * 4) hN hnonext
  let u2 := { u1d with locals := u1d.locals.upd 30 (.ptr nb (no + next * 4)) }
  have hidx : StepCall earMemLoopProg u1d (.index 30 2 21 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr nb no) (t := IntTy.u32) (n := next)
      (p' := .ptr nb (no + next * 4))
    · simpa [u2, u1d, u1c, u1b, u1, Locals.upd] using h2
    · rfl
    · simpa [u2, Locals.upd] using hptr
  have hload : Memory.load u2.mem (.int IntTy.u32) (.ptr nb (no + next * 4)) =
      .ok (.int IntTy.u32 d) := by
    have hcells : Cell N (no + next * 4) IntTy.u32.bytes d := by
      simpa [IntTy.u32, IntTy.bytes] using hcell
    have hrb : readBytes u2.mem nb (no + next * 4) IntTy.u32.bytes =
        .ok (encodeLE IntTy.u32.bytes d) := by
      simpa [u2, u1d, u1c, u1b, u1] using readBytes_cell u2.mem nb (no + next * 4)
        IntTy.u32.bytes d N (by simpa [u2, u1d, u1c, u1b, u1] using hN) hcells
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
    · simpa [u5, u4, u3, u2, u1d, u1c, u1b, u1, Locals.upd] using h62
    · rfl
    · exact u32_add_eval guard 1 (guard + 1) rfl hg32
  have hj : StepCall earMemLoopProg u5 (.jump 0) (.jump 0) u5 :=
    StepCall.lift (StepF.jump (target := 0))
  refine ⟨u5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hmov (RunsCall.step hmov15 (RunsCall.step hidxP
      (RunsCall.step hld20 (RunsCall.step hidx
        (RunsCall.step hld22 (RunsCall.step hc64 (RunsCall.step hadd
          (RunsCall.stop (rest := []) hj (by simp)))))))))
  · rfl
  · rfl
  · simp [u5, u4, u3, u2, u1d, u1c, u1b, u1, Locals.upd]
  · rfl
  · simp [u5, u4, u3, u2, u1d, u1c, u1b, u1, Locals.upd]
  · rfl
  · rfl
  · intro r h15 h20 h21' h22' h30 h31 h62' h64
    simp [u5, u4, u3, u2, u1d, u1c, u1b, u1, Locals.upd,
      h15, h20, h21', h22', h30, h31, h62', h64]

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Spliced no-clip body: `prev = prv[next]` is now part of block 4. -/
theorem ear_mem_no_clip_step
    (s : State) (nb no pb po : Nat) (N P : Block)
    (cur next d p' guard : Nat)
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h62 : s.locals 62 = some (.int IntTy.u32 guard))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hcell : Cell N (no + next * 4) 4 d)
    (hcellP : Cell P (po + next * 4) 4 p')
    (hg32 : guard + 1 < 2 ^ 32) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 4) (.jump 0) sF ∧
      sF.locals 21 = some (.int IntTy.u32 next) ∧
      sF.locals 15 = some (.int IntTy.u32 next) ∧
      sF.locals 20 = some (.int IntTy.u32 p') ∧
      sF.locals 22 = some (.int IntTy.u32 d) ∧
      sF.locals 62 = some (.int IntTy.u32 (guard + 1)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 15 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 30 → r ≠ 31 →
        r ≠ 62 → r ≠ 64 → sF.locals r = s.locals r) := by
  obtain ⟨sF, hrun, h21', h15', h20', h22', h62', hm, hr, hp⟩ :=
    ear_mem_no_clip_step_prev s nb no pb po N P cur next d p' guard
      h2 h3 h21 h22 h62 hN hP hcell hcellP hg32
  refine ⟨sF, ?_, h21', h15', h20', h22', h62', hm, hr, ?_⟩
  · rw [earMemLoopFunc_block4]
    exact hrun
  · intro r h15 h20 h21r h22r h30 h31 h62r h64
    exact hp r h15 h20 h21r h22r h30 h31 h62r h64

end Obj.C0
