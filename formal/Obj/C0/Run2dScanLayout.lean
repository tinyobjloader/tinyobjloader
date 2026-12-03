import Obj.C0.Run2dFull
import Obj.C0.EarRingCycle
import Obj.C0.Area2dLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! Layout for the scan-enabled run2d: `blockedScanFunc` must precede
`fanLoop`/`run2dTop`, so the fan function id shifts by the two extra functions. -/

def fid_fanTopScan : Nat := blockedScanProg.size
def fid_run2dTopScan : Nat := blockedScanProg.size + 1

def fid_fmaxScan : Nat := blockedScanProg.size + 2
def fid_scale2dScan : Nat := blockedScanProg.size + 3
def fid_area2dScan : Nat := blockedScanProg.size + 4

/-- Bit patterns used by the wind/eps computation. -/
def negOneBits : Nat := 0xBFF0000000000000
def oneBits : Nat := 0x3FF0000000000000

/-- `wind = area < 0 ? -1.0 : 1.0`. -/
def windOfArea (a : Nat) : Nat :=
  if Float.lt (Memory.f64Of a) (Memory.f64Of 0) = true then negOneBits else oneBits

/-- `eps_a = scale * scale * TOBJ_TESS_REL`. -/
def epsOfScale (sc : Nat) : Nat := nwMul (nwMul sc sc) relBits

/-- The `wind` / `eps_a` that `tobj_tess_run2d` derives from the projected polygon. -/
def run2dWind (P2 : Block) (po n : Nat) : Nat := windOfArea (area2dSpec P2 po n)
def run2dEps (P2 : Block) (po n : Nat) : Nat := epsOfScale (scale2dSpec P2 po n)

/-- Entry: fan if `flags & mask`, else compute `eps_a` and `wind` from `p2d`, then clip. -/
def run2dTopFuncScan : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68, 89]
  entry := 0
  blocks := #[
    [.bin 40 .band (some IntTy.u32) 31 32,
     .const 33 (.int IntTy.u32 0),
     .bin 41 .ne (some IntTy.u32) 40 33,
     .branch 41 1 2].toArray,
    [.call none fid_fanTopScan #[0, 1, 2], .ret none].toArray,
    [.call (some 70) fid_scale2dScan #[6, 12],
     .fbin 71 .mul .f64 70 70, .const 72 (.f64 relBits), .fbin 67 .mul .f64 71 72,
     .call (some 73) fid_area2dScan #[6, 12],
     .const 74 (.f64 0), .fbin 75 .lt .f64 73 74, .branch 75 3 4].toArray,
    [.const 66 (.f64 negOneBits), .jump 5].toArray,
    [.const 66 (.f64 oneBits), .jump 5].toArray,
    [.mov 20 26, .mov 21 27, .mov 22 28, .mov 2 4, .mov 3 5, .mov 81 6,
     .call none fid_earTop #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81, 89],
     .ret none].toArray
  ]

def run2dScanProg : Prog :=
  blockedScanProg ++ #[fanLoop, run2dTopFuncScan, flatFmaxFunc,
    scale2dFunc fid_fmaxScan, area2dFunc]

theorem fid_earTop_scan_correct :
    run2dScanProg.getFunc fid_earTop = some earMemLoopFunc := by
  simp [run2dScanProg, blockedScanProg, pointInTriProg, earMemLoopProg, earOneIterProg,
    earClipStepProg, fid_earTop, fid_memIter, Prog.getFunc]

theorem fid_fanTop_scan_correct :
    run2dScanProg.getFunc fid_fanTopScan = some fanLoop := by
  simp [run2dScanProg, fid_fanTopScan, Prog.getFunc]

theorem fid_run2dTop_scan_correct :
    run2dScanProg.getFunc fid_run2dTopScan = some run2dTopFuncScan := by
  simp [run2dScanProg, fid_run2dTopScan, Prog.getFunc]

theorem fid_fmax_scan_correct :
    run2dScanProg.getFunc fid_fmaxScan = some flatFmaxFunc := by
  simp [run2dScanProg, fid_fmaxScan, Prog.getFunc]

theorem fid_scale2d_scan_correct :
    run2dScanProg.getFunc fid_scale2dScan = some (scale2dFunc fid_fmaxScan) := by
  simp [run2dScanProg, fid_scale2dScan, Prog.getFunc]

theorem fid_area2d_scan_correct :
    run2dScanProg.getFunc fid_area2dScan = some area2dFunc := by
  simp [run2dScanProg, fid_area2dScan, Prog.getFunc]

/-- Every call summary proved over the base `prog` holds in the scan program. -/
theorem stepCall_prog_to_scan {s : State} {ins : Instr} {o : Outcome} {s' : State}
    (h : StepCall prog s ins o s') : StepCall run2dScanProg s ins o s' := by
  have h1 := stepCall_weaken_append (q := #[fanStepFunc, earClipStepFunc]) h
  have h2 := stepCall_weaken_append (q := #[earOneIterFunc]) h1
  have h3 := stepCall_weaken_append
    (q := #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc, p2dPointFunc, setReflexFunc, epsScaleFunc]) h2
  have h4 := stepCall_weaken_append (q := #[pointInTriFunc]) h3
  have h5 := stepCall_weaken_append (q := #[blockedScanFunc]) h4
  have h6 := stepCall_weaken_append
    (q := #[fanLoop, run2dTopFuncScan, flatFmaxFunc, scale2dFunc fid_fmaxScan, area2dFunc]) h5
  exact h6

theorem dabsCall_scan : DabsCall run2dScanProg :=
  fun s dst src x hx hro => stepCall_prog_to_scan (tobj_dabs_call_summary s dst src x hx hro)

theorem fmaxCall_scan : FmaxCall run2dScanProg fid_fmaxScan :=
  fun s dst r1 r2 x y h1 h2 =>
    flatFmax_call_summary_at run2dScanProg fid_fmaxScan fid_fmax_scan_correct s dst r1 r2 x y h1 h2


/-- Scan context for `run2d`, separate from the 90-field `Run2dCtx` so it can
be projected/destructed without dependent-elimination issues. -/
structure Run2dScanInv (s : State) (n : Nat) (c : Run2dCtx s n) where
  rb : Nat
  ro : Nat
  R : Block
  h89 : s.locals 89 = some (.ptr rb ro)
  hR : s.mem rb = some R
  hneRO : rb ≠ c.ob
  hneRK : rb ≠ c.kb
  hneRN : rb ≠ c.nb
  hneRP : rb ≠ c.pb
  hneRP2 : rb ≠ c.p2b
  ksC : Nat
  hfirstC : FirstHit c.N c.no n (nxtCell c.N c.no c.d) c.prev ksC
  hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                 (reflexByte R ro q >>> (q &&& 7)) % 2 = 1
  hRlen : ∀ q < n, ro + (q >>> 3) + 1 ≤ R.length
  hclipC : ∀ j < n - 3, ClipCond c.P2 c.p2o c.prev (iterN (nxtCell c.N c.no) j 0)
    (nxtCell c.N c.no (iterN (nxtCell c.N c.no) j 0)) n (run2dWind c.P2 c.p2o n) (run2dEps c.P2 c.p2o n)
  hwalkC : ∀ j ≤ n - 3 + 1, iterN (nxtCell c.N c.no) j 0 ≠ c.prev
  hwalkNC : ∀ j ≤ n - 3 + 1, iterN (nxtCell c.N c.no) j 0 < n
  pp : Nat
  hppn : pp < n
  hcellPp : Cell c.P (c.po + c.prev * 4) 4 pp

end Obj.C0
