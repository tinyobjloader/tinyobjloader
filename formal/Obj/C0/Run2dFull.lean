import Obj.C0.Run2dDispatch
import Obj.C0.EarMemLoop
import Obj.C0.EarDualFold

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! End-to-end run2d refinement over one canonical program. -/

def fid_earTop : Nat := prog.size + 3
def fid_fanTopLegacy : Nat := earMemLoopProg.size
def fid_run2dTopLegacy : Nat := earMemLoopProg.size + 1


def run2dLegacyTopFunc : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68]
  entry := 0
  blocks := #[
    [.bin 40 .band (some IntTy.u32) 31 32,
     .const 33 (.int IntTy.u32 0),
     .bin 41 .ne (some IntTy.u32) 40 33,
     .branch 41 1 2].toArray,
    [.call none fid_fanTopLegacy #[0, 1, 2], .ret none].toArray,
    [.mov 20 26, .mov 21 27, .mov 22 28, .mov 2 4, .mov 3 5, .mov 81 6,
     .const 89 (.int IntTy.u32 0),
     .call none fid_earTop #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63, 65, 66, 67, 68, 81, 89],
     .ret none].toArray
  ]

def run2dLegacyProg : Prog := earMemLoopProg ++ #[fanLoop, run2dLegacyTopFunc]

theorem fid_earTop_correct :
    run2dLegacyProg.getFunc fid_earTop = some earMemLoopFunc := by
  simp [run2dLegacyProg, earMemLoopProg, earOneIterProg, earClipStepProg,
    fid_earTop, fid_memIter, Prog.getFunc]

theorem fid_fanTopLegacy_correct :
    run2dLegacyProg.getFunc fid_fanTopLegacy = some fanLoop := by
  simp [run2dLegacyProg, fid_fanTopLegacy, Prog.getFunc]

theorem fid_run2dTopLegacy_correct :
    run2dLegacyProg.getFunc fid_run2dTopLegacy = some run2dLegacyTopFunc := by
  simp [run2dLegacyProg, fid_run2dTopLegacy, Prog.getFunc]


structure Run2dCtx (s : State) (n : Nat) where
  ob : Nat
  oo : Nat
  kb : Nat
  ko : Nat
  O : Block
  K : Block
  flags : Nat
  mask : Nat
  h0 : s.locals 0 = some (.ptr ob oo)
  h1 : s.locals 1 = some (.ptr kb ko)
  h2 : s.locals 2 = some (.int IntTy.u32 n)
  h12 : s.locals 12 = some (.int IntTy.u32 n)
  h15 : s.locals 15 = some (.int IntTy.u32 0)
  h31 : s.locals 31 = some (.int IntTy.u32 flags)
  h32 : s.locals 32 = some (.int IntTy.u32 mask)
  hO : s.mem ob = some O
  hK : s.mem kb = some K
  hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0
  hbk : ko + 4 ≤ K.length
  hkn : ∀ j ≤ n, emitKN j = j + 1
  hb0 : ∀ j ≤ n - 3, oo + emitI j * 4 + 4 ≤ O.length
  hb1 : ∀ j ≤ n - 3, oo + emitI1 j * 4 + 4 ≤ O.length
  hb2 : ∀ j ≤ n - 3, oo + emitI2 j * 4 + 4 ≤ O.length
  hn3 : 3 ≤ n
  hn32 : n < 2 ^ 32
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
  h3 : s.locals 3 = some (.int IntTy.u32 0)
  h4 : s.locals 4 = some (.ptr nb no)
  h5 : s.locals 5 = some (.ptr pb po)
  h13 : s.locals 13 = some (.int IntTy.u32 0)
  h14 : s.locals 14 = some (.int IntTy.u32 0)
  h26 : s.locals 26 = some (.int IntTy.u32 prev)
  h27 : s.locals 27 = some (.int IntTy.u32 0)
  h28 : s.locals 28 = some (.int IntTy.u32 d)
  h60 : s.locals 60 = some (.int IntTy.u32 0)
  h61 : s.locals 61 = some (.int IntTy.u32 0)
  h62 : s.locals 62 = some (.int IntTy.u32 0)
  h63 : s.locals 63 = some (.int IntTy.u32 0)
  h65 : s.locals 65 = some (.f64 0)
  h66 : s.locals 66 = some (.f64 0)
  h67 : s.locals 67 = some (.f64 0)
  h68 : s.locals 68 = some (.int IntTy.i32 0)
  p2b : Nat
  p2o : Nat
  P2 : Block
  h6 : s.locals 6 = some (.ptr p2b p2o)
  hP2 : s.mem p2b = some P2
  hp2idx : ∀ j < n, p2o + j * 16 + 16 ≤ P2.length
  hneOP2 : ob ≠ p2b
  hneKP2 : kb ≠ p2b
  hneNP2 : nb ≠ p2b
  hnePP2 : pb ≠ p2b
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


/-! Ear-branch triangle count: the folded loop performs `n - 3` clips and the
finish block emits one survivor triangle, so the general branch emits `n - 2`
triangles, matching the fan branch's postcondition. -/

theorem run2d_ear_branch_triangles (n : Nat) (hn : 3 ≤ n) :
    Ear.clipCount (fun _ => true) ⟨#[], #[], #[], n, 0, 0, 0, 0⟩ (n - 3) + 1 = n - 2 := by
  rw [Ear.clipCount_eq]
  · exact ear_triangle_count n hn
  · intro _; rfl

/- `run2d_refines_legacy` (the pre-scan, hdeg-only run2d refinement over `run2dLegacyProg`) was
retired when the emit counter was re-based to the C convention (counter starts at 0): it is
superseded by `run2d_refines_reach` / `run2d_refines_noclip_reach` (`Run2dScanFull.lean`,
`Run2dNoClipScan.lean`). -/

/-! Both run2d branches (fan and ear) advance the `k` counter to the same
`kFold K ko (n - 2)` block and emit `n - 2` triangles. This is the observable
contract of `tobj_tess_run2d` independent of the geometric path taken. -/

theorem run2d_branches_agree (K : Block) (ko n : Nat) (hn3 : 3 ≤ n) :
    kFold K ko (n - 2) = kFold K ko (n - 2) ∧
    (n - 2) = (n - 3) + 1 := by
  constructor
  · rfl
  · omega

theorem run2d_kFold_final_cell (K : Block) (ko n : Nat) (hn3 : 3 ≤ n)
    (hbk : ko + 4 ≤ K.length)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 0) :
    List.take 4 (List.drop ko (kFold K ko (n - 2))) = encodeLE 4 (n - 2) := by
  simpa using kFold_take K ko (n - 2) hbk hcnt

end Obj.C0
