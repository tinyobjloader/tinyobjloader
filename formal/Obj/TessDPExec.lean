/-
  The C inner loop of `tobj_tess_try_dp` computes `scan` of `Obj.TessDP`.

  For an interval `[i, j]` the C visits split corners `m = i+1, ..., j-1`
  in order and keeps the first strict minimum:

      if (candidate feasible && (bk == 0 || c < best)) { best = c; bk = m; }

  `loopC` is that loop over `Option Int` (`none` = no candidate yet, the C's
  `bk == 0`), with the candidate of offset `a` exactly as in `scan`. Proved:
  `loopC_eq_scan`, so `loopC d i (d+1) = dpL (d+2) i` and the C table
  entries are the DP values of `TessDP` (whose optimality is proved there).
  The C stores doubles; the executable transcription `DPDiff.lean` runs this
  loop on `Float` and `tools/dpdiff.sh` checks it against the C output.
-/
import Obj.TessDP

namespace Obj.TessDP

variable (ok : Nat → Nat → Nat → Bool) (c : Nat → Nat → Nat → Int)

/-- The candidate at split offset `a` of `[i, i+d+2]`, as in `scan`. -/
def cand (d i a : Nat) : Option Int :=
  if a ≤ d then
    if ok i (i + 1 + a) (i + d + 2) then
      match dpL ok c (a + 1) i, dpL ok c (d + 1 - a) (i + 1 + a) with
      | some l, some r => some (l + r + c i (i + 1 + a) (i + d + 2))
      | _, _ => none
    else none
  else none

/-- The C update: take the candidate if there is no best yet or it is
strictly smaller. -/
def upd : Option Int → Option Int → Option Int
  | best, none => best
  | none, some v => some v
  | some b, some v => if v < b then some v else some b

/-- The C loop over offsets `0, ..., k-1`. -/
def loopC (d i k : Nat) : Option Int :=
  (List.range k).foldl (fun best a => upd best (cand ok c d i a)) none

theorem upd_eq_omin (x y : Option Int) : upd x y = omin x y := by
  cases x <;> cases y <;> simp [upd, omin]
  rename_i b v
  split <;> congr 1 <;> omega

theorem scan_eq_cand (d i k : Nat) :
    scan ok c d i (k + 1) = omin (scan ok c d i k) (cand ok c d i k) := by
  rw [scan]
  unfold cand
  by_cases h : k ≤ d
  · simp only [h, dite_true, ite_true]; rfl
  · simp only [h, dite_false, ite_false]

theorem loopC_eq_scan (d i k : Nat) : loopC ok c d i k = scan ok c d i k := by
  induction k with
  | zero => simp [loopC, scan]
  | succ k ih =>
    unfold loopC at ih ⊢
    rw [List.range_succ, List.foldl_append, ih, scan_eq_cand]
    simp [upd_eq_omin]

/-- The full C loop for `[i, i+d+2]` is the DP value. -/
theorem loopC_eq_dpL (d i : Nat) : loopC ok c d i (d + 1) = dpL ok c (d + 2) i := by
  rw [loopC_eq_scan, dpL]

end Obj.TessDP
