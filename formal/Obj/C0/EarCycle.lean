import Obj.C0.EarPointInTri

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-- Iteration of a Nat endofunction (core Lean has no `Function.iterate` here). -/
def iterN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => f (iterN f k r)

theorem iterN_zero (f : Nat → Nat) (r : Nat) : iterN f 0 r = r := rfl

theorem iterN_succ (f : Nat → Nat) (k r : Nat) :
    iterN f (k + 1) r = f (iterN f k r) := rfl

theorem iterN_succ_left (f : Nat → Nat) (k r : Nat) :
    iterN f (k + 1) r = iterN f k (f r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
      rw [iterN_succ, ih r, iterN_succ]

/-- A ring whose `nxt` map is the successor modulo `n`. -/
def CyclicRing (N : Block) (no n : Nat) : Prop :=
  ∀ r < n, nxtCell N no r = (r + 1) % n

theorem cyclic_succ_lt (N : Block) (no n r : Nat)
    (h : CyclicRing N no n) (hn : 0 < n) (hr : r < n) :
    nxtCell N no r < n := by
  rw [h r hr]; exact Nat.mod_lt _ hn

theorem cyclic_iter (N : Block) (no n : Nat)
    (h : CyclicRing N no n) (hn : 0 < n) :
    ∀ k r, r < n → iterN (nxtCell N no) k r = (r + k) % n := by
  intro k
  induction k with
  | zero => intro r hr; rw [iterN_zero, Nat.add_zero, Nat.mod_eq_of_lt hr]
  | succ k ih =>
      intro r hr
      rw [iterN_succ, ih r hr, h _ (Nat.mod_lt _ hn)]
      rw [show r + (k + 1) = (r + k) + 1 by omega, Nat.add_mod]
      simp

theorem hit_time (n r prev : Nat) (hn : 0 < n) (hr : r < n) (hp : prev < n) :
    (r + ((prev + n - r) % n)) % n = prev := by
  by_cases hle : r ≤ prev
  · have hd : prev + n - r = n + (prev - r) := by omega
    have hpr : prev - r < n := by omega
    have hdval : (prev + n - r) % n = prev - r := by
      rw [hd, Nat.add_mod, Nat.mod_self, Nat.zero_add]
      simp [Nat.mod_eq_of_lt hpr]
    rw [hdval, show r + (prev - r) = prev by omega, Nat.mod_eq_of_lt hp]
  · have hlt : prev + n - r < n := by omega
    have hdval : (prev + n - r) % n = prev + n - r := Nat.mod_eq_of_lt hlt
    rw [hdval, show r + (prev + n - r) = prev + n by omega]
    rw [show prev + n = n + prev by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add]
    simp [Nat.mod_eq_of_lt hp]

/-- The scan reaches `prev` in `stepsTo` ring steps. -/
def stepsTo (n r prev : Nat) : Nat := (prev + n - r) % n

theorem cyclic_reaches (N : Block) (no n r prev : Nat)
    (h : CyclicRing N no n) (hn : 0 < n) (hr : r < n) (hp : prev < n) :
    iterN (nxtCell N no) (stepsTo n r prev) r = prev := by
  rw [cyclic_iter N no n h hn (stepsTo n r prev) r hr]
  exact hit_time n r prev hn hr hp

theorem stepsTo_lt (n r prev : Nat) (hn : 0 < n) :
    stepsTo n r prev < n := Nat.mod_lt _ hn

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

end Obj.C0

namespace Obj.C0

open Obj.C0.Gen

/-- The part of `ScanInv` that must hold *before* the scan initializer runs.
The initializer is what establishes local 16, so a fresh callee frame provides
this weaker structure. -/
structure ScanPre (s : State) (nb no rb ro p2b p2o r prev : Nat)
    (N R P2 : Block) (a0 a1 b0 b1 c0 c1 wind eps : Nat) : Prop where
  h10 : s.locals 10 = some (.ptr nb no)
  h11 : s.locals 11 = some (.ptr rb ro)
  h12 : s.locals 12 = some (.int IntTy.u32 r)
  h13 : s.locals 13 = some (.int IntTy.u32 prev)
  h14 : s.locals 14 = some (.ptr p2b p2o)
  h0 : s.locals 0 = some (.f64 a0)
  h1 : s.locals 1 = some (.f64 a1)
  h2 : s.locals 2 = some (.f64 b0)
  h3 : s.locals 3 = some (.f64 b1)
  h4 : s.locals 4 = some (.f64 c0)
  h5 : s.locals 5 = some (.f64 c1)
  h8 : s.locals 8 = some (.f64 wind)
  h9 : s.locals 9 = some (.f64 eps)
  hN : s.mem nb = some N
  hR : s.mem rb = some R
  hP2 : s.mem p2b = some P2
  hro : s.ro = false
  hcellN : ∀ q, no + q * 4 + 4 ≤ N.length → Cell N (no + q * 4) 4 (nxtCell N no q)
  hcellR : ∀ q, ro + (q >>> 3) + 1 ≤ R.length → Cell R (ro + (q >>> 3)) 1 (reflexByte R ro q)
  hcellP2x : ∀ q, p2o + q * 16 + 8 ≤ P2.length → Cell P2 (p2o + q * 16) 8 (pf64d P2 p2o (q * 16))
  hcellP2y : ∀ q, p2o + q * 16 + 8 + 8 ≤ P2.length → Cell P2 (p2o + q * 16 + 8) 8 (pf64d P2 p2o (q * 16 + 8))

/-- Run the scan initializer (block 5) and rebuild `ScanInv` with `blocked = 0`. -/
theorem blockedScan_init_inv
    {s : State} {nb no r prev rb ro p2b p2o : Nat}
    {N R P2 : Block} {a0 a1 b0 b1 c0 c1 wind eps : Nat}
    (pre : ScanPre s nb no rb ro p2b p2o r prev N R P2 a0 a1 b0 b1 c0 c1 wind eps) :
    ∃ s1, RunsCall blockedScanProg s (Func.block blockedScanFunc 5) (.jump 0) s1 ∧
      s1.mem = s.mem ∧ s1.ro = s.ro ∧
      ScanInv s1 nb no rb ro p2b p2o r prev 0 N R P2 a0 a1 b0 b1 c0 c1 wind eps := by
  let s1 := { s with locals := s.locals.upd 16 (.int IntTy.u32 0) }
  have hc : StepCall blockedScanProg s (.const 16 (.int IntTy.u32 0)) .normal s1 :=
    StepCall.lift StepF.const
  have hj : StepCall blockedScanProg s1 (.jump 0) (.jump 0) s1 :=
    StepCall.lift StepF.jump
  have hrun : RunsCall blockedScanProg s (Func.block blockedScanFunc 5) (.jump 0) s1 := by
    rw [show Func.block blockedScanFunc 5 = [.const 16 (.int IntTy.u32 0), .jump 0]
      by simp [blockedScanFunc, Func.block]]
    exact RunsCall.step hc (RunsCall.stop (rest := []) hj (by simp))
  refine ⟨s1, hrun, by simp [s1], by simp [s1], ?_⟩
  exact ScanInv.mk
    (by simpa [s1, Locals.upd] using pre.h10)
    (by simpa [s1, Locals.upd] using pre.h11)
    (by simpa [s1, Locals.upd] using pre.h12)
    (by simpa [s1, Locals.upd] using pre.h13)
    (by simpa [s1, Locals.upd] using pre.h14)
    (by simp [s1, Locals.upd])
    (by simpa [s1, Locals.upd] using pre.h0)
    (by simpa [s1, Locals.upd] using pre.h1)
    (by simpa [s1, Locals.upd] using pre.h2)
    (by simpa [s1, Locals.upd] using pre.h3)
    (by simpa [s1, Locals.upd] using pre.h4)
    (by simpa [s1, Locals.upd] using pre.h5)
    (by simpa [s1, Locals.upd] using pre.h8)
    (by simpa [s1, Locals.upd] using pre.h9)
    (by simpa [s1] using pre.hN)
    (by simpa [s1] using pre.hR)
    (by simpa [s1] using pre.hP2)
    (by simpa [s1] using pre.hro)
    pre.hcellN pre.hcellR pre.hcellP2x pre.hcellP2y

end Obj.C0
