import Obj.C0.Area2dFusedLoop
import Obj.C0.Area2dUnfusedLoop
import Obj.C0.Build

namespace Obj.C0
open Obj.C0.Gen

/-- Signed-area spec of the selected build (`fusedBuild`). -/
def area2dSpec (P : Block) (po n : Nat) : Nat :=
  if fusedBuild then area2dSpecF P po n else area2dSpecU P po n

def area2dFunc : Func := if fusedBuild then area2dFFunc else area2dUFunc

theorem area2d_call (p : Prog) (fA : Nat) (hfun : p.getFunc fA = some area2dFunc)
    (s : State) (dst rp rn : Reg) (pb po n : Nat) (P2 : Block)
    (hp : s.locals rp = some (.ptr pb po)) (hn : s.locals rn = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32) (hlen : po + n * 16 ≤ P2.length)
    (hm : s.mem pb = some P2) (hro : s.ro = false) :
    StepCall p s (.call (some dst) fA #[rp, rn]) .normal
      { s with locals := s.locals.upd dst (.f64 (area2dSpec P2 po n)) } := by
  unfold area2dFunc at hfun
  unfold area2dSpec
  cases hb : fusedBuild
  · simp only [hb] at hfun ⊢
    simpa using area2dU_call p fA hfun s dst rp rn pb po n P2 hp hn hn32 hlen hm hro
  · simp only [hb] at hfun ⊢
    simpa using area2dF_call p fA hfun s dst rp rn pb po n P2 hp hn hn32 hlen hm hro

end Obj.C0
