import Obj.C0.EarRingCycle
import Obj.C0.EarReflexCell

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-- A reflex write at a vertex the bounded `nxt` walk never visits leaves the
scan value unchanged. -/
theorem scanRingC_reflex_write_at_avoided
    (N R P : Block) (no ro po prev : Nat) (pp pc pn : Nat × Nat) (wind eps : Nat)
    (R2 : Block) (i v old : Nat)
    (hR2 : R2 = splice R (ro + (i >>> 3)) (encodeLE 1
      (if v = 0 then clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
       else setNew old ((1 <<< (i &&& 7)) % 2 ^ 32))))
    (hbound : ro + (i >>> 3) + 1 ≤ R.length)
    (hcell : Cell R (ro + (i >>> 3)) 1 old) :
    ∀ fuel start b,
      (∀ j < fuel, iterN (nxtCell N no) j start ≠ i) →
      scanRingC N R2 P no ro po prev pp pc pn wind eps fuel start b =
      scanRingC N R P no ro po prev pp pc pn wind eps fuel start b := by
  subst R2
  intro fuel
  induction fuel with
  | zero => intro start b _; rfl
  | succ f ih =>
      intro start b havoid
      have hsi : start ≠ i := havoid 0 (by omega)
      have hbit : (reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1
            (if v = 0 then clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
             else setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))) ro start
            >>> (start &&& 7)) % 2 =
          (reflexByte R ro start >>> (start &&& 7)) % 2 :=
        reflexBit_setReflex_other R ro i start v old hbound hcell hsi
      by_cases h : start = prev
      · rw [scanRingC.eq_2, scanRingC.eq_2]
        simp [h]
      · rw [scanRingC.eq_2, scanRingC.eq_2]
        simp only [h, if_false]
        rw [hbit]
        exact ih (nxtCell N no start) _ (by
          intro j hj
          rw [← iterN_succ_left]
          exact havoid (j + 1) (by omega))

end Obj.C0

namespace Obj.C0
open Obj.C0.Gen

/-- Two reflex writes at vertices the walk avoids do not change the scan value. -/
theorem scanRingC_reflex_writes_eq_of_avoid
    (N R P : Block) (no ro po prev : Nat) (pp pc pn : Nat × Nat) (wind eps : Nat)
    (R1 R2 : Block) (b vp vn oldp oldn : Nat)
    (hR1 : R1 = splice R (ro + (prev >>> 3)) (encodeLE 1
      (if vp = 0 then clearNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32)
       else setNew oldp ((1 <<< (prev &&& 7)) % 2 ^ 32))))
    (hR2 : R2 = splice R1 (ro + (b >>> 3)) (encodeLE 1
      (if vn = 0 then clearNew oldn ((1 <<< (b &&& 7)) % 2 ^ 32)
       else setNew oldn ((1 <<< (b &&& 7)) % 2 ^ 32))))
    (hboundp : ro + (prev >>> 3) + 1 ≤ R.length)
    (hcellp : Cell R (ro + (prev >>> 3)) 1 oldp)
    (hboundb : ro + (b >>> 3) + 1 ≤ R1.length)
    (hcellb : Cell R1 (ro + (b >>> 3)) 1 oldn) :
    ∀ fuel start blk,
      (∀ j < fuel, iterN (nxtCell N no) j start ≠ prev) →
      (∀ j < fuel, iterN (nxtCell N no) j start ≠ b) →
      scanRingC N R2 P no ro po prev pp pc pn wind eps fuel start blk =
      scanRingC N R P no ro po prev pp pc pn wind eps fuel start blk := by
  intro fuel start blk havP havB
  have e1 : scanRingC N R1 P no ro po prev pp pc pn wind eps fuel start blk =
      scanRingC N R P no ro po prev pp pc pn wind eps fuel start blk :=
    scanRingC_reflex_write_at_avoided N R P no ro po prev pp pc pn wind eps
      R1 prev vp oldp hR1 hboundp hcellp fuel start blk havP
  have e2 : scanRingC N R2 P no ro po prev pp pc pn wind eps fuel start blk =
      scanRingC N R1 P no ro po prev pp pc pn wind eps fuel start blk :=
    scanRingC_reflex_write_at_avoided N R1 P no ro po prev pp pc pn wind eps
      R2 b vn oldn hR2 hboundb hcellb fuel start blk havB
  rw [e2, e1]

end Obj.C0
