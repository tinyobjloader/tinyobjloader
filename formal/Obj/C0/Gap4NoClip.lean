import Obj.C0.EarDualFold

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! GAP 4: concrete non-degenerate no-clip witness. Unlike the degenerate
`raw = wind = eps = blocked = 0` case (which always clips), a nonzero raw value
that is not convex makes `clipDecision` return `(0,0)`, and `ear_mem_loop_dual`
then takes its no-clip branch. -/

def noClipRaw : Nat := Memory.f64Bits 1.0

theorem noClipRaw_not_degenerate : ¬ fle (dabsM noClipRaw) 0 := by decide

theorem noClipRaw_not_convex : ¬ fgt' (fmulBits 0 noClipRaw) 0 := by decide

theorem noClip_decision : (clipDecision noClipRaw 0 0 0).1 = 0 := by
  have h := clipDecision_noClip noClipRaw 0 0 0 noClipRaw_not_degenerate noClipRaw_not_convex
  simp [h]

theorem noClip_decision_full : clipDecision noClipRaw 0 0 0 = (0, 0) :=
  clipDecision_noClip noClipRaw 0 0 0 noClipRaw_not_degenerate noClipRaw_not_convex

/-- `noClipRaw` yields a no-clip bit in exactly `ear_mem_loop_dual`'s
`hclipEq` shape (`clip = Nat.lor deg (Nat.land convex (1 - blocked))`): with
`wind = eps = blocked = 0` and `raw = noClipRaw`, both `deg` and `convex` are
`0`, so `clip = 0`. -/
theorem noClip_clipbit :
    Nat.lor (if fle (dabsM noClipRaw) 0 then 1 else 0)
      (Nat.land (if fgt' (fmulBits 0 noClipRaw) 0 then 1 else 0) (1 - 0)) = 0 := by
  rw [if_neg noClipRaw_not_degenerate, if_neg noClipRaw_not_convex]; rfl

/-- `noClip_clipbit`, in `ear_mem_loop_dual`'s `hclip01` (`clip = 0 ∨ clip = 1`)
shape. -/
theorem noClip_clipbit01 :
    Nat.lor (if fle (dabsM noClipRaw) 0 then 1 else 0)
      (Nat.land (if fgt' (fmulBits 0 noClipRaw) 0 then 1 else 0) (1 - 0)) = 0 ∨
    Nat.lor (if fle (dabsM noClipRaw) 0 then 1 else 0)
      (Nat.land (if fgt' (fmulBits 0 noClipRaw) 0 then 1 else 0) (1 - 0)) = 1 :=
  Or.inl noClip_clipbit

/-- For `noClipRaw` with `wind = eps = 0`, `deg = 0`. -/
theorem noClip_hdeg : (if fle (dabsM noClipRaw) 0 then 1 else 0) = 0 :=
  if_neg noClipRaw_not_degenerate

/-- For `noClipRaw` with `wind = eps = 0`, `convex = 0`. -/
theorem noClip_hconv : (if fgt' (fmulBits 0 noClipRaw) 0 then 1 else 0) = 0 :=
  if_neg noClipRaw_not_convex

/-- `ear_mem_loop_dual`'s `hrawEq` (`raw = earRaw P2 p2o prev cur b`) for
`raw = noClipRaw`, reduced to p2d facts: `px=py=cy=nx=0`, `cx=ny=noClipRaw`. -/
theorem noClip_hrawEq_reduce (P : Block) (po prev cur next : Nat)
    (hpx : pf64d P po (prev*16) = 0) (hpy : pf64d P po (prev*16+8) = 0)
    (hcx : pf64d P po (cur*16) = noClipRaw) (hcy : pf64d P po (cur*16+8) = 0)
    (hnx : pf64d P po (next*16) = 0) (hny : pf64d P po (next*16+8) = noClipRaw) :
    noClipRaw = earRaw P po prev cur next := by
  unfold earRaw orient2d
  rw [hpx, hpy, hcx, hcy, hnx, hny]
  decide

/-- Bundle of the pure no-clip facts for `noClipRaw` (`wind = eps = blocked = 0`):
`hclipEq`, `clip=0`, `deg=0`, `convex=0`, and the `hrawEq` reduction shape. -/
theorem noClip_full_pure (P : Block) (po prev cur next : Nat)
    (hpx : pf64d P po (prev*16) = 0) (hpy : pf64d P po (prev*16+8) = 0)
    (hcx : pf64d P po (cur*16) = noClipRaw) (hcy : pf64d P po (cur*16+8) = 0)
    (hnx : pf64d P po (next*16) = 0) (hny : pf64d P po (next*16+8) = noClipRaw) :
    (noClipRaw = earRaw P po prev cur next) ∧
    Nat.lor (if fle (dabsM noClipRaw) 0 then 1 else 0)
      (Nat.land (if fgt' (fmulBits 0 noClipRaw) 0 then 1 else 0) (1 - 0)) = 0 ∧
    (if fle (dabsM noClipRaw) 0 then 1 else 0) = 0 ∧
    (if fgt' (fmulBits 0 noClipRaw) 0 then 1 else 0) = 0 ∧
    clipDecision noClipRaw 0 0 0 = (0, 0) :=
  ⟨noClip_hrawEq_reduce P po prev cur next hpx hpy hcx hcy hnx hny,
   noClip_clipbit, noClip_hdeg, noClip_hconv, noClip_decision_full⟩

/-- `noClip_clipbit`, oriented for `ear_mem_loop_with_noclip`'s `hclipEq`
(`clip = …` with `clip = 0`): `0 = Nat.lor deg (Nat.land convex (1 - blocked))`. -/
theorem noClip_hclipEq :
    0 = Nat.lor (if fle (dabsM noClipRaw) 0 then 1 else 0)
      (Nat.land (if fgt' (fmulBits 0 noClipRaw) 0 then 1 else 0) (1 - 0)) :=
  noClip_clipbit.symm

/-- Corrected `hrawEq` reduction. The `orient2d` output equals `noClipRaw`;
no false requirement `pf64d@cur*16 = noClipRaw` (which would contaminate the
overlapping `pf64d@cur*16+8` read). `earRaw` is exactly `orient2d` over the
six `pf64d` reads, so `hrawEq` reduces to `horient`. -/
theorem noClip_hrawEq_orient (P : Block) (po prev cur next : Nat)
    (horient : orient2d
        (pf64d P po (prev*16)) (pf64d P po (prev*16+8))
        (pf64d P po (cur*16)) (pf64d P po (cur*16+8))
        (pf64d P po (next*16)) (pf64d P po (next*16+8)) = noClipRaw) :
    noClipRaw = earRaw P po prev cur next := by
  unfold earRaw; exact horient.symm

end Obj.C0
