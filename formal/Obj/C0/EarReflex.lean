import Obj.C0.EarRing

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

/-!
# run2d ear-clipping: reflex-bit mask lemmas

`tobj_tess_set_reflex` sets bit `i & 7` of byte `i >> 3` via
`byte |= 1u << (i & 7)`. These lemmas establish the bit-level effect: the mask
is a single in-range bit, setting it forces that bit to 1, and all other bits
of the byte are unchanged.
-/

def reflexMask (i : Nat) : Nat := (1 <<< (i &&& 7)) % 256

theorem reflexMask_lt (i : Nat) : reflexMask i < 256 := by
  unfold reflexMask
  exact Nat.mod_lt _ (by decide)

theorem reflexMask_eq (i : Nat) : reflexMask i = 1 <<< (i &&& 7) := by
  unfold reflexMask
  have hk : i &&& 7 ≤ 7 := by exact Nat.and_le_right
  rw [Nat.shiftLeft_eq]
  have hpow : 2 ^ (i &&& 7) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.mod_eq_of_lt (by omega : 1 * 2 ^ (i &&& 7) < 256)]

theorem reflexMask_bit (i : Nat) : Nat.testBit (reflexMask i) (i &&& 7) = true := by
  rw [reflexMask_eq, Nat.shiftLeft_eq]
  simp [Nat.testBit_two_pow]

theorem reflexMask_other_bit (i j : Nat) (hj : j ≠ i &&& 7) :
    Nat.testBit (reflexMask i) j = false := by
  rw [reflexMask_eq, Nat.shiftLeft_eq]
  simp [Nat.testBit_two_pow, Ne.symm hj]

theorem setReflexByte_set_bit (old i : Nat) :
    Nat.testBit (old ||| reflexMask i) (i &&& 7) = true := by
  simp [reflexMask_bit]

theorem setReflexByte_other_bit (old i j : Nat) (hj : j ≠ i &&& 7) :
    Nat.testBit (old ||| reflexMask i) j = Nat.testBit old j := by
  simp [reflexMask_other_bit i j hj]

end Obj.C0
