import Obj.C0.EarSetReflex
import Obj.C0.EarPointInTri

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-- The reflex byte only depends on the byte index `r >>> 3`. -/
theorem reflexByte_byte_congr (R : Block) (ro q i : Nat) (h : q >>> 3 = i >>> 3) :
    reflexByte R ro q = reflexByte R ro i := by
  unfold reflexByte
  rw [h]

/-- Writing one reflex bit leaves the reflex-byte read at every *other* byte
index unchanged. -/
theorem reflexByte_splice_other (R : Block) (ro i q new : Nat)
    (hbound : ro + (i >>> 3) + 1 ≤ R.length)
    (hne : q >>> 3 ≠ i >>> 3) :
    reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro q = reflexByte R ro q := by
  unfold reflexByte
  have hlen : (encodeLE 1 new).length = 1 := encodeLE_length 1 new
  have hb : ro + (i >>> 3) + (encodeLE 1 new).length ≤ R.length := by
    simpa [hlen] using hbound
  have hdisj : ro + (q >>> 3) + 1 ≤ ro + (i >>> 3) ∨
      ro + (i >>> 3) + (encodeLE 1 new).length ≤ ro + (q >>> 3) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; omega
    · right; omega
  rcases hdisj with hlt | hgt
  · rw [read_prefix R (ro + (i >>> 3)) (encodeLE 1 new) hb (ro + (q >>> 3)) 1 (by simpa using hlt)]
  · rw [read_suffix R (ro + (i >>> 3)) (encodeLE 1 new) hb (ro + (q >>> 3)) 1 (by simpa using hgt)]

/-- The scan's 0/1 reflex-bit invariant is preserved by writing one reflex bit. -/
theorem hbit01_setReflex (R : Block) (ro i new : Nat)
    (hbound : ro + (i >>> 3) + 1 ≤ R.length) (hnew : new < 256)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1) :
    ∀ q, (reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro q >>> (q &&& 7)) % 2 = 0 ∨
         (reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro q >>> (q &&& 7)) % 2 = 1 := by
  intro q
  by_cases hq : q >>> 3 = i >>> 3
  · have hqi : reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro q =
        reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro i :=
      reflexByte_byte_congr _ ro q i hq
    have hrb : reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro i = new := by
      simpa [reflexByte, setReflexByte] using
        setReflexByte_splice_one R ro i new hbound hnew
    rw [hqi, hrb]
    have hlt : (new >>> (q &&& 7)) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  · rw [reflexByte_splice_other R ro i q new hbound hq]
    exact hbit01 q


/-- The scan's reflex-bit read at `q` is unchanged by a reflex write at a
different byte. -/
theorem reflexBit_splice_other (R : Block) (ro i q new : Nat)
    (hbound : ro + (i >>> 3) + 1 ≤ R.length)
    (hne : q >>> 3 ≠ i >>> 3) :
    ((reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 new)) ro q) >>> (q &&& 7)) % 2 =
      ((reflexByte R ro q) >>> (q &&& 7)) % 2 := by
  rw [reflexByte_splice_other R ro i q new hbound hne]


/-- `u8.wrap` always lands in `[0,256)`. -/
theorem u8_wrap_lt (z : Int) : IntTy.u8.wrap z < 256 := by
  unfold IntTy.wrap IntTy.u8 IntTy.modulus
  have hp : (0 : Int) < (2 ^ 8 : Int) := by decide
  have h1 : 0 ≤ z % (2 ^ 8 : Int) := Int.emod_nonneg _ (by omega)
  have h2 : z % (2 ^ 8 : Int) < (2 ^ 8 : Int) := Int.emod_lt_of_pos _ hp
  have h3 : ((z % (2 ^ 8 : Int)).toNat : Int) = z % (2 ^ 8 : Int) :=
    Int.toNat_of_nonneg h1
  have h4 : ((z % (2 ^ 8 : Int)).toNat : Int) < (2 ^ 8 : Int) := by
    rw [h3]; exact h2
  exact_mod_cast h4

theorem setNew_lt (old mask : Nat) : setNew old mask < 256 := by
  unfold setNew
  exact u8_wrap_lt _

theorem clearNew_lt (old mask : Nat) : clearNew old mask < 256 := by
  unfold clearNew
  exact u8_wrap_lt _


/-- Bit extraction as a `testBit` guard (used to transport reflex bits across
reflex-array writes). -/
theorem bit_of_testBit (x j : Nat) : (x >>> j) % 2 = if x.testBit j then 1 else 0 := by
  have h : x.testBit j = decide ((x >>> j) % 2 = 1) := by
    simp [Nat.testBit]
  rw [h]
  have hlt : (x >>> j) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hc : (x >>> j) % 2 = 1
  · simp [hc]
  · have : (x >>> j) % 2 = 0 := by omega
    simp [this]


theorem u8_wrap_eq (n : Nat) : IntTy.u8.wrap ((n : Nat) : Int) = n % 256 := by
  unfold IntTy.wrap IntTy.u8 IntTy.modulus
  rw [Int.toNat_emod (by exact_mod_cast Nat.zero_le n) (by decide)]
  simp [Int.toNat_natCast]

theorem setNew_eq (old mask : Nat) : setNew old mask = (old ||| mask) % 256 := by
  unfold setNew
  exact u8_wrap_eq _

theorem clearNew_eq (old mask : Nat) : clearNew old mask = (old &&& (mask ^^^ 255)) % 256 := by
  unfold clearNew
  exact u8_wrap_eq _


theorem shift_mask_eq (b : Nat) (hb : b ≤ 7) : (1 <<< b) % 2 ^ 32 = 2 ^ b := by
  have hlt : 2 ^ b < 2 ^ 32 := by
    calc 2 ^ b ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hb
      _ < 2 ^ 32 := by decide
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]

/-- A positive reflex write changes only the bit at `i &&& 7`. -/
theorem setNew_bit_other (old i q : Nat) (hq8 : q < 8) (hb : q ≠ i &&& 7) :
    (setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)).testBit q = old.testBit q := by
  rw [setNew_eq]
  have hm : (1 <<< (i &&& 7)) % 2 ^ 32 = 2 ^ (i &&& 7) := by
    have hlt : 2 ^ (i &&& 7) < 2 ^ 32 := by
      have hk : i &&& 7 ≤ 7 := Nat.and_le_right
      calc 2 ^ (i &&& 7) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hk
        _ < 2 ^ 32 := by decide
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  rw [hm]
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp only [hq8, decide_true, Bool.true_and]
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  rw [decide_eq_false (by omega : ¬ (i &&& 7 = q))]
  simp


/-- A clear reflex write changes only the bit at `i &&& 7`. -/
theorem clearNew_bit_other (old i q : Nat) (hq8 : q < 8) (hb : q ≠ i &&& 7) :
    (clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)).testBit q = old.testBit q := by
  rw [clearNew_eq]
  rw [shift_mask_eq (i &&& 7) (Nat.and_le_right)]
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp only [hq8, decide_true, Bool.true_and]
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  simp only [hq8, decide_true]
  rw [decide_eq_false (by omega : ¬ (i &&& 7 = q))]
  simp



theorem nat_byte_repr (q : Nat) : q = 8 * (q >>> 3) + (q &&& 7) := by
  have hdiv : q >>> 3 = q / 8 := by
    rw [Nat.shiftRight_eq_div_pow]
  have hmod : q &&& 7 = q % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod q 3
  rw [hdiv, hmod]
  exact (Nat.div_add_mod q 8).symm

/-- Writing the reflex bit of `i` leaves the scan's bit read at every `q ≠ i`
unchanged (both different-byte and same-byte cases). -/
theorem reflexBit_setReflex_other (R : Block) (ro i q v old : Nat)
    (hbound : ro + (i >>> 3) + 1 ≤ R.length)
    (hcell : Cell R (ro + (i >>> 3)) 1 old)
    (hq : q ≠ i) :
    ((reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1
        (if v = 0 then clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
         else setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)))) ro q) >>> (q &&& 7)) % 2 =
      ((reflexByte R ro q) >>> (q &&& 7)) % 2 := by
  by_cases hsame : q >>> 3 = i >>> 3
  · have hqbit : q &&& 7 ≠ i &&& 7 := by
      intro h
      apply hq
      have hq' := nat_byte_repr q
      have hi' := nat_byte_repr i
      rw [hq', hi', hsame, h]
    have hq8 : q &&& 7 < 8 := by
      have := Nat.and_le_right (n := q) (m := 7); omega
    have hold : reflexByte R ro q = old := by
      apply reflexByte_eq_of_cell
      simpa [hsame] using hcell
    let nv : Nat := if v = 0 then clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
                     else setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
    have hnlt : nv < 256 := by
      unfold nv
      by_cases hv : v = 0
      · rw [if_pos hv]; exact clearNew_lt _ _
      · rw [if_neg hv]; exact setNew_lt _ _
    have hnew : reflexByte (splice R (ro + (i >>> 3)) (encodeLE 1 nv)) ro q = nv := by
      have hb := setReflexByte_splice_one R ro i nv hbound hnlt
      simpa [reflexByte, setReflexByte, hsame] using hb
    have hb2 : (nv >>> (q &&& 7)) % 2 = (old >>> (q &&& 7)) % 2 := by
      rw [bit_of_testBit, bit_of_testBit]
      unfold nv
      by_cases hv : v = 0
      · rw [if_pos hv]
        rw [clearNew_bit_other old i (q &&& 7) hq8 hqbit]
      · rw [if_neg hv]
        rw [setNew_bit_other old i (q &&& 7) hq8 hqbit]
    rw [show (if v = 0 then clearNew old ((1 <<< (i &&& 7)) % 2 ^ 32)
         else setNew old ((1 <<< (i &&& 7)) % 2 ^ 32)) = nv from rfl, hnew, hold, hb2]
  · exact reflexBit_splice_other R ro i q _ hbound hsame

end Obj.C0
