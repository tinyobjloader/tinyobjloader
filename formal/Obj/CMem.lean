import Obj.FlatC

/-!
# Byte memory for C0

Small, explicit memory lemmas used by future C0 refinement. No generated AST
and no broad simplifier. The byte algebra is confined to this module.
-/
namespace Obj.C0

def decodeLE : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * decodeLE xs

def encodeLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n % 256).toUInt8 :: encodeLE k (n / 256)

@[simp] theorem encodeLE_length (k n : Nat) : (encodeLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encodeLE, ih]

theorem decodeLE_encodeLE (k n : Nat) : decodeLE (encodeLE k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [encodeLE, decodeLE, Nat.mod_one]
  | succ k ih =>
      simp only [encodeLE, decodeLE, ih]
      have h1 : ((n % 256).toUInt8).toNat = n % 256 := by
        simp [Nat.toUInt8]
      rw [h1, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

def splice (blk : Block) (o : Nat) (bs : Block) : Block :=
  blk.take o ++ bs ++ blk.drop (o + bs.length)

theorem splice_take_length (blk : Block) (o : Nat) (ho : o ≤ blk.length) :
    (blk.take o).length = o := by
  rw [List.length_take, Nat.min_eq_left ho]

theorem splice_length (blk : Block) (o : Nat) (bs : Block)
    (h : o + bs.length ≤ blk.length) : (splice blk o bs).length = blk.length := by
  have h1 := splice_take_length blk o (by omega)
  simp only [splice, List.length_append, List.length_drop, h1]
  omega

theorem splice_getElem? (blk : Block) (o : Nat) (bs : Block)
    (h : o + bs.length ≤ blk.length) (j : Nat) :
    (splice blk o bs)[j]? =
      (if j < o then blk[j]?
       else if j < o + bs.length then bs[j - o]?
       else blk[j]?) := by
  have h1 : (blk.take o).length = o := splice_take_length blk o (by omega)
  have h2 : (blk.take o ++ bs).length = o + bs.length := by simp [h1]
  have ho : o ≤ blk.length := by omega
  simp only [splice, List.getElem?_append, List.getElem?_drop, List.getElem?_take, h1, h2]
  by_cases c1 : j < o
  · simp only [show j < o + bs.length from by omega, c1, ite_true]
  · by_cases c2 : j < o + bs.length
    · simp only [c1, c2, ite_false, ite_true]
    · simp only [c1, c2, ite_false]
      congr 1
      omega

theorem splice_inside (blk : Block) (o : Nat) (bs : Block)
    (h : o + bs.length ≤ blk.length) :
    List.take bs.length ((splice blk o bs).drop o) = bs := by
  have h1 : (blk.take o).length = o := splice_take_length blk o (by omega)
  have hd : List.drop (blk.take o).length
      (blk.take o ++ (bs ++ List.drop (o + bs.length) blk))
      = bs ++ List.drop (o + bs.length) blk := List.drop_left
  rw [h1] at hd
  simp only [splice, List.append_assoc]
  rw [hd, List.take_left]

/-- Read `n` bytes at `[o, o+n)` of block `b`. -/
def readBytes (m : Mem) (b o n : Nat) : Res (List UInt8) :=
  match m b with
  | none => .ub
  | some blk => if o + n ≤ blk.length then .ok ((blk.drop o).take n) else .ub

/-- Write bytes at `[o, o+n)` of block `b`. -/
def writeBytes (m : Mem) (b o : Nat) (bs : Block) : Res Mem :=
  match m b with
  | none => .ub
  | some blk =>
    if o + bs.length ≤ blk.length then .ok (m.upd b (splice blk o bs))
    else .ub

theorem writeBytes_eq (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk)
    (bs : Block) (h : o + bs.length ≤ blk.length) :
    writeBytes m b o bs = .ok (m.upd b (splice blk o bs)) := by
  simp only [writeBytes, hm]
  rw [ite_eq_left h]

/-- A little-endian integer cell at `o`. -/
def Cell (blk : Block) (o k v : Nat) : Prop :=
  o + k ≤ blk.length ∧ (blk.drop o).take k = encodeLE k v ∧ v < 256 ^ k

theorem readBytes_cell (m : Mem) (b o k v : Nat) (blk : Block) (hm : m b = some blk)
    (hc : Cell blk o k v) : readBytes m b o k = .ok (encodeLE k v) := by
  obtain ⟨h1, h2, _⟩ := hc
  simp only [readBytes, hm]
  rw [ite_eq_left h1, h2]

theorem store_int (m : Mem) (b o v : Nat) (t : IntTy) (blk : Block) (hm : m b = some blk)
    (h : o + t.bytes ≤ blk.length) :
    writeBytes m b o (encodeLE t.bytes v) =
      .ok (m.upd b (splice blk o (encodeLE t.bytes v))) := by
  apply writeBytes_eq m b o blk hm
  simpa [encodeLE_length] using h

theorem read_prefix (blk : Block) (o : Nat) (bs : Block)
    (h : o + bs.length ≤ blk.length) (j n : Nat) (hj : j + n ≤ o) :
    List.take n ((splice blk o bs).drop j) = List.take n (blk.drop j) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ite_eq_left (by omega), splice_getElem? _ _ _ h, ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

theorem read_suffix (blk : Block) (o : Nat) (bs : Block)
    (h : o + bs.length ≤ blk.length) (j n : Nat) (hj : o + bs.length ≤ j) :
    List.take n ((splice blk o bs).drop j) = List.take n (blk.drop j) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ite_eq_left (by omega), splice_getElem? _ _ _ h, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

theorem cell_splice_same (blk : Block) (o k v : Nat)
    (h : o + k ≤ blk.length) (hv : v < 256 ^ k) :
    Cell (splice blk o (encodeLE k v)) o k v := by
  have hl : o + (encodeLE k v).length ≤ blk.length := by
    simpa [encodeLE_length] using h
  refine ⟨by rw [splice_length _ _ _ hl]; exact h, ?_, hv⟩
  have := splice_inside blk o (encodeLE k v) hl
  simpa using this

theorem cell_splice_other (blk : Block) (o : Nat) (bs : Block)
    (o' k' v' : Nat) (h : o + bs.length ≤ blk.length) (hc : Cell blk o' k' v')
    (hd : o' + k' ≤ o ∨ o + bs.length ≤ o') :
    Cell (splice blk o bs) o' k' v' := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨by rw [splice_length _ _ _ h]; exact h1, ?_, h3⟩
  rcases hd with hd | hd
  · rw [read_prefix blk o bs h o' k' hd]; exact h2
  · rw [read_suffix blk o bs h o' k' hd]; exact h2

/-- A one-byte cell at an in-bounds offset. -/
theorem bAt_cell (blk : Block) (o : Nat) (h : o < blk.length) :
    Cell blk o 1 ((blk.getD o 0).toNat) := by
  have hd : blk.drop o = blk[o] :: blk.drop (o + 1) := List.drop_eq_getElem_cons h
  have hg : (blk.getD o 0).toNat = blk[o].toNat := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hd, hg]
    simp only [List.take_succ_cons, List.take_zero, encodeLE]
    congr 1
    have := (blk[o]).toNat_lt
    rw [Nat.mod_eq_of_lt this]
    exact (UInt8.ofNat_toNat).symm
  · rw [hg]
    have := (blk[o]).toNat_lt
    simpa using this

end Obj.C0

namespace Obj.C0

/-- Little-endian decoding of a byte list stays below the representable range. -/
theorem decodeLE_lt (bs : List UInt8) : decodeLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decodeLE]
  | cons b bs ih =>
      simp only [List.length_cons, decodeLE]
      have hb : b.toNat < 256 := b.toNat_lt
      have hp : 0 < 256 ^ bs.length := Nat.pow_pos (a := 256) (n := bs.length) (by decide)
      rw [Nat.pow_succ]
      omega

/-- `encodeLE` is a left inverse of `decodeLE` for lists of the right length. -/
theorem encodeLE_decodeLE (k : Nat) (bs : List UInt8) (h : bs.length = k) :
    encodeLE k (decodeLE bs) = bs := by
  induction bs generalizing k with
  | nil => cases k <;> simp_all [encodeLE]
  | cons b bs ih =>
      cases k with
      | zero => simp at h
      | succ k =>
          simp only [List.length_cons] at h
          have hk : bs.length = k := by omega
          simp [encodeLE, decodeLE]
          rw [Nat.add_mul_div_left]
          · rw [Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add, ih k hk]
          · decide

end Obj.C0
