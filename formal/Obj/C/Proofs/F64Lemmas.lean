import Obj.C.Proofs.ObjTessEmit
namespace Obj.C.Proofs
open Obj.C Obj

/-! Generic `double` lemmas for refinement proofs: loads, indexing, and
    float operation evaluation. -/

/-! ### Loading a `double` out of a byte block -/

/-- A `double` at byte offset `o` reads back as its bit pattern, given the eight
    bytes there are `encodeLE 8 bits` and `bits` fits in 64 bits. -/
theorem load_f64_at (m : Mem) (b o : Nat) (blk : Block) (bits : Nat)
    (hm : m b = some blk) (hbits : bits < 2 ^ 64)
    (hbytes : (blk.drop o).take 8 = encodeLE 8 bits) :
    load m .f64 (.ptr b o) = .ok (.f64 bits) := by
  have hlen : (encodeLE 8 bits).length = 8 := encodeLE_length 8 bits
  have ho : o + 8 ≤ blk.length := by
    have h2 : (blk.drop o).length = blk.length - o := List.length_drop
    have h4 : 8 ≤ (blk.drop o).length := by
      have h5 : (List.take 8 (blk.drop o)).length = 8 := by rw [hbytes, hlen]
      have h6 : (List.take 8 (blk.drop o)).length ≤ (blk.drop o).length :=
        List.length_take_le' 8 (blk.drop o)
      omega
    omega
  have hrb : readBytes m b o 8 = .ok (encodeLE 8 bits) := by
    simp only [readBytes, hm]
    rw [if_pos ho, hbytes]
  have hsz : Ty.size .f64 = 8 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hbits]
  rfl

/-- If the block is the concatenation of the chunks leading up to `pre`, the
    double at `pre.length` reads back as `bits`. -/
theorem load_f64_splice (m : Mem) (b : Nat) (pre post : Block) (bits : Nat)
    (hm : m b = some (pre ++ encodeLE 8 bits ++ post)) (hbits : bits < 2 ^ 64) :
    load m .f64 (.ptr b pre.length) = .ok (.f64 bits) := by
  have hlen : (encodeLE 8 bits).length = 8 := encodeLE_length 8 bits
  refine load_f64_at m b pre.length _ bits hm hbits ?_
  simp [List.drop_append, hlen]

/-! ### Indexing a `double` array -/

/-- `p[0]` where `p` is a `double *`: the address is `p` itself. -/
theorem index_const0 (s : State) (b : Nat) (blk : Block) (v : Nat)
    (hv : EvE Gen.prog s (.var v) (.ptr b 0)) (hm : s.mem b = some blk) :
    EvE Gen.prog s (.index (.var v) (.const (.int ⟨32, true⟩ 0)) 8) (.ptr b 0) := by
  apply EvE.index hv (EvE.const _)
  have h1 : IntTy.toInt ⟨32, true⟩ 0 = 0 := by simp [IntTy.toInt]
  simp [ptrAdd, hm, h1]

/-- `p[1]` where `p` is a `double *`: the address is `p + 8`. -/
theorem index_const1 (s : State) (b : Nat) (blk : Block) (v : Nat)
    (hv : EvE Gen.prog s (.var v) (.ptr b 0)) (hm : s.mem b = some blk)
    (hb : 8 ≤ blk.length) :
    EvE Gen.prog s (.index (.var v) (.const (.int ⟨32, true⟩ 1)) 8) (.ptr b 8) := by
  apply EvE.index hv (EvE.const _)
  have h1 : IntTy.toInt ⟨32, true⟩ 1 = 1 := by simp [IntTy.toInt]
  simp [ptrAdd, hm, h1]
  omega

/-! ### Float operation evaluation -/

theorem evalBin_f64_sub (a b : Nat) :
    evalBin .sub (some ⟨64, false⟩) (.f64 a) (.f64 b) = .ok (.f64 (F64.subBits a b)) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

theorem evalBin_f64_mul (a b : Nat) :
    evalBin .mul (some ⟨64, false⟩) (.f64 a) (.f64 b) = .ok (.f64 (F64.mulBits a b)) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

theorem evalBin_f64_add (a b : Nat) :
    evalBin .add (some ⟨64, false⟩) (.f64 a) (.f64 b) = .ok (.f64 (F64.addBits a b)) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

theorem evalUn_f64_neg (a : Nat) :
    evalUn .neg ⟨64, false⟩ (.f64 a) = .ok (.f64 (F64.negBits a)) := by
  simp [evalUn]

end Obj.C.Proofs
