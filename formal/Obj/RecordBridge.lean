import Obj.Mesh
import Obj.Records

/-!
# Parser-to-record bridge

`parseObj` produces topology shapes. The C loader first produces a 112-byte
record stream. This module constructs the canonical record stream for a parsed
topology and exposes it to `decodeFullScene`.
-/
namespace Obj

/-- Stored OBJ index as the unsigned 32-bit representation used by records. -/
def idxRep (i : Int) : Nat := if i < 0 then 4294967295 else i.toNat

def cornerRec (c : Idx) : Rec :=
  { (default : Rec) with
    kind := RecKind.fc
    i0 := idxRep c.v
    i1 := idxRep c.t
    i2 := idxRep c.n }

def faceRec (arity : Nat) (sg : Nat) : Rec :=
  { (default : Rec) with
    kind := RecKind.f
    code := arity
    i0 := 1
    u1 := sg }

/-- Canonical corner and face records for one parsed shape. -/
def shapeRecords (s : Shape) : List Rec :=
  s.idx.map cornerRec ++
    (s.fv.zip s.sg).map (fun x => faceRec x.1 x.2)

def sceneRecords (ss : List Shape) : List Rec := ss.flatMap shapeRecords

end Obj
