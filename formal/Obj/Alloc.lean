import Obj.Polygon

/-!
# Pure polygon buffer/allocator model

This models the C polygon path's buffer resolution and OOM cleanup without
claiming byte-level refinement. `TOBJ_TESS_OOM` is a result value, not a Lean
resource failure.
-/
namespace Obj

structure Allocator where
  alloc : Nat → Option Nat
  free : Nat → Unit

inductive BufferSource where
  | caller
  | stack
  | allocated
  deriving DecidableEq, Repr

structure BufferChoice where
  ptr : Nat
  source : BufferSource
  deriving DecidableEq, Repr

structure PolyAllocResult where
  result : TessResult
  outAlloc : Bool
  scratchAlloc : Bool
  deriving DecidableEq, Repr

/-- Resolve output and scratch buffers, including allocator OOM and cleanup. -/
def tessPolygonAlloc
    (n : Nat) (posOK : Bool) (tri : List Tri)
    (outCap needOut : Nat) (scratchCap needScratch : Nat)
    (stackOK : Bool) (a : Allocator) : PolyAllocResult :=
  if n < 3 then
    { result := tessPolygon n posOK true tri, outAlloc := false, scratchAlloc := false }
  else if !posOK then
    { result := tessPolygon n posOK true tri, outAlloc := false, scratchAlloc := false }
  else
    match if outCap ≥ needOut then some ({ ptr := 0, source := .caller } : BufferChoice)
          else (a.alloc needOut).map fun p => ({ ptr := p, source := .allocated } : BufferChoice) with
    | none =>
        { result := { TessResult.init with status := .oom },
          outAlloc := false, scratchAlloc := false }
    | some out =>
        match if scratchCap ≥ needScratch then some ({ ptr := 0, source := .caller } : BufferChoice)
              else if stackOK then some ({ ptr := 0, source := .stack } : BufferChoice)
              else (a.alloc needScratch).map fun p => ({ ptr := p, source := .allocated } : BufferChoice) with
        | none =>
            let _ := if out.source = .allocated then a.free out.ptr else ()
            { result := { TessResult.init with status := .oom },
              outAlloc := out.source = .allocated, scratchAlloc := false }
        | some scratch =>
            { result := tessPolygon n posOK true tri,
              outAlloc := out.source = .allocated,
              scratchAlloc := scratch.source = .allocated }

@[simp] theorem tessPolygonAlloc_invalid (n : Nat) (posOK : Bool) (tri : List Tri)
    (outCap needOut scratchCap needScratch : Nat) (stackOK : Bool) (a : Allocator)
    (h : n < 3) :
    (tessPolygonAlloc n posOK tri outCap needOut scratchCap needScratch stackOK a).result.status =
      .invalid := by
  simp [tessPolygonAlloc, h, tessPolygon]

@[simp] theorem tessPolygonAlloc_output_oom
    (n : Nat) (posOK : Bool) (tri : List Tri)
    (outCap needOut scratchCap needScratch : Nat) (stackOK : Bool) (a : Allocator)
    (h3 : 3 ≤ n) (hpos : posOK = true) (ho : outCap < needOut)
    (ha : a.alloc needOut = none) :
    (tessPolygonAlloc n posOK tri outCap needOut scratchCap needScratch stackOK a).result.status =
      .oom := by
  have hn : ¬ n < 3 := by omega
  have ho' : ¬ needOut ≤ outCap := by omega
  simp [tessPolygonAlloc, hn, hpos, ho', ha]

end Obj
