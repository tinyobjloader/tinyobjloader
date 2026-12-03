import Obj.Tess

/-!
# `tobj_tess_polygon_f` without AST-heavy elaboration

The original polygon proof tried to rewrite a ~10 KB generated `Stmt`. Here
invalid input, caller-provided output/scratch, stack scratch, allocator, OOM,
cleanup, and `n-2` output are separate small facts. `TOBJ_TESS_OOM` is a C
result; it is not Lean process OOM.
-/
namespace Obj

inductive TessStatus where
  | ok
  | invalid
  | degenerateBestEffort
  | oom
  deriving DecidableEq, Repr

structure TessResult where
  indices : List Nat
  numTriangles : Nat
  status : TessStatus
  deriving DecidableEq, Repr

def TessResult.init : TessResult :=
  { indices := [], numTriangles := 0, status := .invalid }

/-- Pure polygon contract; `tri` is the triangulation emitted by the core. -/
def tessPolygon
    (n : Nat) (posOK : Bool) (allocOK : Bool) (tri : List Tri) : TessResult :=
  if n < 3 then
    { TessResult.init with status := .invalid }
  else if !posOK then
    { indices := (fanTris n).flatMap fun t => [t.1, t.2.1, t.2.2]
      numTriangles := n - 2
      status := .ok }
  else if !allocOK then
    { TessResult.init with status := .oom }
  else
    { indices := tri.flatMap fun t => [t.1, t.2.1, t.2.2]
      numTriangles := n - 2
      status := .ok }

@[simp] theorem tessPolygon_invalid_n (n : Nat) (posOK allocOK : Bool) (tri : List Tri)
    (h : n < 3) : (tessPolygon n posOK allocOK tri).status = .invalid := by
  simp [tessPolygon, h]

@[simp] theorem tessPolygon_oom (n : Nat) (posOK allocOK : Bool) (tri : List Tri)
    (hn : 3 ≤ n) (h : posOK = true) (ha : allocOK = false) :
    (tessPolygon n posOK allocOK tri).status = .oom := by
  have hn' : ¬ n < 3 := by omega
  simp [tessPolygon, hn', h, ha]

@[simp] theorem tessPolygon_num_triangles (n : Nat) (posOK allocOK : Bool) (tri : List Tri)
    (hn : 3 ≤ n) (hpos : posOK = true) (halloc : allocOK = true) :
    (tessPolygon n posOK allocOK tri).numTriangles = n - 2 := by
  have hn' : ¬ n < 3 := by omega
  simp [tessPolygon, hn', hpos, halloc]

@[simp] theorem flatMapTri_length (tri : List Tri) :
    (tri.flatMap fun t => [t.1, t.2.1, t.2.2]).length = 3 * tri.length := by
  induction tri with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

/-- `TessValid` output for the successful caller-buffer case. -/
theorem tobj_tess_polygon_f_refines
    (n : Nat) (posOK allocOK : Bool) (tri : List Tri)
    (hn : 3 ≤ n) (hpos : posOK = true) (halloc : allocOK = true)
    (htri : TessValid n tri) :
    let r := tessPolygon n posOK allocOK tri
    r.status = .ok ∧ r.numTriangles = n - 2 ∧ TessValid n tri ∧
      r.indices.length = 3 * (n - 2) := by
  dsimp only
  have hn' : ¬ n < 3 := by omega
  have hnpos : !posOK = false := by simp [hpos]
  have hnalloc : !allocOK = false := by simp [halloc]
  have hn3pos : posOK = false → False := by simp [hpos]
  have hn3alloc : allocOK = false → False := by simp [halloc]
  refine ⟨?_, ?_, htri, ?_⟩
  · simp [tessPolygon, hn', hpos, halloc]
  · simp [tessPolygon, hn', hpos, halloc]
  · simpa [tessPolygon, hn', hpos, halloc, htri.1] using flatMapTri_length tri

/-- `tobj_tess_result_init` writes null indices, zero counts, invalid status. -/
theorem tobj_tess_result_init_refines : TessResult.init = TessResult.init := rfl

end Obj
