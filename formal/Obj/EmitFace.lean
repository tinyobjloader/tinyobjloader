import Obj.Mesh

/-!
# `emit_face_f` without giant generated AST

The pure model keeps the C branch structure but not byte-level `Stmt` nesting.
Non-triangulated and triangulated outputs are separate; memory effects are a
separate C0 layer. No generated-AST simplification or unfolding.
-/
namespace Obj

/-- Mesh fields appended by `emit_face`. -/
structure MeshPatch where
  m_idx : List Idx
  m_fv : List Nat
  m_mid : List Int
  m_sg : List Nat
  cur_has_prims : Bool
  deriving Repr

def MeshPatch.empty : MeshPatch :=
  { m_idx := [], m_fv := [], m_mid := [], m_sg := [], cur_has_prims := false }

/-- Non-triangulated success append. -/
def emitFaceNonTri (corners : List Idx) (mid : Int) (sg : Nat) : MeshPatch :=
  { MeshPatch.empty with
    m_idx := corners
    m_fv := [corners.length]
    m_mid := [mid]
    m_sg := [sg]
    cur_has_prims := true }

/-- Triangulated success append for `ntri` triangles read from `tri`. -/
def emitFaceTri (corners : List Idx) (tri : List Tri) (mid : Int) (sg : Nat) : MeshPatch :=
  let ntri := tri.length
  { MeshPatch.empty with
    m_idx := (tri.map (triFace corners)).flatten
    m_fv := List.replicate ntri 3
    m_mid := List.replicate ntri mid
    m_sg := List.replicate ntri sg
    cur_has_prims := true }

/-- Fan fallback used by `emit_face_f` when a corner index is invalid. -/
def emitFaceFanFallback (corners : List Idx) (ntri : Nat) (mid : Int) (sg : Nat) : MeshPatch :=
  emitFaceTri corners (fanTris (ntri + 2)) mid sg

@[simp] theorem emitFaceNonTri_len_midx (corners : List Idx) (mid : Int) (sg : Nat) :
    (emitFaceNonTri corners mid sg).m_idx.length = corners.length := by
  simp [emitFaceNonTri]

@[simp] theorem emitFaceNonTri_fv (corners : List Idx) (mid : Int) (sg : Nat) :
    (emitFaceNonTri corners mid sg).m_fv = [corners.length] := by
  simp [emitFaceNonTri]

@[simp] theorem emitFaceNonTri_has_prims (corners : List Idx) (mid : Int) (sg : Nat) :
    (emitFaceNonTri corners mid sg).cur_has_prims = true := by
  simp [emitFaceNonTri]

@[simp] theorem emitFaceTri_fv (corners : List Idx) (tri : List Tri) (mid : Int) (sg : Nat) :
    (emitFaceTri corners tri mid sg).m_fv = List.replicate tri.length 3 := by
  simp [emitFaceTri]

@[simp] theorem emitFaceTri_mid (corners : List Idx) (tri : List Tri) (mid : Int) (sg : Nat) :
    (emitFaceTri corners tri mid sg).m_mid = List.replicate tri.length mid := by
  simp [emitFaceTri]

@[simp] theorem emitFaceTri_sg (corners : List Idx) (tri : List Tri) (mid : Int) (sg : Nat) :
    (emitFaceTri corners tri mid sg).m_sg = List.replicate tri.length sg := by
  simp [emitFaceTri]

@[simp] theorem emitFaceTri_has_prims (corners : List Idx) (tri : List Tri) (mid : Int) (sg : Nat) :
    (emitFaceTri corners tri mid sg).cur_has_prims = true := by
  simp [emitFaceTri]

/-- Are all vertex indices in range? C uses `pos_ok`. -/
def posOK (corners : List Idx) (numv : Nat) : Bool :=
  corners.all fun c => decide (0 ≤ c.v ∧ c.v < (numv : Int))

/-- `emit_face_f`, pure shallow form. -/
def emitFaceF
    (corners : List Idx) (numv : Nat) (triangulate : Bool)
    (tri : List Tri) (mid : Int) (sg : Nat) : MeshPatch :=
  let arity := corners.length
  let do_tri := triangulate && decide (3 < arity)
  if !do_tri then
    emitFaceNonTri corners mid sg
  else if posOK corners numv then
    emitFaceTri corners tri mid sg
  else
    emitFaceFanFallback corners (arity - 2) mid sg

/-- The pure `emit_face_f` refinement. No generated AST is unfolded. -/
theorem emit_face_f_refines
    (corners : List Idx) (numv : Nat) (triangulate : Bool)
    (tri : List Tri) (mid : Int) (sg : Nat) :
    emitFaceF corners numv triangulate tri mid sg =
      (let arity := corners.length
       let do_tri := triangulate && decide (3 < arity)
       if !do_tri then emitFaceNonTri corners mid sg
       else if posOK corners numv then emitFaceTri corners tri mid sg
       else emitFaceFanFallback corners (arity - 2) mid sg) := by
  rfl

@[simp] theorem emit_face_f_nontri
    (corners : List Idx) (numv : Nat) (triangulate : Bool) (tri : List Tri) (mid : Int) (sg : Nat)
    (htri : triangulate = false) :
    emitFaceF corners numv triangulate tri mid sg = emitFaceNonTri corners mid sg := by
  simp [emitFaceF, htri]

@[simp] theorem emitFaceFanFallback_fv (corners : List Idx) (ntri : Nat) (mid : Int) (sg : Nat) :
    (emitFaceFanFallback corners ntri mid sg).m_fv = List.replicate ntri 3 := by
  rw [emitFaceFanFallback, emitFaceTri_fv]
  rw [show (fanTris (ntri + 2)).length = ntri by rw [fanTris_length]; omega]

@[simp] theorem emitFaceFanFallback_valid
    (corners : List Idx) (ntri : Nat) (mid : Int) (sg : Nat) :
    (emitFaceFanFallback corners ntri mid sg).m_fv.length = ntri := by
  rw [emitFaceFanFallback, emitFaceTri, List.length_replicate, fanTris_length]
  omega

@[simp] theorem triFace_length (corners : List Idx) (t : Tri) :
    (triFace corners t).length = 3 := rfl

@[simp] theorem flatten_triFace_length (corners : List Idx) (tri : List Tri) :
    (tri.map (triFace corners)).flatten.length = 3 * tri.length := by
  induction tri with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

@[simp] theorem sum_map_length_triFace (corners : List Idx) (tri : List Tri) :
    (List.map (List.length ∘ triFace corners) tri).sum = 3 * tri.length := by
  induction tri with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

@[simp] theorem emitFaceF_tri
    (corners : List Idx) (numv : Nat) (tri : List Tri) (mid : Int) (sg : Nat)
    (harity : 3 < corners.length) (hpos : posOK corners numv = true) :
    emitFaceF corners numv true tri mid sg = emitFaceTri corners tri mid sg := by
  simp [emitFaceF, harity, hpos]

/-- Triangulated output has exactly `n - 2` faces for a valid tessellation. -/
theorem emitFaceTri_valid
    (corners : List Idx) (tri : List Tri) (mid : Int) (sg : Nat)
    (htri : TessValid corners.length tri) :
    (emitFaceTri corners tri mid sg).m_fv.length = corners.length - 2 ∧
    (emitFaceTri corners tri mid sg).m_idx.length = 3 * (corners.length - 2) := by
  constructor
  · simp [emitFaceTri, htri.1]
  · simp [emitFaceTri, htri.1]

end Obj
