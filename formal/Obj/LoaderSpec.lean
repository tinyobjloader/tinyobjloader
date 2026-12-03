/-
  Loader specification layer.

  This fixes the *target* of the end-to-end loader refinement independently of
  the C implementation.  The first milestone is topology-only: the output is
  the `Shape` list that `Obj.parseObj` produces (name, corner indices, face
  vertex counts, material ids, smoothing groups), exactly what `objdiff`
  compares.  Float payloads, material parameter payloads, vertex
  weights/colors, and free-form geometry are abstract.

  The C-side `SceneRel` (memory + `tobj_scene` layout) is added in L7; here we
  keep the pure topology relation so later stages have stable names.
-/
import Obj.Mesh
namespace Obj

/-- Loader resource limits (mirrors `tobj_caps`). -/
structure Caps where
  vertices : Nat
  faces : Nat
  arity : Nat
  lineBytes : Nat
  deriving Repr, DecidableEq

/-- Configuration of the modelled loader.  `parseFreeform` is fixed to `false`
    for the topology milestone; `tess` and `mats` are the same parameters the
    pure model takes. -/
structure LoadCfg where
  tess : List Idx → List Tri
  mats : List RawBytes
  triangulate : Bool
  caps : Caps
  parseFreeform : Bool := false

/-- The topology the loader must produce. -/
structure SceneTopology where
  shapes : List Shape
  deriving Repr

def SceneTopology.ofShapes (ss : List Shape) : SceneTopology := ⟨ss⟩

/-- Well-formedness needed by the topology milestone: no free-form parsing and
    a nonzero face arity cap. -/
def LoadCfg.WF (cfg : LoadCfg) : Prop :=
  cfg.parseFreeform = false ∧ 0 < cfg.caps.arity

/-- Pure loader specification: `parseObj` under the modelled subset.  Error
    paths for caps/alloc are added when the C entry point is refined (L7);
    at this layer the only excluded mode is free-form. -/
def loadObjSpec (cfg : LoadCfg) (input : RawBytes) : Except String SceneTopology :=
  if cfg.parseFreeform then .error "free-form geometry is outside the model"
  else .ok (SceneTopology.ofShapes (parseObj cfg.tess cfg.mats cfg.triangulate input))

theorem loadObjSpec_ok (cfg : LoadCfg) (input : RawBytes) (hff : cfg.parseFreeform = false) :
    loadObjSpec cfg input = .ok (SceneTopology.ofShapes (parseObj cfg.tess cfg.mats cfg.triangulate input)) := by
  simp [loadObjSpec, hff]

/-- Topology-level output relation used by the first end-to-end theorem. -/
def SceneRel (scene : SceneTopology) (shapes : List Shape) : Prop :=
  scene.shapes = shapes

/-- The specification agrees with the pure model on the modelled subset. -/
theorem loadObjSpec_eq_parseObj (cfg : LoadCfg) (input : RawBytes) (h : cfg.WF) :
    ∃ scene, loadObjSpec cfg input = .ok scene ∧
      SceneRel scene (parseObj cfg.tess cfg.mats cfg.triangulate input) := by
  obtain ⟨hff, -⟩ := h
  refine ⟨SceneTopology.ofShapes (parseObj cfg.tess cfg.mats cfg.triangulate input),
    loadObjSpec_ok cfg input hff, rfl⟩

end Obj
