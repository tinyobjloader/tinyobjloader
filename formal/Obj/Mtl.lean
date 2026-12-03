import Obj.ParseStream
/-!
# Pure `.mtl` loader core

The production `.mtl` parser is not part of the translated MiniC subset: it
uses arena allocation, dynamic vectors, floating-point scanning, and texture
option parsing.  This module isolates the order-sensitive core that determines
which material owns which `key value` line:

* `newmtl` finalizes the previous material and starts a new one;
* every other non-comment line is attached to the current material;
* lines before the first `newmtl`, comments, and empty lines are ignored.

Payload values stay abstract byte slices.  Typed fields (`Kd`, `Ns`, ...) and
texture filenames can be decoded later without changing the grouping proof.
-/
namespace Obj

/-- One material in the pure `.mtl` core.  Values are the raw trimmed line
    remainder, exactly what the C parser interns for unknown parameters. -/
structure MtlMaterial where
  name : RawBytes
  params : List (RawBytes × RawBytes)
  deriving DecidableEq, Repr

/-- A classified `.mtl` line. -/
inductive MtlStmt where
  | newmtl (name : RawBytes)
  | param (key value : RawBytes)
  | ignore
  deriving DecidableEq, Repr

/-- The "rest of line" convention used by `newmtl` and unknown parameters:
    remaining tokens are joined with single spaces. -/
def mtlRest (ts : List RawBytes) : RawBytes :=
  List.intercalate [32] ts

/-- Classify one tokenized `.mtl` line. -/
def mtlStmt (ts : List RawBytes) : MtlStmt :=
  match ts with
  | [] => .ignore
  | k :: rest =>
      if k.head? = some 35 then .ignore
      else if k = kw "newmtl" then .newmtl (mtlRest rest)
      else if rest = [] then .ignore
      else .param k (mtlRest rest)

/-- Builder state: finalized materials followed by the material currently
    receiving parameters. -/
structure MtlState where
  done : List MtlMaterial
  current : Option MtlMaterial
  deriving DecidableEq, Repr

def MtlState.empty : MtlState := ⟨[], none⟩

/-- All materials, in `newmtl` order. -/
def MtlState.materials (s : MtlState) : List MtlMaterial :=
  s.done ++ s.current.toList

/-- Interpret one tokenized line. -/
def mtlStep (s : MtlState) (ts : List RawBytes) : MtlState :=
  match mtlStmt ts with
  | .ignore => s
  | .newmtl n =>
      { done := s.done ++ s.current.toList
        current := some { name := n, params := [] } }
  | .param k v =>
      match s.current with
      | none => s
      | some m => { s with current := some { m with params := m.params ++ [(k, v)] } }

/-- Interpret a tokenized `.mtl` file. -/
def decodeMtl (lines : List (List RawBytes)) : List MtlMaterial :=
  (lines.foldl mtlStep MtlState.empty).materials

/-- Decode a raw `.mtl` input using the same line/token splitting as the OBJ
    pure model. -/
def parseMtlBytes (input : RawBytes) : List MtlMaterial :=
  decodeMtl ((splitLines input).map tokens)

/-- Latest-value lookup for a parameter key. -/
def MtlMaterial.get? (m : MtlMaterial) (key : RawBytes) : Option RawBytes :=
  (m.params.reverse.find? (fun kv => kv.1 = key)).map Prod.snd

theorem mtlStep_ignore (s : MtlState) (ts : List RawBytes)
    (h : mtlStmt ts = .ignore) : mtlStep s ts = s := by
  simp [mtlStep, h]

theorem mtlStep_comment (s : MtlState) (k : RawBytes) (rest : List RawBytes)
    (h : k.head? = some 35) : mtlStep s (k :: rest) = s := by
  simp [mtlStep, mtlStmt, h]

theorem mtlStep_empty (s : MtlState) : mtlStep s [] = s := by
  simp [mtlStep, mtlStmt]

/-- A `newmtl` line finalizes the current material and starts an empty one. -/
theorem mtlStep_newmtl (s : MtlState) (name : RawBytes) :
    mtlStep s (kw "newmtl" :: name :: []) =
      { done := s.done ++ s.current.toList
        current := some { name := mtlRest (name :: []), params := [] } } := by
  have hhead : (kw "newmtl").head? ≠ some 35 := by decide
  simp [mtlStep, mtlStmt, hhead, mtlRest]

/-- A parameter line appends to the current material, preserving earlier
    parameters. -/
theorem mtlStep_param (s : MtlState) (m : MtlMaterial) (k v : RawBytes)
    (hc : s.current = some m) (hcomment : k.head? ≠ some 35)
    (hk : k ≠ kw "newmtl") :
    mtlStep s (k :: v :: []) =
      { s with current := some { m with params := m.params ++ [(k, v)] } } := by
  simp [mtlStmt, mtlStep, hc, hk, hcomment, mtlRest]

/-- Parameters before the first `newmtl` are ignored. -/
theorem mtlStep_param_before_newmtl (s : MtlState) (k v : RawBytes)
    (hc : s.current = none) (hcomment : k.head? ≠ some 35)
    (hk : k ≠ kw "newmtl") :
    mtlStep s (k :: v :: []) = s := by
  simp [mtlStep, mtlStmt, hc, hk, hcomment]

/-- New material starts with no parameters. -/
theorem mtlStep_newmtl_materials (s : MtlState) (n : RawBytes) :
    (mtlStep s (kw "newmtl" :: n :: [])).materials =
      s.materials ++ [{ name := mtlRest (n :: []), params := [] }] := by
  have hhead : (kw "newmtl").head? ≠ some 35 := by decide
  simp [mtlStep, mtlStmt, hhead, MtlState.materials, mtlRest, List.append_assoc]

/-- The material-name list is exactly the `newmtl` order (parameter lines do
    not change it).  This is the pure counterpart of the C `matmap`. -/
theorem mtlStep_param_names (s : MtlState) (m : MtlMaterial) (k v : RawBytes)
    (hc : s.current = some m) (hcomment : k.head? ≠ some 35)
    (hk : k ≠ kw "newmtl") :
    (mtlStep s (k :: v :: [])).materials.map MtlMaterial.name =
      s.materials.map MtlMaterial.name := by
  rw [mtlStep_param s m k v hc hcomment hk]
  simp [MtlState.materials, hc]

theorem mtlStep_newmtl_names (s : MtlState) (n : RawBytes) :
    (mtlStep s (kw "newmtl" :: n :: [])).materials.map MtlMaterial.name =
      s.materials.map MtlMaterial.name ++ [mtlRest (n :: [])] := by
  rw [mtlStep_newmtl_materials]
  simp

/-- The latest assignment wins in `get?`. -/
theorem MtlMaterial.get?_append (m : MtlMaterial) (kv : RawBytes × RawBytes) (key : RawBytes) :
    ({ m with params := m.params ++ [kv] }).get? key =
      if kv.1 = key then some kv.2 else m.get? key := by
  unfold MtlMaterial.get?
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil]
  by_cases h : kv.1 = key <;> simp [h]

/-- A newly started material has no parameter values yet. -/
theorem mtlStep_newmtl_get (s : MtlState) (n key : RawBytes) :
    let s' := mtlStep s (kw "newmtl" :: n :: [])
    ∀ m, s'.current = some m → m.get? key = none := by
  intro s' m hm
  dsimp only [s'] at hm
  rw [mtlStep_newmtl] at hm
  cases hm
  simp [MtlMaterial.get?]

/-- `decodeMtl` over an appended line. -/
theorem decodeMtl_append (lines : List (List RawBytes)) (ts : List RawBytes) :
    decodeMtl (lines ++ [ts]) =
      (mtlStep (lines.foldl mtlStep MtlState.empty) ts).materials := by
  simp [decodeMtl, List.foldl_append]

/-- Ignored lines do not affect decoded materials. -/
theorem decodeMtl_ignore_append (lines : List (List RawBytes)) (ts : List RawBytes)
    (h : mtlStmt ts = .ignore) :
    decodeMtl (lines ++ [ts]) = decodeMtl lines := by
  rw [decodeMtl_append]
  simp [mtlStep, h, decodeMtl]

/-- Comment and blank `.mtl` lines are semantically inert. -/
theorem decodeMtl_comment_append (lines : List (List RawBytes)) (k : RawBytes)
    (rest : List RawBytes) (h : k.head? = some 35) :
    decodeMtl (lines ++ [k :: rest]) = decodeMtl lines :=
  decodeMtl_ignore_append lines (k :: rest) (by simp [mtlStmt, h])

theorem decodeMtl_blank_append (lines : List (List RawBytes)) :
    decodeMtl (lines ++ [[]]) = decodeMtl lines :=
  decodeMtl_ignore_append lines [] (by simp [mtlStmt])

end Obj
