import Obj.Mesh

/-!
# Pure OBJ extras: polylines and points

The shape parser models `v/vt/vn/f/g/o/s/usemtl`. This module extracts the
topology of `l` and `p` directives as well, using the same BOM, CR/LF,
tokenizer, and corner forms.
-/
namespace Obj

structure ExtrasState where
  vs : Nat := 0
  vts : Nat := 0
  vns : Nat := 0
  lines : List (List Idx) := []
  points : List Idx := []
  deriving DecidableEq, Repr

def extrasLine (st : ExtrasState) (ts : List RawBytes) : ExtrasState :=
  match ts with
  | [] => st
  | k :: rest =>
      if k = kw "v" then { st with vs := st.vs + 1 }
      else if k = kw "vt" then { st with vts := st.vts + 1 }
      else if k = kw "vn" then { st with vns := st.vns + 1 }
      else if k = kw "l" then
        let cs := rest.map fun tok => (parseCornerN tok st.vs st.vts st.vns).1
        if cs.length < 2 then st else { st with lines := st.lines ++ [cs] }
      else if k = kw "p" then
        match rest with
        | [] => st
        | tok :: _ =>
            let c := (parseCornerN tok st.vs st.vts st.vns).1
            { st with points := st.points ++ [c] }
      else st

def parseObjExtras (input : RawBytes) : ExtrasState :=
  ((splitLines (stripBOM input)).map tokens).foldl extrasLine {}

@[simp] theorem parseObjExtras_empty : parseObjExtras [] = {} := by
  decide

end Obj
