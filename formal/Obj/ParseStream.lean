/-
  Streaming / array-style parse model for large `.obj` files.

  The specification `Obj.parseObj` (`Obj/Mesh.lean`) appends to the payload
  lists (`vs ++ [rest]`) and to the current shape's accumulators for every line
  and face.  That is quadratic and, on the 55/74 MB corpus models, does not
  finish.  This module keeps the same tokenizer/face semantics but:

  * uses a tail-recursive splitter (`splitByTR`/`splitLinesTR`);
  * tracks only the *counts* of `v`/`vt`/`vn` payloads (the model never reads
    their contents, only their lengths);
  * accumulates `idx`/`fv`/`mid`/`sg` in reverse and reverses once at
    `finalize`.

  `parseObjF_eq` proves the output equals `Obj.parseObj` exactly.
-/
import Obj.Mesh
namespace Obj

/-! ### Tail-recursive line splitting -/

def splitByGo (p : Nat → Bool) : List Nat → List Nat → List (List Nat) → List (List Nat)
  | [], cur, acc => cur.reverse :: acc
  | c :: rest, cur, acc =>
      if p c then splitByGo p rest [] (cur.reverse :: acc)
      else splitByGo p rest (c :: cur) acc

def splitByTR (p : Nat → Bool) (bs : List Nat) : List (List Nat) :=
  (splitByGo p bs [] []).reverse

theorem splitBy_nosep' (p : Nat → Bool) (l : List Nat) (hl : ∀ c ∈ l, p c = false) :
    splitBy p l = [l] := by
  have := splitBy_nosep p l [] [] hl
  simpa [splitBy] using this

theorem splitByGo_spec (p : Nat → Bool) (bs cur : List Nat) (acc : List (List Nat))
    (hcur : ∀ c ∈ cur, p c = false) :
    splitByGo p bs cur acc = (splitBy p (cur.reverse ++ bs)).reverse ++ acc := by
  induction bs generalizing cur acc with
  | nil =>
    simp only [splitByGo, List.append_nil]
    rw [splitBy_nosep' p cur.reverse (by simpa using hcur)]
    simp
  | cons c rest ih =>
    simp only [splitByGo]
    by_cases hc : p c = true
    · simp only [ite_eq_left hc]
      rw [ih [] (cur.reverse :: acc) (by simp)]
      rw [splitBy_append_sep p cur.reverse rest c (by simpa using hcur) hc]
      simp [List.reverse_cons, List.append_assoc]
    · have hcf : p c = false := by simpa using hc
      simp only [hcf]
      rw [ih (c :: cur) acc (by
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hcf
        · exact hcur x hx)]
      congr 1
      rw [List.reverse_cons]
      simp [List.append_assoc]

theorem splitByTR_eq (p : Nat → Bool) (bs : List Nat) : splitByTR p bs = splitBy p bs := by
  unfold splitByTR
  rw [splitByGo_spec p bs [] [] (by simp)]
  simp

def splitLinesTR (bs : RawBytes) : List RawBytes :=
  (splitByTR (fun c => c == 10) bs).map stripCR

theorem splitLinesTR_eq (bs : RawBytes) : splitLinesTR bs = splitLines bs := by
  simp [splitLinesTR, splitLines, splitByTR_eq]

/-! ### Fast builder -/

structure FB where
  nv : Nat
  nt : Nat
  nn : Nat
  shapes : List Shape
  idxR : List Idx
  fvR : List Nat
  midR : List Int
  sgR : List Nat
  name : RawBytes
  curMat : Int
  curSg : Nat
  mats : List RawBytes
  tri : Bool
  deriving Repr

def FB.init (mats : List RawBytes) (tri : Bool) : FB :=
  ⟨0, 0, 0, [], [], [], [], [], [], -1, 0, mats, tri⟩

def FB.shapeOf (fb : FB) : Shape :=
  { name := fb.name
    idx := fb.idxR.reverse
    fv := fb.fvR.reverse
    mid := fb.midR.reverse
    sg := fb.sgR.reverse }

def fbAddFace (fb : FB) (f : List Idx) : FB :=
  { fb with
    idxR := f.reverse ++ fb.idxR
    fvR := f.length :: fb.fvR
    midR := fb.curMat :: fb.midR
    sgR := fb.curSg :: fb.sgR }

def fbEmitFace (tess : List Idx → List Tri) (fb : FB) (cs : List Idx) : FB :=
  if fb.tri && decide (3 < cs.length) then
    let posOk := cs.all fun c => decide (0 ≤ c.v ∧ c.v < (fb.nv : Int))
    let tris := if posOk then tess cs else fanTris cs.length
    (tris.map (triFace cs)).foldl fbAddFace fb
  else fbAddFace fb cs

def fbHandleF (tess : List Idx → List Tri) (fb : FB) (ts : List RawBytes) : FB :=
  let cs := ts.map fun tok =>
    (parseCornerN tok fb.nv fb.nt fb.nn).1
  if cs.length < 3 then fb else fbEmitFace tess fb cs

def fbFinalize (fb : FB) : FB :=
  if fb.fvR.isEmpty then fb
  else { fb with
    shapes := fb.shapes ++ [fb.shapeOf]
    idxR := [], fvR := [], midR := [], sgR := [] }

def fbParseTokens (tess : List Idx → List Tri) (fb : FB) (ts : List RawBytes) : FB :=
  match ts with
  | [] => fb
  | k :: rest =>
    if k = kw "v" then { fb with nv := fb.nv + 1 }
    else if k = kw "vn" then { fb with nn := fb.nn + 1 }
    else if k = kw "vt" then { fb with nt := fb.nt + 1 }
    else if k = kw "f" then fbHandleF tess fb rest
    else if k = kw "g" || k = kw "o" then
      let fb' := fbFinalize fb
      { fb' with name := List.intercalate [32] rest }
    else if k = kw "s" then
      match rest with
      | [] => fb
      | _ => { fb with curSg := parseSg rest }
    else if k = kw "usemtl" then
      { fb with curMat :=
        ((fb.mats.findIdx? (· = List.intercalate [32] rest)).map Int.ofNat).getD (-1) }
    else fb

@[simp] theorem fbParseTokens_s_nil (tess : List Idx → List Tri) (fb : FB) :
    fbParseTokens tess fb (kw "s" :: []) = fb := rfl

@[simp] theorem parseTokens_s_nil (tess : List Idx → List Tri) (b : Builder) :
    parseTokens tess b (kw "s" :: []) = b := rfl

def parseObjF (tess : List Idx → List Tri) (mats : List RawBytes) (triangulate : Bool)
    (input : RawBytes) : List Shape :=
  let fb := ((splitLinesTR (stripBOM input)).map tokens).foldl (fbParseTokens tess)
    (FB.init mats triangulate)
  (fbFinalize fb).shapes

/-! ### Equivalence with the specification -/

def Sim (fb : FB) (b : Builder) : Prop :=
  fb.nv = b.vs ∧ fb.nt = b.vts ∧ fb.nn = b.vns ∧
  b.cur.idx = fb.idxR.reverse ∧ b.cur.fv = fb.fvR.reverse ∧
  b.cur.mid = fb.midR.reverse ∧ b.cur.sg = fb.sgR.reverse ∧
  b.cur.name = fb.name ∧ fb.shapes = b.shapes ∧
  fb.curMat = b.curMat ∧ fb.curSg = b.curSg ∧ fb.mats = b.mats ∧
  fb.tri = b.triangulate

theorem Sim.init (mats : List RawBytes) (tri : Bool) :
    Sim (FB.init mats tri) (Builder.init mats tri) := by
  repeat' constructor <;> simp [FB.init, Builder.init, Shape.empty]

theorem Sim.addFace_sim (fb : FB) (b : Builder) (f : List Idx) (h : Sim fb b) :
    Sim (fbAddFace fb f) (addFace b f) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  repeat' constructor <;>
    simp [fbAddFace, addFace, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,
      List.reverse_append, List.reverse_cons]

theorem Sim.foldl_addFace_sim (l : List (List Idx)) (fb : FB) (b : Builder) (h : Sim fb b) :
    Sim (l.foldl fbAddFace fb) (l.foldl addFace b) := by
  induction l generalizing fb b with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (Sim.addFace_sim _ _ _ h)

theorem Sim.emitFace_sim (tess : List Idx → List Tri) (fb : FB) (b : Builder) (cs : List Idx)
    (h : Sim fb b) : Sim (fbEmitFace tess fb cs) (emitFace tess b cs) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  unfold fbEmitFace emitFace
  rw [h1, h13]
  by_cases hc : b.triangulate && decide (3 < cs.length)
  · simp only [hc]
    exact Sim.foldl_addFace_sim _ _ _ ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  · simp only [hc]
    exact Sim.addFace_sim _ _ _ ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩

theorem Sim.handleF_sim (tess : List Idx → List Tri) (fb : FB) (b : Builder) (ts : List RawBytes)
    (h : Sim fb b) : Sim (fbHandleF tess fb ts) (handleF tess b ts) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  unfold fbHandleF handleF
  rw [← h1, ← h2, ← h3]
  dsimp only
  by_cases hc : (ts.map fun tok => (parseCornerN tok fb.nv fb.nt fb.nn).1).length < 3
  · simp only [hc, ite_true]
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  · simp only [hc, ite_false]
    exact Sim.emitFace_sim tess fb b _ ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩

theorem Sim.finalize_sim (fb : FB) (b : Builder) (h : Sim fb b) :
    Sim (fbFinalize fb) (finalize b) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  rcases b with ⟨vs,vts,vns,shapes,cur,cm,csg,mats,tri⟩
  rcases cur with ⟨nm,ix,fv,md,sg⟩
  simp only at h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  unfold fbFinalize finalize
  have hce : fv.isEmpty = fb.fvR.isEmpty := by
    rw [h5, List.isEmpty_reverse]
  rw [hce]
  by_cases he : fb.fvR.isEmpty = true
  · rw [ite_eq_left he, ite_eq_left he]
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  · rw [ite_eq_right he, ite_eq_right he]
    repeat' constructor <;>
      simp [FB.shapeOf, Shape.empty, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]

theorem Sim.setName (fb : FB) (b : Builder) (n : RawBytes) (h : Sim fb b) :
    Sim { fb with name := n } { b with cur := { b.cur with name := n } } := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  repeat' constructor <;> simp_all

theorem Sim.setSg (fb : FB) (b : Builder) (n : Nat) (h : Sim fb b) :
    Sim { fb with curSg := n } { b with curSg := n } := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  repeat' constructor <;> simp_all

theorem Sim.setMat (fb : FB) (b : Builder) (n : Int) (h : Sim fb b) :
    Sim { fb with curMat := n } { b with curMat := n } := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  repeat' constructor <;> simp_all

theorem Sim.addV (fb : FB) (b : Builder) (_rest : List RawBytes) (h : Sim fb b) :
    Sim { fb with nv := fb.nv + 1 } { b with vs := b.vs + 1 } := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  repeat' constructor <;> simp_all

theorem Sim.addVn (fb : FB) (b : Builder) (_rest : List RawBytes) (h : Sim fb b) :
    Sim { fb with nn := fb.nn + 1 } { b with vns := b.vns + 1 } := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  repeat' constructor <;> simp_all

theorem Sim.addVt (fb : FB) (b : Builder) (_rest : List RawBytes) (h : Sim fb b) :
    Sim { fb with nt := fb.nt + 1 } { b with vts := b.vts + 1 } := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  repeat' constructor <;> simp_all

theorem Sim.parseTokens_sim (tess : List Idx → List Tri) (fb : FB) (b : Builder) (ts : List RawBytes)
    (h : Sim fb b) : Sim (fbParseTokens tess fb ts) (parseTokens tess b ts) := by
  match ts with
  | [] => simpa [fbParseTokens, parseTokens] using h
  | k :: rest =>
    simp only [fbParseTokens, parseTokens]
    by_cases hv : k = kw "v"
    · simp only [hv, ite_true]
      exact Sim.addV fb b rest h
    · simp only [hv, ite_false]
      by_cases hn : k = kw "vn"
      · simp only [hn, ite_true]
        exact Sim.addVn fb b rest h
      · simp only [hn, ite_false]
        by_cases ht : k = kw "vt"
        · simp only [ht, ite_true]
          exact Sim.addVt fb b rest h
        · simp only [ht, ite_false]
          by_cases hf : k = kw "f"
          · simp only [hf, ite_true]
            exact Sim.handleF_sim tess fb b rest h
          · simp only [hf, ite_false]
            by_cases hg : k = kw "g" || k = kw "o"
            · simp only [hg, ite_true]
              exact Sim.setName _ _ _ (Sim.finalize_sim _ _ h)
            · simp only [hg]
              by_cases hs : k = kw "s"
              · simp only [hs, ite_true]
                cases rest with
                | nil => simpa [fbParseTokens_s_nil, parseTokens_s_nil] using h
                | cons _ _ => exact Sim.setSg _ _ _ h
              · simp only [hs, ite_false]
                by_cases hm : k = kw "usemtl"
                · simp only [hm, ite_true]
                  have h12 := h.2.2.2.2.2.2.2.2.2.2.2.1
                  exact h12 ▸ Sim.setMat _ _ _ h
                · simp only [hm, ite_false]
                  exact h

theorem Sim.foldl_parseTokens_sim (tess : List Idx → List Tri) (lines : List (List RawBytes))
    (fb : FB) (b : Builder) (h : Sim fb b) :
    Sim (lines.foldl (fbParseTokens tess) fb) (lines.foldl (parseTokens tess) b) := by
  induction lines generalizing fb b with
  | nil => simpa using h
  | cons l ls ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (Sim.parseTokens_sim tess fb b l h)

theorem parseObjF_eq (tess : List Idx → List Tri) (mats : List RawBytes) (triangulate : Bool)
    (input : RawBytes) :
    parseObjF tess mats triangulate input = parseObj tess mats triangulate input := by
  unfold parseObjF parseObj
  rw [splitLinesTR_eq]
  have h := Sim.foldl_parseTokens_sim tess ((splitLines (stripBOM input)).map tokens) _ _ (Sim.init mats triangulate)
  have hf := Sim.finalize_sim _ _ h
  rcases hf with ⟨-, -, -, -, -, -, -, -, hshapes, -⟩
  exact hshapes

end Obj
