/-!
# Full-scene record stream

The C core emits 112-byte records. This module defines the pure record
shape and a single left fold that decodes them into the full scene. It has no
C memory or generated AST.
-/
namespace Obj

structure Rec where
  kind : Nat
  code : Nat
  i0 : Nat
  i1 : Nat
  i2 : Nat
  u0 : Nat
  u1 : Nat
  u2 : Nat
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  d6 : Nat
  d7 : Nat
  deriving DecidableEq, Repr, Inhabited

namespace RecKind
def v : Nat := 1
def vt : Nat := 2
def vn : Nat := 3
def fc : Nat := 4
def f : Nat := 5
def lc : Nat := 6
def l : Nat := 7
def pc : Nat := 8
def seg : Nat := 9
def ev : Nat := 10
def w : Nat := 11
def jw : Nat := 12
def vw : Nat := 13
end RecKind

structure FaceMeta where
  arity : Nat
  posok : Nat
  mat : Int
  sg : Nat
  deriving DecidableEq, Repr

structure FullScene where
  verts : List (List Nat)
  vflags : List Nat
  tex : List (List Nat)
  norms : List (List Nat)
  corners : List (Nat × Nat × Nat)
  faces : List FaceMeta
  lines : List (List (Nat × Nat × Nat))
  points : List (Nat × Nat × Nat)
  segments : List (Nat × Nat)
  events : List (Nat × Nat × Nat × Nat)
  warnings : List (Nat × Nat)
  joints : List (Nat × Nat)
  skins : List (Nat × Nat × Nat)
  stream : List Rec
  deriving DecidableEq, Repr

def FullScene.empty : FullScene :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def fsStep (fs : FullScene) (r : Rec) : FullScene :=
  let k := r.kind % 4294967296
  let fs' : FullScene :=
    match k with
    | 1 => { fs with
        verts := fs.verts ++ [[r.d0, r.d1, r.d2, r.d3, r.d4, r.d5, r.d6, r.d7]],
        vflags := fs.vflags ++ [r.code % 4294967296] }
    | 2 => { fs with tex := fs.tex ++ [[r.d0, r.d1, r.d2]] }
    | 3 => { fs with norms := fs.norms ++ [[r.d0, r.d1, r.d2]] }
    | 4 => { fs with corners := fs.corners ++
        [(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)] }
    | 5 => { fs with faces := fs.faces ++
        [{ arity := r.code % 4294967296,
           posok := if r.i0 % 4294967296 ≠ 0 then 1 else 0,
           mat := -1, sg := r.u1 % 4294967296 }] }
    | 6 => { fs with lines := fs.lines ++
        [[(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)]] }
    | 7 => fs
    | 8 => { fs with points := fs.points ++
        [(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)] }
    | 9 => { fs with segments := fs.segments ++ [(r.u0, r.u1)] }
    | 10 => { fs with events := fs.events ++
        [(r.code % 4294967296, r.u0, r.u1, r.u2)] }
    | 11 => { fs with warnings := fs.warnings ++ [(r.code % 4294967296, r.u0)] }
    | 12 => { fs with joints := fs.joints ++
        [(r.i0 % 4294967296, r.d1)] }
    | 13 => { fs with skins := fs.skins ++
        [(r.code % 4294967296, r.u0, r.u1)] }
    | _ => fs
  { fs' with stream := fs.stream ++ [r] }

def faceMetas (rs : List Rec) : List FaceMeta :=
  rs.filterMap fun r =>
    if r.kind % 4294967296 = RecKind.f then
      some { arity := r.code % 4294967296,
             posok := if r.i0 % 4294967296 ≠ 0 then 1 else 0,
             mat := -1, sg := r.u1 % 4294967296 }
    else none

def cornerTriples (rs : List Rec) : List (Nat × Nat × Nat) :=
  rs.filterMap fun r =>
    if r.kind % 4294967296 = RecKind.fc then
      some (r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)
    else none

def decodeFullScene (rs : List Rec) : FullScene :=
  let fs := rs.foldl fsStep FullScene.empty
  { fs with faces := faceMetas rs, corners := cornerTriples rs }

@[simp] theorem decodeFullScene_faces (rs : List Rec) :
    (decodeFullScene rs).faces = faceMetas rs := rfl

@[simp] theorem decodeFullScene_corners (rs : List Rec) :
    (decodeFullScene rs).corners = cornerTriples rs := rfl

inductive SceneErr where
  | parse
  | limit
  | invalidArg
  deriving DecidableEq, Repr

def loadObjSpecFull (rs : List Rec) (ok : Bool) : Except SceneErr FullScene :=
  if ok then .ok (decodeFullScene rs) else .error SceneErr.parse

@[simp] theorem loadObjSpecFull_ok (rs : List Rec) :
    loadObjSpecFull rs true = .ok (decodeFullScene rs) := rfl

@[simp] theorem loadObjSpecFull_err (rs : List Rec) :
    loadObjSpecFull rs false = .error SceneErr.parse := rfl

end Obj
