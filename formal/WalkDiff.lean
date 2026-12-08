/-
  Executable model of `tobj_tess_run2d` (tobj_tess.c) for differential
  validation against the C (`tools/walkdiff.sh`): the control loop is
  `Obj.TessWalk.go` itself (proved to end with `n - 2` triangles), driven by
  exact `Int` transcriptions of the C ear test (`K0`, `tobj_tess_ear_kind`)
  and the convexity test (`K1`). The C's z-order index and blocker cache
  must not change the answer, so faces above 64 corners check them too.

  Input: one face per line, `n x0 y0 x1 y1 ...` (integers, z = 0).
  Output: the triangles, each rotated to start at its least index, sorted,
  `i j k` separated by `;`.
-/
import Obj.TessWalk

open Obj.TessEar Obj.TessWalk

def sgn (v : Int) : Int := if v > 0 then 1 else if v < 0 then -1 else 0

def between (a p b : Pt) : Bool :=
  if a.x != b.x then (a.x < p.x && p.x < b.x) || (b.x < p.x && p.x < a.x)
  else (a.y < p.y && p.y < b.y) || (b.y < p.y && p.y < a.y)

structure Ctx where
  p : Array Pt
  ws : Int

def Ctx.pt (c : Ctx) (i : Nat) : Pt := c.p.getD i { x := 0, y := 0 }
def Ctx.os (c : Ctx) (a b d : Nat) : Int := c.ws * sgn (orient (c.pt a) (c.pt b) (c.pt d))

def inTri (c : Ctx) (r a b d : Nat) : Bool :=
  c.os a b r ≥ 0 && c.os b d r ≥ 0 && c.os d a r ≥ 0

/-- `tobj_tess_ear_kind` on the ring `l` (from `prv[cur]`): `true` = clip. -/
def K0 (c : Ctx) (l : List Nat) : Bool :=
  match l with
  | p :: cu :: nx :: _ =>
    let o := c.os p cu nx
    if o < 0 then false
    else if o == 0 then !between (c.pt p) (c.pt cu) (c.pt nx)
    else Id.run do
      let arr := l.toArray
      let m := arr.size
      for i in [3:m] do
        let r := arr[i]!
        let rf := c.os arr[(i + m - 1) % m]! r arr[(i + 1) % m]! ≤ 0
        if !rf then continue
        if c.pt r == c.pt p || c.pt r == c.pt nx then continue
        if inTri c r p cu nx then return false
      return true
  | _ => false

def K1 (c : Ctx) (l : List Nat) : Bool :=
  match l with
  | p :: cu :: nx :: _ => c.os p cu nx > 0
  | _ => false

/-- `Obj.TessEar.run` on indices. -/
def runIdx : List Op → List Nat → List (Nat × Nat × Nat) × List Nat
  | [], rg => ([], rg)
  | .advance :: ops, [] => runIdx ops []
  | .advance :: ops, a :: r => runIdx ops (r ++ [a])
  | .clip :: ops, a :: b :: c :: d :: r =>
      let res := runIdx ops (a :: c :: d :: r)
      ((a, b, c) :: res.1, res.2)
  | .clip :: ops, rg => runIdx ops rg

def winding (pts : Array Pt) : Int := Id.run do
  let n := pts.size
  let pt := fun i => pts.getD i { x := 0, y := 0 }
  let mut m := 0
  for i in [1:n] do
    if (pt i).y < (pt m).y || ((pt i).y == (pt m).y && (pt i).x < (pt m).x) then m := i
  let s := sgn (orient (pt ((m + n - 1) % n)) (pt m) (pt ((m + 1) % n)))
  if s != 0 then return s
  let mut a : Int := 0
  for i in [0:n] do
    let j := (i + 1) % n
    a := a + ((pt i).x * (pt j).y - (pt j).x * (pt i).y)
  return if a < 0 then -1 else 1

def canon (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a, b, c) := t
  if a ≤ b && a ≤ c then (a, b, c) else if b ≤ c then (b, c, a) else (c, a, b)

def solve (pts : Array Pt) : List (Nat × Nat × Nat) := Id.run do
  let n := pts.size
  let ws := winding pts
  let c : Ctx := { p := pts, ws := ws }
  let allConvex := (List.range n).all fun i => c.os ((i + n - 1) % n) i ((i + 1) % n) > 0
  if allConvex then
    let mut flips := 0
    let mut last : Int := 0
    for i in [0:n + 1] do
      let d := (c.pt ((i + 1) % n)).x - (c.pt (i % n)).x
      let sd := sgn d
      if sd == 0 then continue
      if last != 0 && sd != last then flips := flips + 1
      last := sd
    if flips ≤ 2 then
      return (List.range (n - 2)).map fun i => (0, i + 1, i + 2)
  let ring := (n - 1) :: (List.range (n - 1))
  let ops := go (K0 c) (K1 c) (walkFuel n) ring 0 0
  let (ts, rest) := runIdx ops ring
  return ts ++ (match rest with | [x, y, z] => [(y, z, x)] | _ => [])

def lt3 (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

def parseInt (s : String) : Option Int :=
  if s.startsWith "-" then (s.drop 1).toString.toNat?.map (fun v => -(v : Int))
  else s.toNat?.map (fun v => (v : Int))

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  match ws.mapM parseInt with
  | some (nn :: rest) =>
      let n := nn.toNat
      let pts := ((List.range n).map fun i =>
        ({ x := rest.getD (2 * i) 0, y := rest.getD (2 * i + 1) 0 } : Pt)).toArray
      let ts := ((solve pts).map canon).toArray.qsort lt3
      out.putStrLn (";".intercalate (ts.toList.map fun (a, b, c) => s!"{a} {b} {c}"))
  | _ => out.putStrLn "?"
  loop h out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
