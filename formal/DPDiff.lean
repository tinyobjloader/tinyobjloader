/-
  Executable transcription of `tobj_tess_try_dp` (tobj_tess_impl.inc) for
  differential validation against the C (`tools/dpdiff.sh`).

  Input: one face per line, `n x0 y0 x1 y1 ...` with integer coordinates
  (z = 0, so the C projection keeps (x, y) unchanged). Every predicate is
  the exact `Int` orientation of `Obj.TessEar`; the chord test, the winding
  and the table loop follow the C step for step (the table loop is the one
  `Obj.TessDPExec.loopC_eq_dpL` proves equal to the DP of `Obj.TessDP`); the
  shape penalty is computed in `Float` with the C's operation order.

  Output per line: `SKIP` when the C does not take the DP path (n outside
  5..16, or a strictly convex face above 8 corners), `NONE` when the DP is
  infeasible, else the triangles `i m j` sorted, separated by `;`.
-/
import Obj.TessEar

open Obj.TessEar

def sgn (v : Int) : Int := if v > 0 then 1 else if v < 0 then -1 else 0

structure Face where
  n : Nat
  p : Array Pt

def Face.pt (f : Face) (i : Nat) : Pt := f.p.getD i { x := 0, y := 0 }

def osign (a b c : Pt) : Int := sgn (orient a b c)

/-- `tobj_between`: p strictly between a and b on their common line. -/
def between (a p b : Pt) : Bool :=
  if a.x != b.x then (a.x < p.x && p.x < b.x) || (b.x < p.x && p.x < a.x)
  else (a.y < p.y && p.y < b.y) || (b.y < p.y && p.y < a.y)

def segTouch (a b c d : Pt) : Bool :=
  let o1 := osign a b c
  let o2 := osign a b d
  let o3 := osign c d a
  let o4 := osign c d b
  (o1 * o2 < 0 && o3 * o4 < 0) ||
  (o1 == 0 && (between a c b || c == a || c == b)) ||
  (o2 == 0 && (between a d b || d == a || d == b)) ||
  (o3 == 0 && between c a d) ||
  (o4 == 0 && between c b d)

def inCone (f : Face) (i j : Nat) (ws : Int) : Bool :=
  let n := f.n
  let a := f.pt i
  let b := f.pt j
  let a0 := f.pt ((i + n - 1) % n)
  let a1 := f.pt ((i + 1) % n)
  if ws * osign a0 a a1 ≥ 0 then
    ws * osign a b a0 > 0 && ws * osign b a a1 > 0
  else
    !(ws * osign a b a1 ≥ 0 && ws * osign b a a0 ≥ 0)

def diagonal (f : Face) (i j : Nat) (ws : Int) : Bool := Id.run do
  let n := f.n
  if !(inCone f i j ws) || !(inCone f j i ws) then return false
  let a := f.pt i
  let b := f.pt j
  if a == b then return false
  for k in [0:n] do
    let k1 := (k + 1) % n
    if k == i || k == j || k1 == i || k1 == j then continue
    if segTouch a b (f.pt k) (f.pt k1) then return false
  for k in [0:n] do
    if k == i || k == j then continue
    let p := f.pt k
    if osign a b p == 0 && (between a p b || p == a || p == b) then return false
  return true

def chord (f : Face) (ws : Int) (i j : Nat) : Bool :=
  i < j && (j == i + 1 || (i == 0 && j == f.n - 1) || diagonal f i j ws)

/-- `tobj_tess_winding`: the lowest-then-leftmost corner's turn, else the
sign of the shoelace sum (exact here; the C's double sum is exact for these
small integer inputs). -/
def winding (f : Face) : Int := Id.run do
  let n := f.n
  let mut m := 0
  for i in [1:n] do
    let p := f.pt i
    let q := f.pt m
    if p.y < q.y || (p.y == q.y && p.x < q.x) then m := i
  let s := osign (f.pt ((m + n - 1) % n)) (f.pt m) (f.pt ((m + 1) % n))
  if s != 0 then return s
  let mut a : Int := 0
  for i in [0:n] do
    let j := (i + 1) % n
    a := a + ((f.pt i).x * (f.pt j).y - (f.pt j).x * (f.pt i).y)
  return if a < 0 then -1 else 1

/-- `tobj_tess_penalty` with z = 0, in the C's operation order. -/
def penalty (f : Face) (a b c : Nat) : Float :=
  let fx (i : Nat) : Float := Float.ofInt (f.pt i).x
  let fy (i : Nat) : Float := Float.ofInt (f.pt i).y
  let z : Float := 0.0
  let ux := fx b - fx a
  let uy := fy b - fy a
  let uz := z - z
  let vx := fx c - fx a
  let vy := fy c - fy a
  let vz := z - z
  let wx := vx - ux
  let wy := vy - uy
  let wz := vz - uz
  let cx := uy * vz - uz * vy
  let cy := uz * vx - ux * vz
  let cz := ux * vy - uy * vx
  let s := ux * ux + uy * uy + uz * uz + vx * vx + vy * vy + vz * vz +
    wx * wx + wy * wy + wz * wz
  let c2 := cx * cx + cy * cy + cz * cz
  if !(c2 > 0.0) || s.isNaN || s.isInf || c2.isNaN || c2.isInf then 1e300
  else
    let r := (s * s) / c2
    if r.isNaN || r.isInf then 1e300 else r

def tris (bk : Array Nat) (n : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, i, j =>
    if j < i + 2 then []
    else
      let m := bk[i * n + j]!
      (i, m, j) :: (tris bk n fuel i m ++ tris bk n fuel m j)

def strictConvex (f : Face) (ws : Int) : Bool :=
  (List.range f.n).all fun i =>
    ws * osign (f.pt ((i + f.n - 1) % f.n)) (f.pt i) (f.pt ((i + 1) % f.n)) > 0

def solve (f : Face) : String := Id.run do
  let n := f.n
  if n < 5 || n > 16 then return "SKIP"
  let ws := winding f
  if n > 8 && strictConvex f ws then return "SKIP"
  let mut q : Array Float := Array.replicate (n * n) 0.0
  let mut bk : Array Nat := Array.replicate (n * n) 0
  for d in [1:n] do
    for i in [0:n - d] do
      let j := i + d
      let mut best : Float := -1.0
      let mut b : Nat := 0
      if d == 1 then
        best := 0.0
      else if chord f ws i j then
        for m in [i + 1:j] do
          if !(chord f ws i m) || !(chord f ws m j) then continue
          let cl := q[i * n + m]!
          let cr := q[m * n + j]!
          if cl < 0.0 || cr < 0.0 then continue
          if ws * osign (f.pt i) (f.pt m) (f.pt j) ≤ 0 then continue
          let c := cl + cr + penalty f i m j
          if b == 0 || c < best then
            best := c
            b := m
        if b == 0 then best := -1.0
      q := q.set! (i * n + j) best
      bk := bk.set! (i * n + j) b
  if q[n - 1]! < 0.0 then return "NONE"
  let ts := (tris bk n n 0 (n - 1)).toArray.qsort (fun a b =>
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2))))
  return ";".intercalate (ts.toList.map fun (a, m, c) => s!"{a} {m} {c}")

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
      let pts := (List.range n).map fun i => ({ x := rest[2 * i]!, y := rest[2 * i + 1]! } : Pt)
      out.putStrLn (solve { n := n, p := pts.toArray })
  | _ => out.putStrLn "?"
  loop h out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
