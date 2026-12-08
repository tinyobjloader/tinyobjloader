import Std.Data.HashMap
import Std.Data.HashSet
/-
  Exact checks of the C quality output for `tools/qualitydiff.sh`, on
  integer faces in z = 0 (where the C decides SHAPE flips by the exact
  incircle test). Input per line: `n x0 y0 ... | status | a b c;... |
  pair flags` (from tests/quality_dump.c). Output `ok` or the reason.

  * shape: the triangles are valid (all turn with the ring, n - 2 of them)
    and every internal edge is locally Delaunay (exact incircle <= 0), which
    is the end state of Lawson flipping.
  * quad: the same, every flagged pair shares its diagonal as documented
    and forms a strictly convex quad, and the pair count equals the maximum
    matching of the dual tree over strictly convex quads (the recurrence of
    `Obj.TessTreeMatch`, here rooted at the last triangle, not the C's
    first).
-/
import Obj.TessIncircle

open Obj.TessEar

def sgn (v : Int) : Int := if v > 0 then 1 else if v < 0 then -1 else 0

def parseInt (s : String) : Option Int :=
  if s.startsWith "-" then (s.drop 1).toString.toNat?.map (fun v => -(v : Int))
  else s.toNat?.map (fun v => (v : Int))

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

structure Face where
  p : Array Pt
  t : Array (Nat × Nat × Nat)
  pr : Array Nat

def Face.pt (f : Face) (i : Nat) : Pt := f.p.getD i ⟨0, 0⟩
def Face.tri (f : Face) (k : Nat) : Nat × Nat × Nat := f.t.getD k (0, 0, 0)
def Face.v (f : Face) (k s : Nat) : Nat :=
  let (a, b, c) := f.tri k
  if s % 3 == 0 then a else if s % 3 == 1 then b else c

/-- Twin of half-edge `3k+s` (edge v s -> v (s+1)), by search. -/
def Face.twin (f : Face) (k s : Nat) : Option (Nat × Nat) := Id.run do
  let a := f.v k s
  let b := f.v k (s + 1)
  for k' in [0:f.t.size] do
    if k' == k then continue
    for s' in [0:3] do
      if f.v k' s' == b && f.v k' (s' + 1) == a then return some (k', s')
  return none

def winding (f : Face) : Int := Id.run do
  let mut a : Int := 0
  for i in [0:f.p.size] do
    let j := (i + 1) % f.p.size
    a := a + ((f.pt i).x * (f.pt j).y - (f.pt j).x * (f.pt i).y)
  return sgn a

/-- The quad of half-edge (k, s) and its twin (k', s'), convex test. -/
def convexQuad (f : Face) (ws : Int) (k s k' s' : Nat) : Bool :=
  let A := f.pt (f.v k s)
  let B := f.pt (f.v k (s + 1))
  let x := f.pt (f.v k (s + 2))
  let y := f.pt (f.v k' (s' + 2))
  let _ := s'
  ws * sgn (orient A y x) > 0 && ws * sgn (orient y B x) > 0

/-- Maximum matching count over convex-quad edges, rooted at the last
triangle: `(free, any)` per node, children = neighbours other than the
parent. -/
partial def best (f : Face) (ws : Int) (v parent : Nat) : Nat × Nat := Id.run do
  let mut free := 0
  let mut gains : List Nat := []
  for s in [0:3] do
    match f.twin v s with
    | none => pure ()
    | some (c, s') =>
      if c == parent then continue
      let (fc, ac) := best f ws c v
      free := free + ac
      if convexQuad f ws v s c s' then gains := (fc + 1 - ac) :: gains
  let g := gains.foldl max 0
  return (free, free + g)

def check (line : String) (quad : Bool) : String := Id.run do
  let parts := line.splitOn "|"
  if parts.length != 4 then return "parse"
  let nums := (words parts[0]!).filterMap parseInt
  let n := nums.headD 0 |>.toNat
  let p := (List.range n).map fun i => (⟨nums.getD (1 + 2 * i) 0, nums.getD (2 + 2 * i) 0⟩ : Pt)
  let status := (parseInt parts[1]!.trimAscii.toString).getD (-1)
  if status != 0 then return "status"
  let ts := ((parts[2]!.splitOn ";").map fun s =>
    match (words s).filterMap String.toNat? with
    | [a, b, c] => (a, b, c)
    | _ => (0, 0, 0)).toArray
  let pr := ((words parts[3]!).filterMap String.toNat?).toArray
  let f : Face := { p := p.toArray, t := ts, pr := pr }
  if f.t.size + 2 != n then return "count"
  let ws := winding f
  for k in [0:f.t.size] do
    let (a, b, c) := f.tri k
    if ws * sgn (orient (f.pt a) (f.pt b) (f.pt c)) <= 0 then return s!"orient {k}"
  let mut edges : Std.HashMap (Nat × Nat) Nat := {}
  for k in [0:f.t.size] do
    for s in [0:3] do
      let a := f.v k s
      let b := f.v k (s + 1)
      if a >= n || b >= n || a == b then return "index"
      if edges.contains (a, b) then return "duplicate directed edge"
      edges := edges.insert (a, b) k
  for a in [0:n] do
    if !edges.contains (a, (a + 1) % n) then return "missing boundary"
  for ((a, b), _) in edges.toList do
    if b == (a + 1) % n then
      if edges.contains (b, a) then return "doubled boundary"
    else if !edges.contains (b, a) then return "unpaired interior edge"
  let mut seen : Std.HashSet Nat := {}
  let mut queue := #[0]
  seen := seen.insert 0
  for _ in [0:f.t.size] do
    let some k := queue.back? | break
    queue := queue.pop
    for s in [0:3] do
      if let some other := edges[(f.v k (s + 1), f.v k s)]? then
        if !seen.contains other then
          seen := seen.insert other
          queue := queue.push other
  if seen.size != f.t.size then return "disconnected dual"
  -- locally Delaunay
  for k in [0:f.t.size] do
    for s in [0:3] do
      match f.twin k s with
      | none => pure ()
      | some (k', s') =>
        let A := f.pt (f.v k s)
        let B := f.pt (f.v k (s + 1))
        let x := f.pt (f.v k (s + 2))
        let y := f.pt (f.v k' (s' + 2))
        if ws * incircle A B x y > 0 then return s!"not Delaunay at {k}"
  if !quad then return "ok"
  let mut pairs := 0
  let mut k := 0
  while k < f.t.size do
    if f.pr.getD k 0 == 1 then
      let (x, A, B) := f.tri k
      let (y, B', A') := f.tri (k + 1)
      if k + 1 >= f.t.size || B' != B || A' != A || f.pr.getD (k + 1) 0 != 0 then
        return s!"bad pair {k}"
      if !(ws * sgn (orient (f.pt A) (f.pt y) (f.pt x)) > 0 &&
           ws * sgn (orient (f.pt y) (f.pt B) (f.pt x)) > 0) then
        return s!"non-convex pair {k}"
      pairs := pairs + 1
      k := k + 2
    else
      k := k + 1
  let root := f.t.size - 1
  let (_, m) := best f ws root root
  if pairs != m then return s!"pairs {pairs}, maximum {m}"
  return "ok"

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) (quad : Bool) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  out.putStrLn (check line.trimAscii.toString quad)
  loop h out quad

def main (args : List String) : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) (args.headD "" == "quad")
