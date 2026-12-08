/-
  Exact incircle sign of four points given as raw IEEE-754 binary64 bit
  patterns, for differential validation of `tobj_incircle_sign`
  (tobj_tess.c). Each finite double is scaled by 2^1074 to an integer and the
  translated 3x3 determinant is computed exactly in `Int`.

  Input: lines of eight 16-digit hex words `ax ay bx by cx cy dx dy`.
  Output: one of `-1`, `0`, `1` per line.
-/

def hexVal (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun v =>
    if '0' ≤ c ∧ c ≤ '9' then some (v * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (v * 16 + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def scaled (b : Nat) : Int :=
  let neg := b / 2 ^ 63 % 2 == 1
  let e := b / 2 ^ 52 % 2 ^ 11
  let m := b % 2 ^ 52
  let mag : Nat := if e == 0 then m else (m + 2 ^ 52) * 2 ^ (e - 1)
  if neg then -(mag : Int) else mag

def signOf (v : Int) : Int := if v > 0 then 1 else if v < 0 then -1 else 0

/-- Translated incircle determinant: positive iff `d` is inside the circle
through counterclockwise `a, b, c`. -/
def incircle (ax ay bx by_ cx cy dx dy : Int) : Int :=
  let adx := ax - dx
  let ady := ay - dy
  let bdx := bx - dx
  let bdy := by_ - dy
  let cdx := cx - dx
  let cdy := cy - dy
  (adx * adx + ady * ady) * (bdx * cdy - cdx * bdy) +
    (bdx * bdx + bdy * bdy) * (cdx * ady - adx * cdy) +
    (cdx * cdx + cdy * cdy) * (adx * bdy - bdx * ady)

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  match ws.mapM hexVal with
  | some [ax, ay, bx, by_, cx, cy, dx, dy] =>
      out.putStrLn (toString (signOf (incircle (scaled ax) (scaled ay) (scaled bx)
        (scaled by_) (scaled cx) (scaled cy) (scaled dx) (scaled dy))))
  | _ => out.putStrLn "?"
  loop h out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
