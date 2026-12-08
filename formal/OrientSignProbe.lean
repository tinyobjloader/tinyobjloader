/-
  Exact orientation sign of three points given as raw IEEE-754 binary64 bit
  patterns, for differential validation of `tobj_orient_sign` (tobj_tess.c).
  Each finite double is scaled by 2^1074 to an integer, so the determinant is
  computed exactly in `Int` and only its sign is printed.

  Input: lines of six 16-digit hex words `ax ay bx by cx cy`.
  Output: one of `-1`, `0`, `1` per line.
-/
import Obj.TessEar

open Obj.TessEar

def hexVal (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun v =>
    if '0' ≤ c ∧ c ≤ '9' then some (v * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (v * 16 + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

/-- The double with bit pattern `b`, times 2^1074 (finite inputs only). -/
def scaled (b : Nat) : Int :=
  let neg := b / 2 ^ 63 % 2 == 1
  let e := b / 2 ^ 52 % 2 ^ 11
  let m := b % 2 ^ 52
  let mag : Nat := if e == 0 then m else (m + 2 ^ 52) * 2 ^ (e - 1)
  if neg then -(mag : Int) else mag

def signOf (v : Int) : Int := if v > 0 then 1 else if v < 0 then -1 else 0

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  match ws.mapM hexVal with
  | some [ax, ay, bx, by_, cx, cy] =>
      let p := fun x y => ({ x := scaled x, y := scaled y } : Pt)
      out.putStrLn (toString (signOf (orient (p ax ay) (p bx by_) (p cx cy))))
  | _ => out.putStrLn "?"
  loop h out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
