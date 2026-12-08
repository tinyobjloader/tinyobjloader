import Obj.TessBalance

open Obj.TessBalance

def main : IO Unit := do
  let sizes := List.range 36 ++ [63, 64, 65, 127, 128, 129, 255, 256, 257]
  for n in sizes do
    if n >= 6 then
      let (ts, _) := rounds n (List.range n)
      for _ in [0:4] do
        for (a, b, c) in ts do
          IO.println s!"{a} {b} {c}"
