/-
  Differential probe for the ear-loop `eps_scaled` computation.

  Runs the *actual* hand-written FlatC `epsScaleFunc`
  (`formal/Obj/C0/EarMemStep.lean`) through the executable interpreter
  (`formal/Obj/CExec.lean`) over a sweep of (eps_bits, relax) inputs and prints
  the raw 64-bit result, one line per input.

  `tests/eps_scale_dump.c` prints the same lines from the C source
  (`tobj_tess.c`: `eps_scaled = eps_a * (relax == 0 ? 1.0 : relax == 1 ? 1e3 : 1e12)`),
  and `formal/tools/epsdiff.sh` diffs the two. This closes GAP 7's objective for
  the `eps_scaled` half of the hand-written loop.

  Usage: epsdiff-lean < inputs.txt    (each line: "<eps_bits> <relax>")
-/
import Obj.C0.EarMemStep
import Obj.CExec

open Obj.C0 Obj.C0.Gen

/-- Executable block runner: follows `.jump l'` and fall-through to subsequent
    blocks until a `.ret v` is reached (mirrors `BlockRunsCall`). Explicit fuel;
    recursion is structural on `fuel`. -/
def runBlockFuel : Nat → Prog → Func → List Instr → State → Res (Outcome × State)
  | 0, _, _, _, _ => .timeout
  | fuel + 1, p, fn, [], s => .ok (.normal, s)
  | fuel + 1, p, fn, ins :: rest, s =>
      match execInstr p s ins with
      | .ok (.normal, s') => runBlockFuel fuel p fn rest s'
      | .ok (.jump l', s') => runBlockFuel fuel p fn (Func.block fn l') s'
      | .ok r => .ok r
      | .ub => .ub
      | .timeout => .timeout

/-- Build a state with locals 0 = u32 relax, 1 = f64 eps, and run epsScaleFunc;
    return the raw bits of the returned f64, or a marker on a non-f64 result. -/
def runEps (epsBits relax : Nat) : String :=
  let locals : Locals := fun r =>
    if r = 0 then some (.int IntTy.u32 relax)
    else if r = 1 then some (.f64 epsBits)
    else none
  let s : State := ⟨locals, fun _ => none, false⟩
  match runBlockFuel 256 earMemLoopProg epsScaleFunc
      (Func.block epsScaleFunc epsScaleFunc.entry) s with
  | .ok (.ret (some (.f64 b)), _) => toString b
  | .ok (_, _) => "ERR:no-f64-ret"
  | .ub => "ERR:ub"
  | .timeout => "ERR:timeout"

/-- A spread of eps magnitudes (including 0, subnormals, negatives, and values
    whose *1e3 / *1e12 products overflow or underflow) crossed with relax 0..2. -/
def inputs : List (Nat × Nat) :=
  let epsBits :=
    [ 0x0000000000000000,   -- 0.0
      0x3FF0000000000000,   -- 1.0
      0x0010000000000000,   -- min normal
      0x0000000000000001,   -- min subnormal
      0x3E112E0BE826D695,   -- 1e-9
      0x47EFFFFFE0000000,   -- near DBL_MAX
      0x7FEFFFFFFFFFFFFF,   -- DBL_MAX
      0x8000000000000000,   -- -0.0
      0xBFF0000000000000,   -- -1.0
      0x3FE0000000000000,   -- 0.5
      0x7FF8000000000000,   -- NaN
      0x7FF0000000000000,   -- +inf
      0xFFF0000000000000 ]  -- -inf
  epsBits.foldr (fun b acc => [0, 1, 2, 3].map (fun r => (b, r)) ++ acc) []

def main (_args : List String) : IO UInt32 := do
  for (b, r) in inputs do
    IO.println s!"{b} {r} {runEps b r}"
  return 0
