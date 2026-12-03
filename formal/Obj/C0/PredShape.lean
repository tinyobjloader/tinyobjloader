import Obj.C0.Orient2d
import Obj.C0.Area2dLoop

namespace Obj.C0
open Obj.C0.Gen

/-! C-to-model link for the 2D predicates, for both builds.

`c2flat.py` parses `tobj_orient2d` / `tobj_tess_signed_area` from the C source (with and
without `-DTOBJ_TESS_USE_FMA`) and emits their normalised expression shapes in
`Generated.lean`.  Here the FlatC functions are symbolically executed and proved to
compute exactly those expressions. -/

def binName : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .mod => "mod" | _ => "?"

/-- Symbolic execution of a straight-line block: registers hold expression strings. -/
def symbStep (env : Nat → String) : Instr → Nat → String
  | .const d (.int _ k) => fun r => if r = d then toString k else env r
  | .mov d s => fun r => if r = d then env s else env r
  | .index d b i _ => fun r => if r = d then s!"idx({env b},{env i})" else env r
  | .field d s off => fun r => if r = d then s!"({env s}+{off})" else env r
  | .load d _ a => fun r => if r = d then s!"*{env a}" else env r
  | .bin d op _ a b => fun r => if r = d then s!"{binName op}({env a},{env b})" else env r
  | .fbin d op _ a b => fun r => if r = d then s!"{binName op}({env a},{env b})" else env r
  | .fun d .neg _ s => fun r => if r = d then s!"neg({env s})" else env r
  | .ffma d a b c => fun r => if r = d then s!"fma({env a},{env b},{env c})" else env r
  | _ => env

def symb (env : Nat → String) : List Instr → Nat → String
  | [] => env
  | i :: is => symb (symbStep env i) is

def orientEnv : Nat → String := fun r =>
  match r with
  | 0 => "a0" | 1 => "a1" | 2 => "b0" | 3 => "b1" | 4 => "c0" | 5 => "c1" | _ => "_"

def areaEnv : Nat → String := fun r =>
  match r with
  | 0 => "p" | 1 => "n" | 2 => "i" | 3 => "a" | _ => "_"

def blockShape (f : Func) (b : Nat) (env : Nat → String) (r : Nat) : String :=
  symb env (f.block b) r

theorem orient2d_unfused_shape :
    blockShape orient2dUFunc 0 orientEnv 12 = shape_orient2d_unfused := by decide +kernel
theorem orient2d_fused_shape :
    blockShape orient2dFFunc 0 orientEnv 12 = shape_orient2d_fused := by decide +kernel
theorem area_unfused_shape :
    blockShape area2dUFunc 2 areaEnv 3 = shape_area_unfused := by decide +kernel
theorem area_fused_shape :
    blockShape area2dFFunc 2 areaEnv 3 = shape_area_fused := by decide +kernel

end Obj.C0
