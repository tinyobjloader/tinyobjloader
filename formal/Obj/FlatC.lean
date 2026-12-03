/-!
# FlatC: compact generated control-flow IR

The old formalization used deeply nested `Stmt.seq` trees and then invoked
a generated-AST `simp`. That creates large proof terms and can exhaust memory.

FlatC uses arrays of atomic instructions and explicit labels. Generated `Prog`
values are opaque; proofs use small `Runs` rules, not `simp` on generated code.
-/
namespace Obj.C0

/-- Register id. Locals are no longer functions inside every proof term. -/
abbrev Reg := Nat
/-- Basic-block label. -/
abbrev Label := Nat
/-- Function id. -/
abbrev FunId := Nat

/-- Machine integer type. -/
structure IntTy where
  width : Nat
  signed : Bool := false
  deriving DecidableEq, Repr

namespace IntTy
def i8 : IntTy := ⟨8, true⟩
def u8 : IntTy := ⟨8, false⟩
def u32 : IntTy := ⟨32, false⟩
def u64 : IntTy := ⟨64, false⟩
def i32 : IntTy := ⟨32, true⟩
def bytes (t : IntTy) : Nat := t.width / 8
end IntTy

inductive FloatTy where
  | f32
  | f64
  deriving DecidableEq, Repr

inductive Ty where
  | int (t : IntTy)
  | ptr
  | f64
  | f32
  | unit
  deriving DecidableEq, Repr

def Ty.size : Ty → Nat
  | .int t => t.bytes
  | .ptr => 8
  | .f64 => 8
  | .f32 => 4
  | .unit => 0

inductive Val where
  | int (t : IntTy) (n : Nat)
  | ptr (b : Nat) (o : Nat)
  | f64 (bits : Nat)
  | f32 (bits : Nat)
  | null
  | unit
  deriving DecidableEq, Repr

inductive Res (α : Type) where
  | ok (a : α)
  | ub
  | timeout
  deriving Repr, DecidableEq

namespace Res
def bind {α β} : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .ub, _ => .ub
  | .timeout, _ => .timeout
end Res

abbrev Block := List UInt8
abbrev Mem := Nat → Option Block

namespace Mem
def upd (m : Mem) (b : Nat) (blk : Block) : Mem := fun b' => if b' = b then some blk else m b'
end Mem

@[simp] theorem Mem.upd_self (m : Mem) (b : Nat) (blk : Block) : m.upd b blk b = some blk := by
  simp [Mem.upd]

@[simp] theorem Mem.upd_other (m : Mem) (b b' : Nat) (blk : Block) (h : b' ≠ b) :
    m.upd b blk b' = m b' := by
  simp [Mem.upd, h]

abbrev Locals := Reg → Option Val

namespace Locals
def upd (l : Locals) (i : Reg) (v : Val) : Locals := fun j => if j = i then some v else l j

@[simp] theorem upd_self (l : Locals) (i : Reg) (v : Val) : l.upd i v i = some v := by
  simp [upd]

@[simp] theorem upd_other (l : Locals) (i j : Reg) (v : Val) (h : j ≠ i) :
    l.upd i v j = l j := by
  simp [upd, h]
end Locals

structure State where
  locals : Locals
  mem : Mem
  ro : Bool := false

inductive BinOp where
  | add | sub | mul | div | mod | shl | shr | band | bor | bxor
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

inductive UnOp where
  | neg | bnot | lnot
  deriving DecidableEq, Repr

/-- Atomic instructions; expressions are flattened into temporaries. -/
inductive Instr where
  | skip
  | const (dst : Reg) (v : Val)
  | mov (dst src : Reg)
  | load (dst : Reg) (ty : Ty) (addr : Reg)
  | store (ty : Ty) (addr src : Reg)
  | field (dst src : Reg) (off : Nat)
  | index (dst base idx : Reg) (elem : Nat)
  | bin (dst : Reg) (op : BinOp) (t : Option IntTy) (a b : Reg)
  | un (dst : Reg) (op : UnOp) (t : IntTy) (src : Reg)
  | cast (dst : Reg) (t : IntTy) (src : Reg)
  | fbin (dst : Reg) (op : BinOp) (t : FloatTy) (a b : Reg)
  | fun (dst : Reg) (op : UnOp) (t : FloatTy) (src : Reg)
  | fcast (dst : Reg) (t : FloatTy) (src : Reg)
  /-- Fused multiply-add on f64: `dst = fma(a, b, c)` (IEEE `fusedMultiplyAdd`, one rounding). -/
  | ffma (dst a b c : Reg)
  | call (dst : Option Reg) (f : FunId) (args : Array Reg)
  | callInd (dst : Option Reg) (f : Reg) (args : Array Reg)
  | jump (target : Label)
  | branch (cond : Reg) (ifTrue ifFalse : Label)
  | ret (value : Option Reg)
  | brk
  | cont
  deriving DecidableEq, Repr

structure Func where
  params : Array Reg
  entry : Label
  blocks : Array (Array Instr)
  deriving Repr

/-- A program is an array, not a recursive `match` over generated names. -/
abbrev Prog := Array Func

namespace Prog
def getFunc (p : Prog) (f : FunId) : Option Func := p[f]?
end Prog

inductive Outcome where
  | normal
  | brk
  | cont
  | ret (v : Option Val)
  | jump (target : Label)
  deriving DecidableEq, Repr

/-!
## Proof-oriented execution relation

`Runs` is inductive rather than `∃K, ∀n≥K, …`. There is no fuel in proof terms
and no need to unfold a generated function. The `Step` rules are the only place
where an instruction's local semantics is used.
-/
inductive Step : Prog → State → Instr → Outcome → State → Prop where
  | skip {p s} : Step p s .skip .normal s
  | const {p s dst v} : Step p s (.const dst v) .normal { s with locals := s.locals.upd dst v }
  | mov {p s dst src v} (h : s.locals src = some v) :
      Step p s (.mov dst src) .normal { s with locals := s.locals.upd dst v }
  | retNone {p s} : Step p s (.ret none) (.ret none) s
  | retSome {p s r v} (h : s.locals r = some v) :
      Step p s (.ret (some r)) (.ret (some v)) s
  | brk {p s} : Step p s .brk .brk s
  | cont {p s} : Step p s .cont .cont s

inductive Runs : Prog → State → List Instr → Outcome → State → Prop where
  | nil {p s} : Runs p s [] .normal s
  | step {p s s' s'' ins rest o}
      (h : Step p s ins .normal s')
      (t : Runs p s' rest o s'') :
      Runs p s (ins :: rest) o s''
  | stop {p s s' ins rest o}
      (h : Step p s ins o s') (ho : o ≠ .normal) :
      Runs p s (ins :: rest) o s'

namespace Runs
@[simp] theorem nil_normal {p : Prog} {s : State} : Runs p s [] .normal s := Runs.nil

theorem append_normal {p s xs s'} (hx : Runs p s xs .normal s') :
    ∀ {ys s'' o}, Runs p s' ys o s'' → Runs p s (xs ++ ys) o s'' := by
  induction xs generalizing s with
  | nil =>
      intro ys s'' o hy
      cases hx
      exact hy
  | cons x xs ih =>
      intro ys s'' o hy
      cases hx with
      | step h t => exact Runs.step h (ih t hy)
      | stop h ho => exact (ho rfl).elim

theorem step_singleton {p s s' ins}
    (h : Step p s ins .normal s') : Runs p s [ins] .normal s' :=
  Runs.step h Runs.nil

end Runs

/-- A tiny structured wrapper used only to state source-level facts. -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | ite (c : Bool) (a b : Stmt)
  | loop (body : Stmt)
  deriving Repr

/-- Structured composition is proved once; generated C0 does not rely on `simp`. -/
inductive SRuns : Prog → State → Stmt → Outcome → State → Prop where
  | skip {p s} : SRuns p s .skip .normal s
  | seq {p s s1 s2 r a b} (ha : SRuns p s a .normal s1) (hb : SRuns p s1 b r s2) :
      SRuns p s (.seq a b) r s2
  | ite_true {p s r s' a b} (ha : SRuns p s a r s') : SRuns p s (.ite true a b) r s'
  | ite_false {p s r s' a b} (hb : SRuns p s b r s') : SRuns p s (.ite false a b) r s'
  | loop_zero {p s} : SRuns p s (.loop .skip) .normal s

@[simp] theorem SRuns.seq_assoc {p : Prog} {s s1 s2 s3 : State} {a b c : Stmt} {r : Outcome}
    (ha : SRuns p s a .normal s1) (hb : SRuns p s1 b .normal s2) (hc : SRuns p s2 c r s3) :
    SRuns p s (.seq (.seq a b) c) r s3 :=
  SRuns.seq (SRuns.seq ha hb) hc

end Obj.C0
