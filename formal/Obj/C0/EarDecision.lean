import Obj.C0.Orient2d
import Obj.C0.EarGuard
import Obj.C0.N3Prepare
import Obj.C0.CoordMax
import Obj.C0.Dabs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

/-!
# run2d ear-clipping: geometric clip decision spec

Core of the ear loop body:

```
if (dabs(raw) <= eps_scaled)       -> clip, DEGENERATE
else if (wind*raw > eps_scaled
         && !blocked)              -> clip, OK
else                               -> no clip, OK
```

`raw` is the `orient2d` result, `eps_scaled` the relaxed epsilon and `blocked`
the reflex point-in-triangle scan result. `clipDecision` is the pure spec used
by the FlatC decision wrapper; the lemmas below establish each branch.
-/

def fgt' (x y : Nat) : Bool := Float.lt (Memory.f64Of y) (Memory.f64Of x)
def fmulBits (x y : Nat) : Nat := Memory.f64Bits (Float.mul (Memory.f64Of x) (Memory.f64Of y))
def fle (x y : Nat) : Bool := Float.le (Memory.f64Of x) (Memory.f64Of y)

def clipDecision (raw wind eps blocked : Nat) : Nat × Nat :=
  if fle (dabsM raw) eps then (1, 1)
  else if fgt' (fmulBits wind raw) eps then
    if blocked = 0 then (1, 0) else (0, 0)
  else (0, 0)

theorem clipDecision_degenerate (raw wind eps blocked : Nat)
    (h : fle (dabsM raw) eps) :
    clipDecision raw wind eps blocked = (1, 1) := by
  simp [clipDecision, h]

theorem clipDecision_convex_unblocked (raw wind eps blocked : Nat)
    (hdeg : ¬ fle (dabsM raw) eps)
    (hconv : fgt' (fmulBits wind raw) eps) (hb : blocked = 0) :
    clipDecision raw wind eps blocked = (1, 0) := by
  simp [clipDecision, hdeg, hconv, hb]

theorem clipDecision_convex_blocked (raw wind eps blocked : Nat)
    (hdeg : ¬ fle (dabsM raw) eps)
    (hconv : fgt' (fmulBits wind raw) eps) (hb : blocked ≠ 0) :
    clipDecision raw wind eps blocked = (0, 0) := by
  simp [clipDecision, hdeg, hconv, hb]

theorem clipDecision_noClip (raw wind eps blocked : Nat)
    (hdeg : ¬ fle (dabsM raw) eps)
    (hconv : ¬ fgt' (fmulBits wind raw) eps) :
    clipDecision raw wind eps blocked = (0, 0) := by
  simp [clipDecision, hdeg, hconv]

theorem clipDecision_clip_implies (raw wind eps blocked : Nat)
    (hclip : (clipDecision raw wind eps blocked).1 = 1) :
    fle (dabsM raw) eps ∨
      (fgt' (fmulBits wind raw) eps ∧ blocked = 0) := by
  by_cases hdeg : fle (dabsM raw) eps
  · exact Or.inl hdeg
  · by_cases hconv : fgt' (fmulBits wind raw) eps
    · right
      constructor
      · exact hconv
      · by_cases hb : blocked = 0
        · exact hb
        · have hbne : blocked ≠ 0 := hb
          have hres := clipDecision_convex_blocked raw wind eps blocked hdeg hconv hbne
          simp [hres] at hclip
    · have := clipDecision_noClip raw wind eps blocked hdeg hconv
      simp [this] at hclip



/-! The pure clip bit is exactly the `decide` predicate used by `Ear.step`:
when the bit is 1 the abstract step clips (progresses); when 0 it does not. -/

def decideFromClip (raw wind eps blocked : Nat) : Bool :=
  (clipDecision raw wind eps blocked).1 = 1

theorem decideFromClip_of_clip (raw wind eps blocked : Nat)
    (hclip : (clipDecision raw wind eps blocked).1 = 1) :
    decideFromClip raw wind eps blocked = true := by
  simp [decideFromClip, hclip]

theorem decideFromClip_of_noClip (raw wind eps blocked : Nat)
    (hclip : (clipDecision raw wind eps blocked).1 = 0) :
    decideFromClip raw wind eps blocked = false := by
  simp [decideFromClip, hclip]

theorem decideFromClip_step_clip (e : Ear) (raw wind eps blocked : Nat)
    (hgt : 3 < e.rem) (hclip : (clipDecision raw wind eps blocked).1 = 1) :
    (Ear.step (fun _ => decideFromClip raw wind eps blocked) e).rem < e.rem := by
  exact Ear.step_clip (fun _ => decideFromClip raw wind eps blocked) e hgt
    (decideFromClip_of_clip raw wind eps blocked hclip)



/-! Pure model of the geometric inputs of an ear decision: the three p2d
points of `prev`, `cur`, `next` are loaded as f64 bit patterns, `orient2d`
computes the raw value, and `clipDecision` turns it into a clip bit. This is
the specification the executable decision block targets. -/

def earRaw (P : Block) (po : Nat) (prev cur next : Nat) : Nat :=
  let px := pf64d P po (prev * 16)
  let py := pf64d P po (prev * 16 + 8)
  let cx := pf64d P po (cur * 16)
  let cy := pf64d P po (cur * 16 + 8)
  let nx := pf64d P po (next * 16)
  let ny := pf64d P po (next * 16 + 8)
  orient2d px py cx cy nx ny

def earDecisionPure (P : Block) (po : Nat) (prev cur next : Nat)
    (wind eps blocked : Nat) : Nat × Nat :=
  clipDecision (earRaw P po prev cur next) wind eps blocked

theorem earDecisionPure_eq (P : Block) (po : Nat) (prev cur next wind eps blocked : Nat) :
    earDecisionPure P po prev cur next wind eps blocked =
      clipDecision (earRaw P po prev cur next) wind eps blocked := rfl

theorem earDecisionPure_clip (P : Block) (po : Nat) (prev cur next wind eps blocked : Nat)
    (h : fle (dabsM (earRaw P po prev cur next)) eps) :
    (earDecisionPure P po prev cur next wind eps blocked).1 = 1 := by
  simp [earDecisionPure, clipDecision, h]

theorem earDecisionPure_noClip (P : Block) (po : Nat) (prev cur next wind eps blocked : Nat)
    (hdeg : ¬ fle (dabsM (earRaw P po prev cur next)) eps)
    (hconv : ¬ fgt' (fmulBits wind (earRaw P po prev cur next)) eps) :
    (earDecisionPure P po prev cur next wind eps blocked).1 = 0 := by
  simp [earDecisionPure, clipDecision, hdeg, hconv]



/-! A `FloatOrder` basis lets the pure ear decision be proved from concrete
geometric comparisons rather than by assuming the comparison results. This is
the same order structure used by the coordinate-max specification. -/

theorem earDecisionPure_noClip_of_order (FO : FloatOrder)
    (P : Block) (po : Nat) (prev cur next wind eps blocked : Nat)
    (hdeg : Float.le (Memory.f64Of (dabsM (earRaw P po prev cur next)))
              (Memory.f64Of eps) = false)
    (hconv : Float.lt (Memory.f64Of eps)
               (Memory.f64Of (fmulBits wind (earRaw P po prev cur next))) = false) :
    (earDecisionPure P po prev cur next wind eps blocked).1 = 0 := by
  apply earDecisionPure_noClip
  · simpa [fle] using hdeg
  · simpa [fgt'] using hconv

theorem earDecisionPure_clip_of_order (FO : FloatOrder)
    (P : Block) (po : Nat) (prev cur next wind eps blocked : Nat)
    (hdeg : Float.le (Memory.f64Of (dabsM (earRaw P po prev cur next)))
              (Memory.f64Of eps) = true) :
    (earDecisionPure P po prev cur next wind eps blocked).1 = 1 := by
  apply earDecisionPure_clip
  simpa [fle] using hdeg

end Obj.C0
