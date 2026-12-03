import Obj.C0.PolyMemCtxWitness
import Obj.C0.PolyTopAll

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Satisfiability witnesses for the per-branch contexts of `poly_top_refines_single`. -/

def pcR : Block := List.replicate 64 0
def pcW : Block := List.replicate 64 0

def pcMem : Mem := fun b =>
  if b = 1 then some ncrO else if b = 2 then some ncrK else
  if b = 3 then some pcR else if b = 4 then some pcW else none

def pcLocals3 : Locals := fun r =>
  if r = 30 then some (.int IntTy.u32 3) else
  if r = 8 then some (.ptr 4 0) else if r = 9 then some (.ptr 3 0) else
  if r = 0 then some (.ptr 1 0) else if r = 1 then some (.ptr 2 0) else none

def pcState3 : State := ⟨pcLocals3, pcMem, false⟩

def pcLocals4 : Locals := fun r =>
  if r = 30 then some (.int IntTy.u32 4) else
  if r = 6 then some (.f64 0) else if r = 7 then some (.ptr 3 0) else
  if r = 0 then some (.ptr 1 0) else if r = 1 then some (.ptr 2 0) else
  if (10 ≤ r ∧ r ≤ 17) ∨ (40 ≤ r ∧ r ≤ 51) then some (.f64 0) else none

def pcState4 : State := ⟨pcLocals4, pcMem, false⟩

theorem pc_hload (s : State) (hm : s.mem = pcMem) :
    Memory.load s.mem (.int IntTy.u32) (.ptr 2 0) = .ok (.int IntTy.u32 0) := by
  rw [hm]
  exact load_u32_cell' pcMem 2 0 0 ncrK (by simp [pcMem]) (by unfold Cell ncrK; decide)

def pcCtx3 : PolyCtx3 pcState3 3 where
  ob := 1
  oo := 0
  kb := 2
  ko := 0
  rb := 3
  rof := 0
  wb := 4
  wo := 0
  O := ncrO
  K := ncrK
  R := pcR
  W := pcW
  k := 0
  h30 := by decide
  h8 := by decide
  h9 := by decide
  h0 := by decide
  h1 := by decide
  hO := by simp [pcState3, pcMem]
  hK := by simp [pcState3, pcMem]
  hR := by simp [pcState3, pcMem]
  hW := by simp [pcState3, pcMem]
  hload := pc_hload pcState3 rfl
  hWlen := by decide
  hb0k := by rw [ncrO_length]; decide
  hb1k := by rw [ncrO_length]; decide
  hb2k := by rw [ncrO_length]; decide
  hbk := by decide
  hRoff := by decide
  hne := by decide
  hneOR := by decide
  hneKR := by decide
  hro := rfl

def pcCtx4 : PolyCtx4 pcState4 4 where
  ob := 1
  oo := 0
  kb := 2
  ko := 0
  rb := 3
  rof := 0
  O := ncrO
  K := ncrK
  R := pcR
  eps := 0
  k := 0
  h30 := by decide
  h6 := by decide
  h7 := by decide
  h0 := by decide
  h1 := by decide
  hq10 := by decide
  hq11 := by decide
  hq12 := by decide
  hq13 := by decide
  hq14 := by decide
  hq15 := by decide
  hq16 := by decide
  hq17 := by decide
  hp40 := by decide
  hp41 := by decide
  hp42 := by decide
  hp43 := by decide
  hp44 := by decide
  hp45 := by decide
  hp46 := by decide
  hp47 := by decide
  hp48 := by decide
  hp49 := by decide
  hp50 := by decide
  hp51 := by decide
  hO := by simp [pcState4, pcMem]
  hK := by simp [pcState4, pcMem]
  hR := by simp [pcState4, pcMem]
  hload := pc_hload pcState4 rfl
  hb0k := by rw [ncrO_length]; decide
  hb1k := by rw [ncrO_length]; decide
  hb2k := by rw [ncrO_length]; decide
  hb0k' := by rw [ncrO_length]; decide
  hb1k' := by rw [ncrO_length]; decide
  hb2k' := by rw [ncrO_length]; decide
  hbk := by decide
  hk1lt := by decide
  hRoff := by decide
  hd0 := by left; decide
  hd1 := by left; decide
  ht := by right; decide
  hne := by decide
  hneOR := by decide
  hneKR := by decide
  hro := rfl

def pcAll3 : PolyCtxAll pcState3 3 where
  c0 := fun h => absurd h (by decide)
  c3 := fun _ => pcCtx3
  c4 := fun h => absurd h (by decide)
  c5 := fun h => absurd h (by decide)

def pcAll4 : PolyCtxAll pcState4 4 where
  c0 := fun h => absurd h (by decide)
  c3 := fun h => absurd h (by decide)
  c4 := fun _ => pcCtx4
  c5 := fun h => absurd h (by decide)

def pcAll5 : PolyCtxAll ncsPolyState 5 where
  c0 := fun h => absurd h (by decide)
  c3 := fun h => absurd h (by decide)
  c4 := fun h => absurd h (by decide)
  c5 := fun _ => ncsPolyCtx

theorem pc_entry3 : ∃ sF, BlockRunsCall polyTopProgAll pcState3 polyTopFuncAll 0 (.ret none) sF :=
  let ⟨sF, h, _⟩ := (poly_top_refines_single pcState3 3 pcAll3).2.1 rfl
  ⟨sF, h⟩
theorem pc_entry4 : ∃ sF, BlockRunsCall polyTopProgAll pcState4 polyTopFuncAll 0 (.ret none) sF :=
  let ⟨sF, h, _⟩ := (poly_top_refines_single pcState4 4 pcAll4).2.2.1 rfl
  ⟨sF, h⟩
theorem pc_entry5 : ∃ sF, BlockRunsCall polyTopProgAll ncsPolyState polyTopFuncAll 0 (.ret none) sF :=
  let ⟨sF, h, _⟩ := (poly_top_refines_single ncsPolyState 5 pcAll5).2.2.2 (by decide)
  ⟨sF, h⟩

def pcLocalsLt (n : Nat) : Locals := fun r => if r = 30 then some (.int IntTy.u32 n) else none
def pcStateLt (n : Nat) : State := ⟨pcLocalsLt n, pcMem, false⟩

def pcAllLt (n : Nat) (hn : n < 3) : PolyCtxAll (pcStateLt n) n where
  c0 := fun _ => by simp [pcStateLt, pcLocalsLt]
  c3 := fun h => absurd h (by omega)
  c4 := fun h => absurd h (by omega)
  c5 := fun h => absurd h (by omega)

theorem pc_entryLt (n : Nat) (hn : n < 3) :
    ∃ sF, BlockRunsCall polyTopProgAll (pcStateLt n) polyTopFuncAll 0 (.ret none) sF :=
  let ⟨sF, h, _⟩ := (poly_top_refines_single (pcStateLt n) n (pcAllLt n hn)).1 hn
  ⟨sF, h⟩

end Obj.C0
