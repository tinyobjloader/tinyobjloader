import Obj.C0.EarRingCycle

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

theorem scanCall_step_reach
    (s : State) (nb no rb ro p2b p2o start prev : Nat)
    (N R P2 : Block)
    (a0 a1 b0 b1 c0 c1 wind eps ks : Nat)
    (h0 : s.locals 0 = some (.f64 a0)) (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0)) (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0)) (h5 : s.locals 5 = some (.f64 c1))
    (h6 : s.locals 6 = some (.int IntTy.u32 0))
    (h7 : s.locals 7 = some (.int IntTy.u32 0))
    (h8 : s.locals 8 = some (.f64 wind)) (h9 : s.locals 9 = some (.f64 eps))
    (h10 : s.locals 10 = some (.ptr nb no))
    (h11 : s.locals 11 = some (.ptr rb ro))
    (h12 : s.locals 12 = some (.int IntTy.u32 start))
    (h13 : s.locals 13 = some (.int IntTy.u32 prev))
    (h14 : s.locals 14 = some (.ptr p2b p2o))
    (hN : s.mem nb = some N) (hR : s.mem rb = some R) (hP2 : s.mem p2b = some P2)
    (hro : s.ro = false)
    (hf : FirstHit N no n start prev ks)
    (hbit01 : ∀ q, (reflexByte R ro q >>> (q &&& 7)) % 2 = 0 ∨
                   (reflexByte R ro q >>> (q &&& 7)) % 2 = 1)
    (hrange : ∀ q < n, ScanRange N R P2 no ro p2o q) :
    ∃ sF, RunsCall blockedScanProg s
      [.call (some 16) fid_blockedScan
        #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
       .cast 68 IntTy.i32 16] .normal sF ∧
      sF.locals 68 = some (.int IntTy.i32
        (scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1) wind eps
          ks start 0)) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro ∧
      (∀ r, r ≠ 16 → r ≠ 68 → sF.locals r = s.locals r) := by
  let args : Array Reg := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  let vs : Array Val :=
    #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1,
      .int IntTy.u32 0, .int IntTy.u32 0, .f64 wind, .f64 eps,
      .ptr nb no, .ptr rb ro, .int IntTy.u32 start, .int IntTy.u32 prev,
      .ptr p2b p2o]
  have hargs : readArgs s.locals args = some vs := by
    simp [args, vs, readArgs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14]
  let frame : State := ⟨frameLocals blockedScanFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf6 : frame.locals 6 = some (.int IntTy.u32 0) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf7 : frame.locals 7 = some (.int IntTy.u32 0) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf8 : frame.locals 8 = some (.f64 wind) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf9 : frame.locals 9 = some (.f64 eps) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf10 : frame.locals 10 = some (.ptr nb no) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf11 : frame.locals 11 = some (.ptr rb ro) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12 : frame.locals 12 = some (.int IntTy.u32 start) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf13 : frame.locals 13 = some (.int IntTy.u32 prev) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf14 : frame.locals 14 = some (.ptr p2b p2o) := by
    simp [frame, vs, blockedScanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have pre : ScanPre frame nb no rb ro p2b p2o start prev N R P2 a0 a1 b0 b1 c0 c1 wind eps :=
    { h10 := hf10, h11 := hf11, h12 := hf12, h13 := hf13, h14 := hf14,
      h0 := hf0, h1 := hf1, h2 := hf2, h3 := hf3, h4 := hf4, h5 := hf5,
      h8 := hf8, h9 := hf9,
      hN := by simpa [frame] using hN, hR := by simpa [frame] using hR,
      hP2 := by simpa [frame] using hP2, hro := by simpa [frame] using hro,
      hcellN := fun q h => cell_nxtCell N no q h,
      hcellR := fun q h => cell_reflexByte R ro q h,
      hcellP2x := fun q h => cell_pf64d P2 p2o (q * 16) h,
      hcellP2y := fun q h => by
        simpa [Nat.add_assoc] using cell_pf64d P2 p2o (q * 16 + 8) (by omega) }
  obtain ⟨used, sB, _hle, hbody, hmB, hrB⟩ :=
    blockedScan_call_reach pre hf hbit01 hrange
  let v : Nat := scanRingC N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1)
    wind eps ks start 0
  let s' : State := { s with locals := s.locals.upd 16 (.int IntTy.u32 v), mem := sB.mem }
  have hcall : StepCall blockedScanProg s
      (.call (some 16) fid_blockedScan args) .normal s' := by
    exact StepCall.callSome (p := blockedScanProg) (dst := 16) (f := fid_blockedScan)
      (args := args) (vs := vs) (fn := blockedScanFunc)
      (v := .int IntTy.u32 v)
      (s' := sB) hargs (fid_blockedScan_correct) rfl hbody
  let s'' : State := { s' with locals := s'.locals.upd 68 (.int IntTy.i32 v) }
  have hcast : StepCall blockedScanProg s'
      (.cast 68 IntTy.i32 16) .normal s'' := by
    apply StepCall.lift
    apply StepF.cast (t := IntTy.i32) (va := .int IntTy.u32 v) (v := .int IntTy.i32 v)
    · simp [s', Locals.upd]
    · have h01 := scanRingC_01 N R P2 no ro p2o prev (a0,a1) (b0,b1) (c0,c1)
        wind eps ks start 0 (Or.inl rfl)
      rcases h01 with h | h
      · have hv : v = 0 := h
        rw [hv]
        simp [Memory.evalCast, IntTy.i32, IntTy.u32, IntTy.wrap, IntTy.modulus]
      · have hv : v = 1 := h
        rw [hv]
        simp [Memory.evalCast, IntTy.i32, IntTy.u32, IntTy.wrap, IntTy.modulus]
  refine ⟨s'', ?_, ?_, ?_, ?_, ?_⟩
  · exact RunsCall.step hcall (RunsCall.step hcast RunsCall.nil)
  · simp [s'', s', Locals.upd, v]
  · change sB.mem = s.mem
    exact hmB
  · rfl
  · intro r h16 h68
    simp [s'', s', Locals.upd, h16, h68]

end Obj.C0
