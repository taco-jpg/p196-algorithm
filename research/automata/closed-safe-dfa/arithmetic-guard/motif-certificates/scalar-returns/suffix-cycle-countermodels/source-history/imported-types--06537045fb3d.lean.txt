import P196.OriginalMotifScalarSuffixCycleCountermodel
open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifCarryBudget P196.OriginalMotifScalarSuffixCycleCountermodel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : Frame → Frame → Nat → Nat → Prop := SuffixEdge
example : ∃ (f : Nat → Frame) (g d : Nat → Nat),
    f 0 = (⟨[], [12], [12, 9, 3], none⟩ : Frame) ∧
    f 10 = f 0 ∧
    (∀ j, j < 10 → SuffixEdge (f j) (f (j+1)) (g j) (d j)) ∧
    (∀ j, j < 10 →
      (f j).left = [] ∧
      ((f j).motif = [6] ∨ (f j).motif = [12]) ∧
      0 < frontStock ((f j).motif.getD 0 0) (f j).right ∧
      centralDefect (f j) ≠ 0) ∧
    prefixSum g 10 = 4 ∧ prefixSum d 10 = 2 ∧
    SuffixEdge (⟨[], [6], [6], (some 12)⟩ : Frame) (⟨[], [12], [12, 9], none⟩ : Frame) 1 0 ∧
    SuffixEdge (⟨[], [12], [12, 9], none⟩ : Frame) (⟨[], [6], [6, 3], (some 0)⟩ : Frame) 1 0 ∧
    SuffixEdge (⟨[], [6], [6, 3], (some 0)⟩ : Frame) (f 0) 1 0 := remaining_empty_contact_suffix_cycle

#print axioms P196.OriginalMotifScalarSuffixCycleCountermodel.SuffixEdge
#print axioms P196.OriginalMotifScalarSuffixCycleCountermodel.remaining_empty_contact_suffix_cycle
