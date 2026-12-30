import CompactPhaseTransfer

/-! Pending full-type and axiom audit; not executed. -/
#check (@Rec0Rotation.CompactPhaseTransfer.compactThreeCheck_zero_to_ten :
  ∀ C : List Nat, Rec0Rotation.compactThreeCheck 0 C = true →
    Rec0Rotation.compactThreeCheck 10 (Rec0Rotation.compactRun 0 C 40).1 = true)
#print axioms Rec0Rotation.CompactPhaseTransfer.compactThreeCheck_zero_to_ten

#check (@Rec0Rotation.CompactPhaseTransfer.compactThreeCheck_ten_to_zero :
  ∀ C : List Nat, Rec0Rotation.compactThreeCheck 10 C = true →
    Rec0Rotation.compactThreeCheck 0 (Rec0Rotation.compactRun 10 C 40).1 = true)
#print axioms Rec0Rotation.CompactPhaseTransfer.compactThreeCheck_ten_to_zero

#check (Rec0Rotation.CompactPhaseTransfer.compactThreeCheck_zero_exists_iff_ten :
  (∃ C : List Nat, Rec0Rotation.compactThreeCheck 0 C = true) ↔
    ∃ D : List Nat, Rec0Rotation.compactThreeCheck 10 D = true)
#print axioms Rec0Rotation.CompactPhaseTransfer.compactThreeCheck_zero_exists_iff_ten
