import P196.Research.Counterexamples.NineCorridorFreeBits
open P196.Research.Counterexamples.NineCorridorFreeBits
example :
    ∃ uBack uBackNext r rBackNext q : Nat,
      LocalPorts uBack uBackNext r rBackNext q ∧
      uBack ≠ 0 ∧ r ≠ 9 :=
  nonzero_current_back_is_locally_possible
example :
    LocalPorts 1 1 0 0 1 ∧ LocalPorts 1 1 0 1 2 ∧
    QToSPorts 0 1 11 ∧ QToSPorts 1 2 12 :=
  following_reflected_bit_changes_both_outputs
#print axioms P196.Research.Counterexamples.NineCorridorFreeBits.nonzero_current_back_is_locally_possible
#print axioms P196.Research.Counterexamples.NineCorridorFreeBits.following_reflected_bit_changes_both_outputs
