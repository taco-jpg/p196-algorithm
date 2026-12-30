import CompactCutThreeTransfer

open Rec0Rotation Rec0Rotation.CompactCutRotation

#check (Rec0Rotation.CompactCutThreeTransfer.compactThreeCheck_zero_to_cut :
  ∀ (u : Fin 20) (C : List Nat), compactThreeCheck 0 C = true →
    compactThreeCheck u.val (compactRun 0 C (cutShift u)).1 = true)
#print axioms Rec0Rotation.CompactCutThreeTransfer.compactThreeCheck_zero_to_cut

#check (Rec0Rotation.CompactCutThreeTransfer.compactThreeCheck_cut_to_zero :
  ∀ (u : Fin 20) (C : List Nat), compactThreeCheck u.val C = true →
    compactThreeCheck 0 (compactRun u.val C (80-cutShift u)).1 = true)
#print axioms Rec0Rotation.CompactCutThreeTransfer.compactThreeCheck_cut_to_zero

#check (Rec0Rotation.CompactCutThreeTransfer.compactThreeCheck_zero_exists_iff_cut :
  ∀ u : Fin 20,
    (∃ C : List Nat, compactThreeCheck 0 C = true) ↔
      ∃ D : List Nat, compactThreeCheck u.val D = true)
#print axioms Rec0Rotation.CompactCutThreeTransfer.compactThreeCheck_zero_exists_iff_cut
