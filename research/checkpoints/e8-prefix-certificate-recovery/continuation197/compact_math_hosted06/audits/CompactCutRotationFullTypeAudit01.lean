import CompactCutRotation

open Rec0Rotation Rec0Rotation.CompactCutRotation

#check (Rec0Rotation.CompactCutRotation.flagged_zero_factorization :
  ∀ (u : Fin 20) (x : List Nat × Bool),
    flaggedRun 0 80 x = backward u (forward u x))
#print axioms Rec0Rotation.CompactCutRotation.flagged_zero_factorization

#check (Rec0Rotation.CompactCutRotation.flagged_cut_factorization :
  ∀ (u : Fin 20) (x : List Nat × Bool),
    flaggedRun u.val 80 x = forward u (backward u x))
#print axioms Rec0Rotation.CompactCutRotation.flagged_cut_factorization

#check (Rec0Rotation.CompactCutRotation.forward_intertwines :
  ∀ (u : Fin 20) (x : List Nat × Bool),
    flaggedRun u.val 80 (forward u x) = forward u (flaggedRun 0 80 x))
#print axioms Rec0Rotation.CompactCutRotation.forward_intertwines

#check (Rec0Rotation.CompactCutRotation.backward_intertwines :
  ∀ (u : Fin 20) (x : List Nat × Bool),
    flaggedRun 0 80 (backward u x) = backward u (flaggedRun u.val 80 x))
#print axioms Rec0Rotation.CompactCutRotation.backward_intertwines

#check (Rec0Rotation.CompactCutRotation.compactCheck_zero_to_cut :
  ∀ (u : Fin 20) (C : List Nat), compactCheck 0 C = true →
    compactCheck u.val (compactRun 0 C (cutShift u)).1 = true)
#print axioms Rec0Rotation.CompactCutRotation.compactCheck_zero_to_cut

#check (Rec0Rotation.CompactCutRotation.compactCheck_cut_to_zero :
  ∀ (u : Fin 20) (C : List Nat), compactCheck u.val C = true →
    compactCheck 0 (compactRun u.val C (80-cutShift u)).1 = true)
#print axioms Rec0Rotation.CompactCutRotation.compactCheck_cut_to_zero

#check (Rec0Rotation.CompactCutRotation.compactCheck_zero_exists_iff_cut :
  ∀ u : Fin 20,
    (∃ C : List Nat, compactCheck 0 C = true) ↔
      ∃ D : List Nat, compactCheck u.val D = true)
#print axioms Rec0Rotation.CompactCutRotation.compactCheck_zero_exists_iff_cut
