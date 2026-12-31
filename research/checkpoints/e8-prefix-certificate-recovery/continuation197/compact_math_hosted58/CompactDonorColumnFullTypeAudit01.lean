import CompactDonorColumn

open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false
set_option Elab.async false

example (u : Nat) :
    ∀ i : Time, Valid i.val (donorProfile u i) :=
  donor_profile_valid u

example (u : Nat) (hu : u≤18) :
    Link (donorProfile u) (donorColumn u) (donorProfile (u+1)) :=
  donor_column_link u hu

example (u : Nat) (hu : u≤18) :
    adjacentB (donorProfile u) (donorProfile (u+1))=true ∧
      rebuild (donorProfile u) (donorProfile (u+1))=donorColumn u :=
  donor_column_decodes u hu

example (A B : Branches) :
    Link donor (patchedColumn A B (donorColumn 0))
      (patchedProfile A B (donorProfile 1)) ∧
      ∀ i : Time, Valid i.val (patchedProfile A B (donorProfile 1) i) :=
  zero_cut_branch_family A B

#check @Rec0Rotation.CompactDonorColumn.donor_profile_valid
#print axioms Rec0Rotation.CompactDonorColumn.donor_profile_valid
#check @Rec0Rotation.CompactDonorColumn.donor_column_link
#print axioms Rec0Rotation.CompactDonorColumn.donor_column_link
#check @Rec0Rotation.CompactDonorColumn.donor_column_decodes
#print axioms Rec0Rotation.CompactDonorColumn.donor_column_decodes
#check @Rec0Rotation.CompactDonorColumn.zero_cut_branch_family
#print axioms Rec0Rotation.CompactDonorColumn.zero_cut_branch_family
