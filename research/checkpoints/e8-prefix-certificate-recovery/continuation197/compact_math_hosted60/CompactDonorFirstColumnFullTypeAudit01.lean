import CompactDonorFirstColumn

open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactSpatialOutgoingTransfer

example (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p) :
    ∃ A B : Branches,
      x=patchedColumn A B (donorColumn 0) ∧ patchedProfile A B p=p :=
  Rec0Rotation.CompactDonorFirstColumn.donor_first_column_complete x p h hp

example (x y : Column) (p q : Profile)
    (h : Link (donorProfile 0) x p) (hn : Link p y q) :
    ∃ A B : Branches,
      x=patchedColumn A B (donorColumn 0) ∧ patchedProfile A B p=p :=
  Rec0Rotation.CompactDonorFirstColumn.donor_two_links_first_column x y p q h hn

example (x : Column) :
    (∃ p : Profile, ValidProfile p ∧ Link (donorProfile 0) x p) ↔
      ∃ A B : Branches, x=patchedColumn A B (donorColumn 0) :=
  Rec0Rotation.CompactDonorFirstColumn.donor_first_column_iff x

#check @Rec0Rotation.CompactDonorFirstColumn.donor_first_column_complete
#check @Rec0Rotation.CompactDonorFirstColumn.donor_two_links_first_column
#check @Rec0Rotation.CompactDonorFirstColumn.donor_first_column_iff
#print axioms Rec0Rotation.CompactDonorFirstColumn.donor_first_column_complete
#print axioms Rec0Rotation.CompactDonorFirstColumn.donor_two_links_first_column
#print axioms Rec0Rotation.CompactDonorFirstColumn.donor_first_column_iff
