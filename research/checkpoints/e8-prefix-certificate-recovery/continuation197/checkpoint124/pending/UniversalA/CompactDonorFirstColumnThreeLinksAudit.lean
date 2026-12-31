import CompactDonorFirstColumnThreeLinks

open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn

example (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p :=
  Rec0Rotation.CompactDonorFirstColumnThreeLinks.donor_three_links_first_column
    x y z p q r h0 h1 h2

#check @Rec0Rotation.CompactDonorFirstColumnThreeLinks.donor_three_links_first_column
#print axioms Rec0Rotation.CompactDonorFirstColumnThreeLinks.donor_three_links_first_column
