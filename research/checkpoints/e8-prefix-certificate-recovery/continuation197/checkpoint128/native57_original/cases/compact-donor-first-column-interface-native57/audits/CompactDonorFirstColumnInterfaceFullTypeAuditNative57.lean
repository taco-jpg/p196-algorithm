import CompactDonorFirstColumnInterface

open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn

example (B : Branches) :
    patchedColumn (fun _ => 1) B (donorColumn 0)=
      Rec0Rotation.CompactDonorSecondBranchPatch.firstColumn B :=
  Rec0Rotation.CompactDonorFirstColumnInterface.patch_one_eq_firstColumn B

example (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=Rec0Rotation.CompactDonorSecondBranchPatch.firstColumn B ∧
      patchedProfile (fun _ => 1) B p=p :=
  Rec0Rotation.CompactDonorFirstColumnInterface.donor_three_links_firstColumn
    x y z p q r h0 h1 h2

#check @Rec0Rotation.CompactDonorFirstColumnInterface.patch_one_eq_firstColumn
#check @Rec0Rotation.CompactDonorFirstColumnInterface.donor_three_links_firstColumn
#print axioms Rec0Rotation.CompactDonorFirstColumnInterface.patch_one_eq_firstColumn
#print axioms Rec0Rotation.CompactDonorFirstColumnInterface.donor_three_links_firstColumn
