import CompactDonorFirstCarryRestrictions
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false

example
    (B : Branches) (p q : Profile) (x : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hq : ∀ i : Time, Valid i.val (q i)) :
    ∀ j : Epoch,
      p (at80 j ⟨26,by omega⟩)=(⟨1,0,7⟩ : Port) ∧
      p (at80 j ⟨32,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
      (B j=1 → p (at80 j ⟨44,by omega⟩)=(⟨0,0,6⟩ : Port)) :=
  Rec0Rotation.CompactDonorFirstCarryRestrictions.patched_second_first_carries B p q x hfirst hsecond hq

#check @Rec0Rotation.CompactDonorFirstCarryRestrictions.patched_second_first_carries
#print axioms Rec0Rotation.CompactDonorFirstCarryRestrictions.patched_second_first_carries

example
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) :
    ∀ j : Epoch,
      p (at80 j ⟨26,by omega⟩)=(⟨1,0,7⟩ : Port) ∧
      p (at80 j ⟨32,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
      (B j=1 → p (at80 j ⟨44,by omega⟩)=(⟨0,0,6⟩ : Port)) :=
  Rec0Rotation.CompactDonorFirstCarryRestrictions.patched_third_first_carries B p q r x y hfirst hsecond hthird

#check @Rec0Rotation.CompactDonorFirstCarryRestrictions.patched_third_first_carries
#print axioms Rec0Rotation.CompactDonorFirstCarryRestrictions.patched_third_first_carries

example
    (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch,
        p (at80 j ⟨26,by omega⟩)=(⟨1,0,7⟩ : Port) ∧
        p (at80 j ⟨32,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
        (B j=1 → p (at80 j ⟨44,by omega⟩)=(⟨0,0,6⟩ : Port)) :=
  Rec0Rotation.CompactDonorFirstCarryRestrictions.donor_three_links_first_carries x y z p q r h0 h1 h2

#check @Rec0Rotation.CompactDonorFirstCarryRestrictions.donor_three_links_first_carries
#print axioms Rec0Rotation.CompactDonorFirstCarryRestrictions.donor_three_links_first_carries

