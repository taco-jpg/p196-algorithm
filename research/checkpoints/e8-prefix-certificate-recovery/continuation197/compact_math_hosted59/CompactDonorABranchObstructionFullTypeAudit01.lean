import CompactDonorABranchObstruction
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorABranchObstruction
set_option autoImplicit false

example (j : Epoch) (p q : Profile) (x y : Column)
    (hfirst : Link donor x p) (hsecond : Link p y q)
    (hx26 : x (at80 j ⟨26,by omega⟩)=12)
    (hx27 : x (at80 j ⟨27,by omega⟩)=9)
    (hx28 : x (at80 j ⟨28,by omega⟩)=9)
    (hx29 : x (at80 j ⟨29,by omega⟩)=17)
    (hhi : (q (at80 j ⟨27,by omega⟩)).hi≤1) : False :=
  donor_a_zero_window_obstruction j p q x y hfirst hsecond
    hx26 hx27 hx28 hx29 hhi

#check @Rec0Rotation.CompactDonorABranchObstruction.donor_a_zero_window_obstruction
#print axioms Rec0Rotation.CompactDonorABranchObstruction.donor_a_zero_window_obstruction

example (A B : Branches) (p q : Profile) (x : Column)
    (hfirst : Link donor (patchedColumn A B (donorColumn 0)) p)
    (hsecond : Link p x q)
    (hhi : ∀ j : Epoch, (q (at80 j ⟨27,by omega⟩)).hi≤1) :
    ∀ j : Epoch, A j=1 :=
  patched_second_requires_a_one A B p q x hfirst hsecond hhi

#check @Rec0Rotation.CompactDonorABranchObstruction.patched_second_requires_a_one
#print axioms Rec0Rotation.CompactDonorABranchObstruction.patched_second_requires_a_one

example (A B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link donor (patchedColumn A B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) :
    ∀ j : Epoch, A j=1 :=
  patched_third_requires_a_one A B p q r x y hfirst hsecond hthird

#check @Rec0Rotation.CompactDonorABranchObstruction.patched_third_requires_a_one
#print axioms Rec0Rotation.CompactDonorABranchObstruction.patched_third_requires_a_one
