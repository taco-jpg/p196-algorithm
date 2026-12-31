import CompactDonorLateExitObstruction

open Rec0Rotation W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false

#check @Rec0Rotation.CompactDonorLateExitObstruction.donor_three_links_late_exit_bound
#print Rec0Rotation.CompactDonorLateExitObstruction.donor_three_links_late_exit_bound

example
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (j : Epoch) :
    p (at80 j 57)=(⟨0,0,0⟩ : Port) ∧ x (at80 j 57)≤9 ∧
    (q (at80 j 56)).delay+(q (at80 j 56)).hi≤7 ∧
    y (at80 j 56)≤15 ∧ y (at80 j 55)≤7 := by
  exact Rec0Rotation.CompactDonorLateExitObstruction.donor_three_links_late_exit_bound B p q r x y hfirst hsecond hthird j

#print axioms Rec0Rotation.CompactDonorLateExitObstruction.donor_three_links_late_exit_bound

#check @Rec0Rotation.CompactDonorLateExitObstruction.donor_four_links_thirteen_impossible
#print Rec0Rotation.CompactDonorLateExitObstruction.donor_four_links_thirteen_impossible

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch)
    (hthirteen : y (at80 j 53)=13) : False := by
  exact Rec0Rotation.CompactDonorLateExitObstruction.donor_four_links_thirteen_impossible
    B p q r s x y z hfirst hsecond hthird hfourth j hthirteen

#print axioms Rec0Rotation.CompactDonorLateExitObstruction.donor_four_links_thirteen_impossible
