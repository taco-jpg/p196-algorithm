import CompactDonorBOneActualWindow
namespace Root197DonorBOneActualWindowAudit
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
set_option autoImplicit false
example (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port)) :
    BOneReadout p q y j :=
  b_one_second_window B p q y hfirst hsecond hq j hB hp44
example (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port)) :
    BOneReadout p q y j :=
  b_one_third_window B p q r y z hfirst hsecond hthird j hB hp44
#print Rec0Rotation.CompactDonorBOneActualWindow.b_one_second_window
#print axioms Rec0Rotation.CompactDonorBOneActualWindow.b_one_second_window
#print Rec0Rotation.CompactDonorBOneActualWindow.b_one_third_window
#print axioms Rec0Rotation.CompactDonorBOneActualWindow.b_one_third_window
end Root197DonorBOneActualWindowAudit
