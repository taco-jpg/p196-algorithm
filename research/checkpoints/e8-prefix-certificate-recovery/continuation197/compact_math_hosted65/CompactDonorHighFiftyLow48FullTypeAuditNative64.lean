import CompactDonorHighFiftyLow48
namespace Rec0Rotation.CompactDonorHighFiftyLow48Audit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorHighFiftyLow48
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorHighFiftyLow48.b_one_four_links_high_fifty_low48
#print Rec0Rotation.CompactDonorHighFiftyLow48.b_one_four_links_high_fifty_low48
example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    (q (at80 j 48)).hi=0 ∧
    y (at80 j 47)=11+(p (at80 j 52)).hi ∧
    r (at80 j 47)=(⟨1,1,0⟩ : Port) := by
  exact b_one_four_links_high_fifty_low48 B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
#print axioms Rec0Rotation.CompactDonorHighFiftyLow48.b_one_four_links_high_fifty_low48

end Rec0Rotation.CompactDonorHighFiftyLow48Audit
