import CompactDonorSecondSeam4952
namespace Root197DonorSecondSeam4952Audit
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorSecondSeam4952
set_option autoImplicit false
example (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) : SeamData p q y j :=
  donor_second_seam B p q y hfirst hsecond hq j
example (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port)) :
    SeamData p q y j ∧
    1≤(p (at80 j 50)).hi+(p (at80 j 52)).hi ∧
    (q (at80 j 48)).delay+(q (at80 j 48)).hi+1=
      2*(p (at80 j 52)).hi+5*(p (at80 j 50)).hi :=
  b_one_high_seam B p q y hfirst hsecond hq j hB hp44
#print Rec0Rotation.CompactDonorSecondSeam4952.donor_second_seam
#print axioms Rec0Rotation.CompactDonorSecondSeam4952.donor_second_seam
#print Rec0Rotation.CompactDonorSecondSeam4952.b_one_high_seam
#print axioms Rec0Rotation.CompactDonorSecondSeam4952.b_one_high_seam
end Root197DonorSecondSeam4952Audit
