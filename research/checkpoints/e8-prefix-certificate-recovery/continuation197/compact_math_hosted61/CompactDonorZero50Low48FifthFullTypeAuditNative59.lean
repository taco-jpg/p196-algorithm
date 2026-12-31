import CompactDonorZero50Low48Fifth
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorZero50Low48Fifth
set_option autoImplicit false
set_option Elab.async false
set_option pp.proofs false
example
    (B : Branches) (p q r s t : Profile) (y z w v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hlow : (q (at80 j 48)).hi=0) :
    (r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧
      w (at80 j 47)=4 ∧ w (at80 j 48)=9 ∧
      s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (s (at80 j 48)).hi=0) ∨
    (r (at80 j 48)=(⟨0,1,8⟩ : Port) ∧
      w (at80 j 47)=8 ∧ w (at80 j 48)=18 ∧
      s (at80 j 47)=(⟨0,1,0⟩ : Port)) :=
  b_one_zero50_low48_five_links B p q r s t y z w v hfirst hsecond hthird hfourth hfifth j hB hzero hlow
#print Rec0Rotation.CompactDonorZero50Low48Fifth.b_one_zero50_low48_five_links
#print axioms Rec0Rotation.CompactDonorZero50Low48Fifth.b_one_zero50_low48_five_links
