import CompactDonorZero50High48Sixth
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorZero50High48Sixth
set_option autoImplicit false
set_option Elab.async false
set_option pp.proofs false
example
    (B : Branches) (p q r s t u : Profile) (y z w v x : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t) (hsixth : Link t x u)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hhigh : (q (at80 j 48)).hi=1) :
    (q (at80 j 46)).hi=0 ∧ r (at80 j 46)=(⟨0,1,9⟩ : Port) ∧
    w (at80 j 45)=4 ∧ w (at80 j 46)=9 ∧
    s (at80 j 45)=(⟨0,1,0⟩ : Port) ∧ s (at80 j 46)=(⟨0,1,0⟩ : Port) ∧
    w (at80 j 47)=18 ∧ w (at80 j 48)=18 ∧
    s (at80 j 48)=(⟨1,0,1⟩ : Port) ∧ w (at80 j 49)=9 ∧
    v (at80 j 47)=9 ∧ v (at80 j 48)=0 ∧
    t (at80 j 47)=(⟨1,1,0⟩ : Port) ∧ (t (at80 j 48)).lo=0 ∧
    v (at80 j 49)=(t (at80 j 48)).hi+(t (at80 j 48)).delay :=
  b_one_zero50_high48_six_links B p q r s t u y z w v x hfirst hsecond hthird hfourth hfifth hsixth j hB hzero hhigh
#print Rec0Rotation.CompactDonorZero50High48Sixth.b_one_zero50_high48_six_links
#print axioms Rec0Rotation.CompactDonorZero50High48Sixth.b_one_zero50_high48_six_links
