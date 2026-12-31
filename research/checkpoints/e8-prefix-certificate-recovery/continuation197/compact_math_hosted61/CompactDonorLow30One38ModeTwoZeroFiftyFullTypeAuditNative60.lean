import CompactDonorLow30One38ModeTwoZeroFifty
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
set_option autoImplicit false
set_option Elab.async false
set_option pp.proofs false

example
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1)
    (hmode : a (at80 j ⟨38,by omega⟩)=2)
    (hzero : (p (at80 j 50)).hi=0) :
    s (at80 j 40)=(⟨0,1,9⟩ : Port) ∧
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,1,0⟩ : Port) ∧
    (q (at80 j 46)).hi=0 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=2 ∧ y (at80 j 46)=4 ∧ y (at80 j 47)=10 ∧
    r (at80 j 45)=(⟨0,0,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=0 ∧
    (r (at80 j 46)).delay=4+(r (at80 j 46)).hi :=
  b_one_mode_two_zero_fifty B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty.b_one_mode_two_zero_fifty
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty.b_one_mode_two_zero_fifty
