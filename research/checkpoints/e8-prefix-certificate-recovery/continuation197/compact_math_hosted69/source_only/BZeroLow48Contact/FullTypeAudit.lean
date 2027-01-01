import CompactDonorBZeroLow48Contact

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorBZeroLow48Contact.b_zero_low48_four_links_contacts
#print Rec0Rotation.CompactDonorBZeroLow48Contact.b_zero_low48_four_links_contacts

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0) :
    (p (at80 j 50)).hi=1 ∧
    ((y (at80 j 45)=9 ∧ (q (at80 j 48)).hi=0 ∧
      (p (at80 j 52)).hi=(q (at80 j 46)).hi ∧
      y (at80 j 46)=9 ∧ y (at80 j 47)=1+(p (at80 j 52)).hi ∧
      y (at80 j 48)=3+2*(p (at80 j 52)).hi ∧
      r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
      r (at80 j 46)=(⟨1,(p (at80 j 52)).hi,9-9*(p (at80 j 52)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,1,0⟩ : Port) ∧ (r (at80 j 48)).lo=0 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+3+2*(p (at80 j 52)).hi=
        y (at80 j 49)) ∨
    (y (at80 j 45)=10 ∧ (p (at80 j 52)).hi=1 ∧
      (q (at80 j 46)).hi=0 ∧ (q (at80 j 48)).hi=0 ∧
      y (at80 j 46)=0 ∧ y (at80 j 47)=2 ∧ y (at80 j 48)=5 ∧
      r (at80 j 45)=(⟨1,0,0⟩ : Port) ∧
      r (at80 j 46)=(⟨0,(r (at80 j 46)).hi,(r (at80 j 46)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,1,0⟩ : Port) ∧ (r (at80 j 48)).lo=0 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+5=y (at80 j 49)) ∨
    (y (at80 j 45)=12 ∧ (q (at80 j 46)).hi=0 ∧ (q (at80 j 48)).hi=1 ∧
      y (at80 j 46)=4+(p (at80 j 52)).hi ∧
      y (at80 j 47)=6+(p (at80 j 52)).hi ∧
      y (at80 j 48)=12+2*(p (at80 j 52)).hi ∧
      r (at80 j 45)=(⟨1,(p (at80 j 52)).hi,0⟩ : Port) ∧
      r (at80 j 46)=(⟨0,(r (at80 j 46)).hi,
        4+(p (at80 j 52)).hi+(r (at80 j 46)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (r (at80 j 48)).lo=1 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+2+2*(p (at80 j 52)).hi=
        y (at80 j 49))) := by
  exact Rec0Rotation.CompactDonorBZeroLow48Contact.b_zero_low48_four_links_contacts
    B p q r s x y z hfirst hsecond hthird hfourth j hB h48

#print axioms Rec0Rotation.CompactDonorBZeroLow48Contact.b_zero_low48_four_links_contacts
