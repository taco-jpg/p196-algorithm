import CompactDonorZero50High48Contact
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorZero50High48Contact
set_option autoImplicit false
set_option Elab.async false
example
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (hs : ∀ i : Time, Valid i.val (s i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hhigh : (q (at80 j 48)).hi=1) :
    z (at80 j 47)=14 ∧
    z (at80 j 46)=8+9*(q (at80 j 46)).hi ∧
    z (at80 j 45)=4+4*(q (at80 j 46)).hi ∧
    r (at80 j 45)=(⟨0,(q (at80 j 46)).hi,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,1,0⟩ : Port) ∧
    (r (at80 j 46)).lo=(q (at80 j 46)).hi ∧
    (r (at80 j 46)).delay+(q (at80 j 46)).hi=8+(r (at80 j 46)).hi ∧
    r (at80 j 48)=(⟨1,1,9⟩ : Port) ∧
    w (at80 j 47)=18 ∧ w (at80 j 48)=18 ∧
    s (at80 j 47)=(⟨1,1,0⟩ : Port) :=
  b_one_zero50_high48_contact B p q r s y z w hfirst hsecond hthird hfourth hs j hB hzero hhigh
#print Rec0Rotation.CompactDonorZero50High48Contact.b_one_zero50_high48_contact
#print axioms Rec0Rotation.CompactDonorZero50High48Contact.b_one_zero50_high48_contact
