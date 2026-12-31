import CompactDonorZero50Low48Contact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorZero50Low48Contact
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false
#print Rec0Rotation.CompactDonorZero50Low48Contact.LowContact
#check @Rec0Rotation.CompactDonorZero50Low48Contact.b_one_zero50_low48_contact
example
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (hs : ∀ i : Time, Valid i.val (s i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hlow : (q (at80 j 48)).hi=0) :
    z (at80 j 47)=10 ∧
    z (at80 j 46)=4+9*(q (at80 j 46)).hi ∧
    z (at80 j 45)=2+4*(q (at80 j 46)).hi ∧
    r (at80 j 45)=(⟨0,(q (at80 j 46)).hi,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=(q (at80 j 46)).hi ∧
    (r (at80 j 46)).delay+(q (at80 j 46)).hi=4+(r (at80 j 46)).hi ∧
    LowContact (r (at80 j 48)) (s (at80 j 47)) (s (at80 j 48))
      (w (at80 j 47)) (w (at80 j 48)) := by
  exact b_one_zero50_low48_contact B p q r s y z w hfirst hsecond hthird hfourth hs j hB hzero hlow
#print Rec0Rotation.CompactDonorZero50Low48Contact.b_one_zero50_low48_contact
#print axioms Rec0Rotation.CompactDonorZero50Low48Contact.b_one_zero50_low48_contact
