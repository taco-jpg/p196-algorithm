import CompactDonorZero50High48Seventh
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorZero50High48Seventh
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
    2≤(u (at80 j 47)).hi :=
  b_one_zero50_high48_sixth_nonbinary B p q r s t u y z w v x hfirst hsecond hthird hfourth hfifth hsixth j hB hzero hhigh
#print Rec0Rotation.CompactDonorZero50High48Seventh.b_one_zero50_high48_sixth_nonbinary
#print axioms Rec0Rotation.CompactDonorZero50High48Seventh.b_one_zero50_high48_sixth_nonbinary

example
    (B : Branches) (p q r s t u a : Profile) (y z w v x c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t) (hsixth : Link t x u)
    (hseventh : Link u c a)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    (q (at80 j 48)).hi=0 :=
  b_one_seven_links_zero50_low48 B p q r s t u a y z w v x c hfirst hsecond hthird hfourth hfifth hsixth hseventh j hB hzero
#print Rec0Rotation.CompactDonorZero50High48Seventh.b_one_seven_links_zero50_low48
#print axioms Rec0Rotation.CompactDonorZero50High48Seventh.b_one_seven_links_zero50_low48
