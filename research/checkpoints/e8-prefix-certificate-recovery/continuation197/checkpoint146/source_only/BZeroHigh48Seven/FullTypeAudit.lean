import CompactDonorBZeroHigh48Seven
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
set_option autoImplicit false
set_option Elab.async false
#check @Rec0Rotation.CompactDonorBZeroHigh48Seven.b_zero_seven_links_high48_low_second48
#print Rec0Rotation.CompactDonorBZeroHigh48Seven.b_zero_seven_links_high48_low_second48
#print axioms Rec0Rotation.CompactDonorBZeroHigh48Seven.b_zero_seven_links_high48_low_second48
example
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=0) (hP48 : (p (at80 j 48)).hi=1) :
    (q (at80 j 48)).hi=0 :=
  Rec0Rotation.CompactDonorBZeroHigh48Seven.b_zero_seven_links_high48_low_second48
    B p q r s t u v x y z a b c hfirst hsecond hthird hfourth
    hfifth hsixth hseventh j hB hP48
