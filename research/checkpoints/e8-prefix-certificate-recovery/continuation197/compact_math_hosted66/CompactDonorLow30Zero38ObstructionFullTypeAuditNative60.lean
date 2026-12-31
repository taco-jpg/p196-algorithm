import CompactDonorLow30Zero38Obstruction
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorLow30Zero38Obstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

example
    (B : Branches) (p q r s t u v w : Profile) (x y z a b c d : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v) (heighth : Link v d w)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    (p (at80 j ⟨38,by omega⟩)).hi=1 := by
  exact Rec0Rotation.CompactDonorLow30Zero38Obstruction.b_one_zero_zero_eight_links_high38
    B p q r s t u v w x y z a b c d
    hfirst hsecond hthird hfourth hfifth hsixth hseventh heighth j hB h30 h34 h36

#check @Rec0Rotation.CompactDonorLow30Zero38Obstruction.b_one_zero_zero_eight_links_high38
#print Rec0Rotation.CompactDonorLow30Zero38Obstruction.b_one_zero_zero_eight_links_high38
#print axioms Rec0Rotation.CompactDonorLow30Zero38Obstruction.b_one_zero_zero_eight_links_high38
