import CompactDonorLow30One38ModeTwoTail49
open W20Spatial
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorLow30One38ModeTwoTail49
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
    (s (at80 j 48)).hi=0 ∧ (s (at80 j 48)).lo=1 ∧
    (s (at80 j 48)).delay+8=z (at80 j 49) ∧
    a (at80 j 48)+9=z (at80 j 49) ∧ a (at80 j 48)≤5 ∧
    10≤a (at80 j 47) ∧ a (at80 j 47)≤12 ∧
    t (at80 j 47)=(⟨1,(t (at80 j 47)).hi,0⟩ : Port) ∧
    2*a (at80 j 47)+(t (at80 j 47)).hi=z (at80 j 49)+11 ∧
    (t (at80 j 48)).lo=0 ∧
    a (at80 j 49)=a (at80 j 48)+(t (at80 j 48)).hi+(t (at80 j 48)).delay :=
  b_one_mode_two_zero50_tail49 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero

#print Rec0Rotation.CompactDonorLow30One38ModeTwoTail49.b_one_mode_two_zero50_tail49
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoTail49.b_one_mode_two_zero50_tail49
