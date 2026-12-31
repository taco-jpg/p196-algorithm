import CompactDonorLow30One38ModeTwoMiddleCarry
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry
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
    z (at80 j 45)=2+4*(r (at80 j 46)).hi ∧
    z (at80 j 46)=4+9*(r (at80 j 46)).hi ∧
    s (at80 j 45)=(⟨0,(r (at80 j 46)).hi,0⟩ : Port) ∧
    s (at80 j 44)=(⟨1,0,2+4*(r (at80 j 46)).hi⟩ : Port) ∧
    (s (at80 j 46)).lo=(r (at80 j 46)).hi ∧
    (s (at80 j 46)).delay+(r (at80 j 46)).hi=4+(s (at80 j 46)).hi ∧
    a (at80 j 44)=1+4*(r (at80 j 46)).hi ∧
    a (at80 j 43)=10+2*(r (at80 j 46)).hi ∧
    t (at80 j 43)=(⟨1,1,0⟩ : Port) :=
  b_one_mode_two_zero50_middle_carries B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry.b_one_mode_two_zero50_middle_carries
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry.b_one_mode_two_zero50_middle_carries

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
    (r (at80 j 46)).hi=0 ∧
    z (at80 j 45)=2 ∧ z (at80 j 46)=4 ∧
    s (at80 j 45)=(⟨0,0,0⟩ : Port) ∧
    s (at80 j 44)=(⟨1,0,2⟩ : Port) ∧
    (s (at80 j 46)).lo=0 ∧
    (s (at80 j 46)).delay=4+(s (at80 j 46)).hi ∧
    a (at80 j 44)=1 ∧ a (at80 j 43)=10 ∧
    t (at80 j 43)=(⟨1,1,0⟩ : Port) :=
  b_one_mode_two_zero50_zero46 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry.b_one_mode_two_zero50_zero46
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry.b_one_mode_two_zero50_zero46
