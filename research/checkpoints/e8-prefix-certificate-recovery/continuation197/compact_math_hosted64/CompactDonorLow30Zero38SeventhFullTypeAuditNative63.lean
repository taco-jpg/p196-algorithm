import CompactDonorLow30Zero38Seventh
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorLow30Zero38Seventh
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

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
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=0) :
    s (at80 j ⟨38,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
    (s (at80 j ⟨40,by omega⟩)).delay=9 ∧
    z (at80 j ⟨41,by omega⟩)=12+(s (at80 j ⟨40,by omega⟩)).hi ∧
    r (at80 j ⟨42,by omega⟩)=(⟨1,0,5⟩ : Port) ∧
    a (at80 j ⟨37,by omega⟩)=3 ∧
    a (at80 j ⟨38,by omega⟩)=6 ∧
    a (at80 j ⟨39,by omega⟩)=9 ∧
    a (at80 j ⟨40,by omega⟩)=9 ∧
    t (at80 j ⟨34,by omega⟩)=(⟨0,0,1⟩ : Port) ∧
    t (at80 j ⟨36,by omega⟩)=(⟨1,0,3⟩ : Port) ∧
    t (at80 j ⟨37,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (t (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨38,by omega⟩)).delay=6+(t (at80 j ⟨38,by omega⟩)).hi ∧
    t (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    b (at80 j ⟨32,by omega⟩)=9 ∧
    b (at80 j ⟨33,by omega⟩)=9 ∧
    b (at80 j ⟨34,by omega⟩)=0 ∧
    b (at80 j ⟨35,by omega⟩)=1 ∧
    b (at80 j ⟨36,by omega⟩)=2 ∧
    u (at80 j ⟨32,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
    u (at80 j ⟨33,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (u (at80 j ⟨34,by omega⟩)).lo=0 ∧
    (u (at80 j ⟨34,by omega⟩)).delay=(u (at80 j ⟨34,by omega⟩)).hi ∧
    u (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (u (at80 j ⟨36,by omega⟩)).lo=0 := by
  exact Rec0Rotation.CompactDonorLow30Zero38Seventh.b_one_zero38_seven_links
    B p q r s t u v x y z a b c hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38

#check @Rec0Rotation.CompactDonorLow30Zero38Seventh.b_one_zero38_seven_links
#print Rec0Rotation.CompactDonorLow30Zero38Seventh.b_one_zero38_seven_links
#print axioms Rec0Rotation.CompactDonorLow30Zero38Seventh.b_one_zero38_seven_links
