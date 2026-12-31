import CompactDonorLow30Zero38
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorLow30Zero38
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

example
    (B : Branches) (p q r s t u : Profile) (x y z v w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s v t) (hsixth : Link t w u)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=0) :
    (q (at80 j ⟨44,by omega⟩)).hi=1 ∧
    r (at80 j ⟨38,by omega⟩)=(⟨1,1,8⟩ : Port) ∧
    r (at80 j ⟨40,by omega⟩)=(⟨0,0,3⟩ : Port) ∧
    s (at80 j ⟨34,by omega⟩)=(⟨1,0,3⟩ : Port) ∧
    s (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port) ∧
    s (at80 j ⟨37,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (s (at80 j ⟨38,by omega⟩)).lo=1 ∧
    (s (at80 j ⟨38,by omega⟩)).delay=2+(s (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (s (at80 j ⟨40,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨40,by omega⟩)).delay+(s (at80 j ⟨40,by omega⟩)).hi+3=
      z (at80 j ⟨41,by omega⟩) ∧
    v (at80 j ⟨32,by omega⟩)=0 ∧
    v (at80 j ⟨33,by omega⟩)=10 ∧
    v (at80 j ⟨34,by omega⟩)=1 ∧
    v (at80 j ⟨35,by omega⟩)=5 ∧
    v (at80 j ⟨36,by omega⟩)=10 ∧
    t (at80 j ⟨32,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
    t (at80 j ⟨33,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (t (at80 j ⟨34,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨34,by omega⟩)).delay=1+(t (at80 j ⟨34,by omega⟩)).hi ∧
    t (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (t (at80 j ⟨36,by omega⟩)).lo=1 := by
  exact Rec0Rotation.CompactDonorLow30Zero38.b_one_zero38_six_links
    B p q r s t u x y z v w hfirst hsecond hthird hfourth hfifth hsixth j hB h30 h34 h36 h38

#check @Rec0Rotation.CompactDonorLow30Zero38.b_one_zero38_six_links
#print Rec0Rotation.CompactDonorLow30Zero38.b_one_zero38_six_links
#print axioms Rec0Rotation.CompactDonorLow30Zero38.b_one_zero38_six_links
