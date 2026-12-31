import CompactDonorLow30One38
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorLow30One38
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
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1) :
    (q (at80 j ⟨44,by omega⟩)).hi=0 ∧
    r (at80 j ⟨38,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    r (at80 j ⟨40,by omega⟩)=(⟨0,0,1⟩ : Port) ∧
    s (at80 j ⟨34,by omega⟩)=(⟨0,1,3⟩ : Port) ∧
    s (at80 j ⟨36,by omega⟩)=(⟨1,0,5⟩ : Port) ∧
    s (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (s (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨38,by omega⟩)).delay=2+(s (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (s (at80 j ⟨40,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨40,by omega⟩)).delay+(s (at80 j ⟨40,by omega⟩)).hi+1=
      z (at80 j ⟨41,by omega⟩) ∧
    z (at80 j ⟨37,by omega⟩)=10 ∧
    z (at80 j ⟨38,by omega⟩)=2 ∧
    z (at80 j ⟨39,by omega⟩)=10 ∧
    z (at80 j ⟨40,by omega⟩)=1 ∧
    a (at80 j ⟨32,by omega⟩)=18 ∧
    a (at80 j ⟨33,by omega⟩)=9 ∧
    a (at80 j ⟨34,by omega⟩)=9 ∧
    a (at80 j ⟨35,by omega⟩)=12 ∧
    a (at80 j ⟨36,by omega⟩)=4 ∧
    (t (at80 j ⟨32,by omega⟩)).lo=1 ∧
    (t (at80 j ⟨32,by omega⟩)).delay+(t (at80 j ⟨32,by omega⟩)).hi=1 ∧
    t (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    t (at80 j ⟨34,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    t (at80 j ⟨35,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (t (at80 j ⟨36,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨36,by omega⟩)).delay+(t (at80 j ⟨36,by omega⟩)).hi+4=
      a (at80 j ⟨37,by omega⟩) := by
  exact Rec0Rotation.CompactDonorLow30One38.b_one_one38_seven_links
    B p q r s t u v x y z a b c hfirst hsecond hthird hfourth hfifth hsixth hseventh j hB h30 h34 h36 h38

#check @Rec0Rotation.CompactDonorLow30One38.b_one_one38_seven_links
#print Rec0Rotation.CompactDonorLow30One38.b_one_one38_seven_links
#print axioms Rec0Rotation.CompactDonorLow30One38.b_one_one38_seven_links
