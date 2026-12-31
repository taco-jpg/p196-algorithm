import CompactDonorLow30One38Middle
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38Middle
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
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1) :
    s (at80 j ⟨38,by omega⟩)=(⟨0,0,2⟩ : Port) ∧
    (t (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨38,by omega⟩)).delay=a (at80 j ⟨38,by omega⟩)+(t (at80 j ⟨38,by omega⟩)).hi ∧
    ((a (at80 j ⟨37,by omega⟩)=10 ∧ a (at80 j ⟨38,by omega⟩)=1 ∧ a (at80 j ⟨39,by omega⟩)=3 ∧ a (at80 j ⟨40,by omega⟩)=8 ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port) ∧ t (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port)) ∨
    (a (at80 j ⟨37,by omega⟩)=10 ∧ a (at80 j ⟨38,by omega⟩)=2 ∧ a (at80 j ⟨39,by omega⟩)=4 ∧ a (at80 j ⟨40,by omega⟩)=9 ∧
      (s (at80 j ⟨40,by omega⟩)).delay=9 ∧ t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port)) ∨
    (a (at80 j ⟨37,by omega⟩)=12 ∧ a (at80 j ⟨38,by omega⟩)=6 ∧ a (at80 j ⟨39,by omega⟩)=8 ∧
      a (at80 j ⟨40,by omega⟩)=17+(t (at80 j ⟨39,by omega⟩)).hi ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,1,7+(t (at80 j ⟨39,by omega⟩)).hi⟩ : Port) ∧
      t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      (t (at80 j ⟨39,by omega⟩)).lo=0 ∧ (t (at80 j ⟨39,by omega⟩)).delay=0)) :=
  b_one_one38_middle_modes B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38

#check @Rec0Rotation.CompactDonorLow30One38Middle.b_one_one38_middle_modes
#print axioms Rec0Rotation.CompactDonorLow30One38Middle.b_one_one38_middle_modes
