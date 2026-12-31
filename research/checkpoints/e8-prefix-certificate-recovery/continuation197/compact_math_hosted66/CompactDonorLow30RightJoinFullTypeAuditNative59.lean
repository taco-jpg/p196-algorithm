import CompactDonorLow30RightJoin

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30RightJoin
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

#print Rec0Rotation.CompactDonorLow30RightJoin.b_one_zero_zero_fourth_data
#print axioms Rec0Rotation.CompactDonorLow30RightJoin.b_one_zero_zero_fourth_data

example
    (B : Branches) (p q r s t : Profile) (x y z v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0) (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    (q (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨38,by omega⟩)).hi=1 ∧
    (q (at80 j ⟨38,by omega⟩)).hi=(q (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨34,by omega⟩)=(⟨(q (at80 j ⟨34,by omega⟩)).hi,(q (at80 j ⟨34,by omega⟩)).hi,3+2*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    r (at80 j ⟨36,by omega⟩)=(⟨1,1,5+(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    z (at80 j ⟨32,by omega⟩)=6+5*(p (at80 j ⟨38,by omega⟩)).hi ∧
    z (at80 j ⟨33,by omega⟩)=6+5*(p (at80 j ⟨38,by omega⟩)).hi ∧
    z (at80 j ⟨34,by omega⟩)+11*(p (at80 j ⟨38,by omega⟩)).hi=13 ∧
    z (at80 j ⟨35,by omega⟩)=7 ∧
    z (at80 j ⟨36,by omega⟩)=14+(p (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨32,by omega⟩)=(⟨(p (at80 j ⟨38,by omega⟩)).hi,(p (at80 j ⟨38,by omega⟩)).hi,9*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    s (at80 j ⟨33,by omega⟩)=(⟨(p (at80 j ⟨38,by omega⟩)).hi,1-(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) ∧
    (s (at80 j ⟨34,by omega⟩)).lo=1-(p (at80 j ⟨38,by omega⟩)).hi ∧
    (s (at80 j ⟨34,by omega⟩)).delay+(p (at80 j ⟨38,by omega⟩)).hi=3+(s (at80 j ⟨34,by omega⟩)).hi ∧
    s (at80 j ⟨35,by omega⟩)=(⟨0,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) ∧
    (s (at80 j ⟨36,by omega⟩)).lo=1 := by
  exact Rec0Rotation.CompactDonorLow30RightJoin.b_one_zero_zero_fourth_data
    B p q r s t x y z v hfirst hsecond hthird hfourth hfifth j hB h30 h34 h36
