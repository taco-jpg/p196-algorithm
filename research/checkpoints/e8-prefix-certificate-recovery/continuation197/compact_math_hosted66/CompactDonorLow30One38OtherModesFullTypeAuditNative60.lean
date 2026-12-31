import CompactDonorLow30One38OtherModes
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38OtherModes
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
    (hmode : a (at80 j ⟨38,by omega⟩)≠2) :
    (r (at80 j ⟨44,by omega⟩)).lo=0 ∧ (r (at80 j ⟨44,by omega⟩)).hi=0 ∧
    ((z (at80 j ⟨41,by omega⟩)=9 ∧
      r (at80 j ⟨42,by omega⟩)=(⟨1,(s (at80 j ⟨42,by omega⟩)).hi,1+(s (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
      s (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
      (s (at80 j ⟨42,by omega⟩)).lo=1 ∧
      (s (at80 j ⟨42,by omega⟩)).delay+9*(s (at80 j ⟨42,by omega⟩)).hi=9 ∧
      (s (at80 j ⟨43,by omega⟩)).lo=0 ∧
      (s (at80 j ⟨43,by omega⟩)).delay=0 ∧
      z (at80 j ⟨42,by omega⟩)=9 ∧
      z (at80 j ⟨43,by omega⟩)=1+(s (at80 j ⟨42,by omega⟩)).hi ∧
      z (at80 j ⟨44,by omega⟩)=3+2*(s (at80 j ⟨42,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi ∧
      (s (at80 j ⟨42,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi≤1 ∧
      r (at80 j ⟨44,by omega⟩)=(⟨0,0,3+2*(s (at80 j ⟨42,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi⟩ : Port)) ∨
     (a (at80 j ⟨38,by omega⟩)=6 ∧
      (t (at80 j ⟨39,by omega⟩)).hi=1 ∧
      z (at80 j ⟨41,by omega⟩)=10 ∧
      r (at80 j ⟨42,by omega⟩)=(⟨1,0,1⟩ : Port) ∧
      (s (at80 j ⟨41,by omega⟩)).lo=1 ∧
      (s (at80 j ⟨41,by omega⟩)).delay=0 ∧
      (s (at80 j ⟨42,by omega⟩)).lo=0 ∧
      (s (at80 j ⟨42,by omega⟩)).delay=(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨42,by omega⟩)).hi ∧
      (s (at80 j ⟨43,by omega⟩)).lo=0 ∧
      (s (at80 j ⟨43,by omega⟩)).delay=0 ∧
      z (at80 j ⟨42,by omega⟩)=(s (at80 j ⟨41,by omega⟩)).hi ∧
      z (at80 j ⟨43,by omega⟩)=2+(s (at80 j ⟨41,by omega⟩)).hi ∧
      z (at80 j ⟨44,by omega⟩)=5+2*(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi ∧
      r (at80 j ⟨44,by omega⟩)=(⟨0,0,5+2*(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi⟩ : Port))) :=
  b_one_one38_other_modes_right B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode

#check @Rec0Rotation.CompactDonorLow30One38OtherModes.b_one_one38_other_modes_right
#print axioms Rec0Rotation.CompactDonorLow30One38OtherModes.b_one_one38_other_modes_right
