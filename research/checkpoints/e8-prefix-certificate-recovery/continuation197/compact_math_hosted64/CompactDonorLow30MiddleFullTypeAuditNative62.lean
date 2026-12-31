import CompactDonorLow30Middle

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Middle
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

#print Rec0Rotation.CompactDonorLow30Middle.zero_zero_middle
#print axioms Rec0Rotation.CompactDonorLow30Middle.zero_zero_middle

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (hs : ∀ i : Time, Valid i.val (s i)) (j : Epoch)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0) (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    q (at80 j ⟨36,by omega⟩)=(⟨0,1,2+4*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨33,by omega⟩)=1+(p (at80 j ⟨38,by omega⟩)).hi+5*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=3+2*(p (at80 j ⟨38,by omega⟩)).hi+9*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=6+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=12+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    r (at80 j ⟨32,by omega⟩)=(⟨0,1-(q (at80 j ⟨34,by omega⟩)).hi,(p (at80 j ⟨38,by omega⟩)).hi+6*(q (at80 j ⟨34,by omega⟩)).hi⟩ : Port) ∧
    r (at80 j ⟨33,by omega⟩)=(⟨0,1-(q (at80 j ⟨34,by omega⟩)).hi,0⟩ : Port) ∧
    (r (at80 j ⟨34,by omega⟩)).lo=(q (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨34,by omega⟩)).delay+(q (at80 j ⟨34,by omega⟩)).hi=3+2*(p (at80 j ⟨38,by omega⟩)).hi+(r (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (r (at80 j ⟨36,by omega⟩)).lo=1 ∧
    (r (at80 j ⟨36,by omega⟩)).delay+(r (at80 j ⟨36,by omega⟩)).hi+2+4*(p (at80 j ⟨38,by omega⟩)).hi=y (at80 j ⟨37,by omega⟩) ∧
    z (at80 j ⟨32,by omega⟩)+4*(q (at80 j ⟨34,by omega⟩)).hi=10+(p (at80 j ⟨38,by omega⟩)).hi := by
  exact Rec0Rotation.CompactDonorLow30Middle.zero_zero_middle
    B p q r s x y z hfirst hsecond hthird hfourth hs j h30 h34 h36
