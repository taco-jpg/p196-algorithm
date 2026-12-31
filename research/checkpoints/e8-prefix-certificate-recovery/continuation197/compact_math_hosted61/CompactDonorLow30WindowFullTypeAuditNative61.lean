import CompactDonorLow30Window

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

#print Rec0Rotation.CompactDonorLow30Window.patched_low30_readout
#print axioms Rec0Rotation.CompactDonorLow30Window.patched_low30_readout

example
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (hzero : (p (at80 j ⟨30,by omega⟩)).hi=0) :
    q (at80 j ⟨28,by omega⟩)=(⟨0,1,3⟩ : Port) ∧
    q (at80 j ⟨29,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    q (at80 j ⟨30,by omega⟩)=(⟨0,0,4⟩ : Port) ∧
    q (at80 j ⟨31,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    q (at80 j ⟨32,by omega⟩)=(⟨0,0,4*(p (at80 j ⟨34,by omega⟩)).hi+2*(p (at80 j ⟨36,by omega⟩)).hi⟩ : Port) ∧
    y (at80 j ⟨28,by omega⟩)=13 ∧
    y (at80 j ⟨29,by omega⟩)=12+(p (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨30,by omega⟩)=5+2*(p (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨36,by omega⟩)).hi ∧
    y (at80 j ⟨31,by omega⟩)=9+2*(p (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨36,by omega⟩)).hi ∧
    y (at80 j ⟨32,by omega⟩)=4*(p (at80 j ⟨34,by omega⟩)).hi+2*(p (at80 j ⟨36,by omega⟩)).hi ∧
    r (at80 j ⟨29,by omega⟩)=(⟨1,(p (at80 j ⟨36,by omega⟩)).hi,0⟩ : Port) ∧
    r (at80 j ⟨31,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (r (at80 j ⟨28,by omega⟩)).lo=1 ∧
    (r (at80 j ⟨28,by omega⟩)).delay+(r (at80 j ⟨28,by omega⟩)).hi=9+(p (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨30,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨30,by omega⟩)).delay=5+2*(p (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨36,by omega⟩)).hi+(r (at80 j ⟨30,by omega⟩)).hi := by
  exact Rec0Rotation.CompactDonorLow30Window.patched_low30_readout
    B p q r x y hfirst hsecond hthird hr j hzero

#print Rec0Rotation.CompactDonorLow30Window.zero_zero_requires_high36
#print axioms Rec0Rotation.CompactDonorLow30Window.zero_zero_requires_high36

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (hs : ∀ i : Time, Valid i.val (s i)) (j : Epoch)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0) (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    (q (at80 j ⟨36,by omega⟩)).hi=1 := by
  exact Rec0Rotation.CompactDonorLow30Window.zero_zero_requires_high36
    B p q r s x y z hfirst hsecond hthird hfourth hs j h30 h34 h36
