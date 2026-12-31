import CompactDonorLow30One38ModeTwoSixthContact

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry
open Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact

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
    (a (at80 j 45)=7 → (t (at80 j 44)).hi=0) ∧
    b (at80 j 39)=6 ∧ b (at80 j 40)=13 ∧ u (at80 j 39)=(⟨0,1,0⟩ : Port) ∧
    (u (at80 j 40)).lo=1 ∧ (u (at80 j 40)).delay+(u (at80 j 40)).hi+3=b (at80 j 41) ∧
    (u (at80 j 42)).lo=0 ∧ (u (at80 j 42)).delay=b (at80 j 42)+(u (at80 j 42)).hi ∧
    (u (at80 j 44)).lo=(t (at80 j 44)).hi ∧
    ((a (at80 j 45)=3 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=11 ∧ b (at80 j 42)=2 ∧ b (at80 j 43)=10 ∧ b (at80 j 44)=2 ∧
      u (at80 j 41)=(⟨1,0,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port)) ∨
     (a (at80 j 45)=3 ∧ (t (at80 j 44)).hi=1 ∧
      b (at80 j 41)=13 ∧ b (at80 j 42)=7 ∧ b (at80 j 43)=15 ∧ b (at80 j 44)=11 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,0,0⟩ : Port)) ∨
     (a (at80 j 45)=4 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=11 ∧ b (at80 j 42)=3 ∧ b (at80 j 43)=11 ∧ b (at80 j 44)=3 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,0,0⟩ : Port)) ∨
     (a (at80 j 45)=4 ∧ (t (at80 j 44)).hi=1 ∧
      b (at80 j 41)=13 ∧ b (at80 j 42)=7 ∧ b (at80 j 43)=15 ∧ b (at80 j 44)=12 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port)) ∨
     (a (at80 j 45)=7 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=12 ∧ b (at80 j 42)=4 ∧ b (at80 j 43)=12 ∧ b (at80 j 44)=6 ∧
      u (at80 j 41)=(⟨1,0,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port)) ∨
     (a (at80 j 45)=8 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=12 ∧ b (at80 j 42)=5 ∧ b (at80 j 43)=13 ∧ b (at80 j 44)=7 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,0,0⟩ : Port)) ∨
     (a (at80 j 45)=8 ∧ (t (at80 j 44)).hi=1 ∧
      b (at80 j 41)=9 ∧ b (at80 j 42)=9 ∧ b (at80 j 43)=17 ∧ b (at80 j 44)=16 ∧
      u (at80 j 41)=(⟨0,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port))) := by
  exact Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact.b_one_mode_two_zero50_sixth_contact B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact.b_one_mode_two_zero50_sixth_contact
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact.b_one_mode_two_zero50_sixth_contact
