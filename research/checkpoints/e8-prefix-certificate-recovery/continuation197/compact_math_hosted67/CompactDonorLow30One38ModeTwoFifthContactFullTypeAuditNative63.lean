import CompactDonorLow30One38ModeTwoFifthContact

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38ModeTwo
open Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
open Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry
open Rec0Rotation.CompactDonorLow30One38ModeTwoTail49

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
    s (at80 j 42)=(⟨0,0,2⟩ : Port) := by
  exact Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact.b_one_mode_two_zero50_port42 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact.b_one_mode_two_zero50_port42
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact.b_one_mode_two_zero50_port42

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
    s (at80 j 42)=(⟨0,0,2⟩ : Port) ∧
    a (at80 j 41)=3 ∧ a (at80 j 42)=8 ∧
    t (at80 j 40)=(⟨0,1,3⟩ : Port) ∧
    t (at80 j 41)=(⟨0,1,0⟩ : Port) ∧
    t (at80 j 42)=(⟨0,0,8⟩ : Port) ∧
    (t (at80 j 45)).lo=0 ∧ (t (at80 j 45)).delay=0 ∧
    (t (at80 j 46)).lo=(s (at80 j 46)).hi ∧
    (t (at80 j 46)).delay+(s (at80 j 46)).hi+4=
      a (at80 j 47)+(t (at80 j 46)).hi ∧
    (((s (at80 j 46)).hi=0 ∧ a (at80 j 45)=3 ∧ a (at80 j 46)=6 ∧
        a (at80 j 47)=10 ∧ (t (at80 j 45)).hi=0) ∨
     ((s (at80 j 46)).hi=0 ∧ a (at80 j 45)=3 ∧ a (at80 j 46)=7 ∧
        a (at80 j 47)=11 ∧ (t (at80 j 45)).hi=1) ∨
     ((s (at80 j 46)).hi=0 ∧ a (at80 j 45)=4 ∧ a (at80 j 46)=8 ∧
        a (at80 j 47)=12 ∧ (t (at80 j 45)).hi=0) ∨
     ((s (at80 j 46)).hi=1 ∧ a (at80 j 45)=7 ∧ a (at80 j 46)=15 ∧
        a (at80 j 47)=10 ∧ (t (at80 j 45)).hi=1) ∨
     ((s (at80 j 46)).hi=1 ∧ a (at80 j 45)=8 ∧ a (at80 j 46)=16 ∧
        a (at80 j 47)=11 ∧ (t (at80 j 45)).hi=0) ∨
     ((s (at80 j 46)).hi=1 ∧ a (at80 j 45)=8 ∧ a (at80 j 46)=17 ∧
        a (at80 j 47)=12 ∧ (t (at80 j 45)).hi=1)) := by
  exact Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact.b_one_mode_two_zero50_fifth_contact B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact.b_one_mode_two_zero50_fifth_contact
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact.b_one_mode_two_zero50_fifth_contact

