import CompactDonorNineLow38High43Right

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorNineLow39Left
open Rec0Rotation.CompactDonorNineLow38High43
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorZeroFiftyNextLink
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false

#check @Rec0Rotation.CompactDonorNineLow38High43Right.b_one_one38_nine_low38_right_contact
#print Rec0Rotation.CompactDonorNineLow38High43Right.b_one_one38_nine_low38_right_contact
#print axioms Rec0Rotation.CompactDonorNineLow38High43Right.b_one_one38_nine_low38_right_contact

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
    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (h8 : b (at80 j ⟨39,by omega⟩)=8)
    (hK0 : (t (at80 j ⟨38,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j 42)=(⟨1,0,1⟩ : Port) ∧
    a (at80 j 45)=5 ∧ t (at80 j 44)=(⟨0,0,0⟩ : Port) ∧
    t (at80 j 45)=(⟨0,0,0⟩ : Port) ∧ a (at80 j 46)=11 ∧
    a (at80 j 47)=2 ∧ t (at80 j 46)=(⟨1,1,2⟩ : Port) ∧
    t (at80 j 47)=(⟨0,(t (at80 j 47)).hi,0⟩ : Port) ∧
    a (at80 j 48)=4+(t (at80 j 47)).hi ∧
    z (at80 j 49)=13+(t (at80 j 47)).hi ∧
    b (at80 j 41)=13 ∧ b (at80 j 42)=8 ∧
    b (at80 j 43)=10 ∧ b (at80 j 44)=0 ∧
    u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧
    u (at80 j 43)=(⟨1,0,0⟩ : Port) ∧
    (u (at80 j 42)).lo=0 ∧
    (u (at80 j 42)).delay=8+(u (at80 j 42)).hi ∧
    u (at80 j 45)=(⟨0,(u (at80 j 45)).hi,0⟩ : Port) ∧
    b (at80 j 46)=2*b (at80 j 45)+(u (at80 j 45)).hi ∧
    b (at80 j 47)+7=b (at80 j 46) ∧
    ((c (at80 j 44)=9 ∧ u (at80 j 44)=(⟨0,0,9⟩ : Port) ∧
        b (at80 j 45)=9) ∨
     (c (at80 j 44)=17 ∧ u (at80 j 44)=(⟨0,1,7⟩ : Port) ∧
        b (at80 j 45)=8) ∨
     (c (at80 j 44)=18 ∧ u (at80 j 44)=(⟨0,1,8⟩ : Port) ∧
        b (at80 j 45)=9)) := by
  exact Rec0Rotation.CompactDonorNineLow38High43Right.b_one_one38_nine_low38_right_contact
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
