import CompactDonorLow30One38ModeTwoTerminalContact

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact
open Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts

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
    (hzero : (p (at80 j 50)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    a (at80 j 45)=8 ∧ (t (at80 j 44)).hi=1 ∧
    b (at80 j 41)=9 ∧
    u (at80 j 38)=(⟨1,0,3⟩ : Port) ∧
    u (at80 j 40)=(⟨1,0,6⟩ : Port) ∧
    u (at80 j 41)=(⟨0,1,0⟩ : Port) ∧
    u (at80 j 42)=(⟨0,0,9⟩ : Port) ∧
    u (at80 j 43)=(⟨1,1,0⟩ : Port) ∧
    v (at80 j 35)=(⟨0,1,0⟩ : Port) ∧
    v (at80 j 36)=(⟨0,1,3⟩ : Port) ∧
    v (at80 j 37)=(⟨0,1,0⟩ : Port) ∧
    (v (at80 j 38)).lo=0 ∧
    (v (at80 j 38)).delay=8+(v (at80 j 38)).hi ∧
    v (at80 j 39)=(⟨1,1,0⟩ : Port) ∧
    c (at80 j 37)=3 ∧ c (at80 j 38)=8 ∧
    c (at80 j 39)=12 ∧ c (at80 j 40)=5 := by
  exact Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalContact.b_one_mode_two_zero50_terminal_cap_contact B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero E cs htail

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalContact.b_one_mode_two_zero50_terminal_cap_contact
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalContact.b_one_mode_two_zero50_terminal_cap_contact
