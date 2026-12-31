import CompactDonorLow30One38ModeTwoTerminalPrefix

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact
open Rec0Rotation.CompactDonorLow30One38ModeTwoHigh36Cap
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
    (t (at80 j 36)).hi=0 ∧ (t (at80 j 38)).hi=1 ∧
    u (at80 j 33)=(⟨0,1,0⟩ : Port) ∧
    (u (at80 j 34)).lo=1 ∧
    (u (at80 j 34)).delay=2+(u (at80 j 34)).hi ∧
    u (at80 j 35)=(⟨0,1,0⟩ : Port) ∧
    u (at80 j 36)=(⟨0,1,9⟩ : Port) ∧
    u (at80 j 37)=(⟨1,0,0⟩ : Port) ∧
    (u (at80 j 38)).lo=1 ∧
    (u (at80 j 38)).delay=3+(u (at80 j 38)).hi := by
  exact Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix.b_one_mode_two_zero50_terminal_cap_prefix B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero E cs htail

#check @Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix.b_one_mode_two_zero50_terminal_cap_prefix
#print axioms Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix.b_one_mode_two_zero50_terminal_cap_prefix
