import CompactDonorNineJointLowEightObstruction

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorZeroFiftyNextLink
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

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
    (hJ1 : (u (at80 j ⟨39,by omega⟩)).hi=1)
    (hL0 : (t (at80 j ⟨41,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    t (at80 j 42)=(⟨1,(t (at80 j 42)).hi,2+(t (at80 j 42)).hi⟩ : Port) ∧
    t (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    a (at80 j 44)=7 ∧ s (at80 j 44)=(⟨0,0,7⟩ : Port) ∧
    z (at80 j 45)=12 ∧ s (at80 j 45)=(⟨1,0,0⟩ : Port) ∧
    z (at80 j 46)=4 ∧ r (at80 j 46)=(⟨1,0,3⟩ : Port) ∧
    s (at80 j 46)=(⟨0,(s (at80 j 46)).hi,4+(s (at80 j 46)).hi⟩ : Port) ∧
    z (at80 j 47)=8 ∧ r (at80 j 48)=(⟨0,1,8⟩ : Port) ∧
    z (at80 j 48)=18 ∧ s (at80 j 47)=(⟨0,1,0⟩ : Port) ∧
    9≤z (at80 j 49) ∧ z (at80 j 49)≤14 ∧ z (at80 j 49)≠10 :=
  Rec0Rotation.CompactDonorNineJointLowEightObstruction.b_one_one38_nine_joint_low_right
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hJ1 hL0 E cs htail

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
    (hJ1 : (u (at80 j ⟨39,by omega⟩)).hi=1)
    (hL0 : (t (at80 j ⟨41,by omega⟩)).hi=0)
    (hb41 : b (at80 j 41)=8)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    False :=
  Rec0Rotation.CompactDonorNineJointLowEightObstruction.b_one_one38_nine_joint_low_eight_no_terminal_cap
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hJ1 hL0 hb41 E cs htail

#check @Rec0Rotation.CompactDonorNineJointLowEightObstruction.b_one_one38_nine_joint_low_right
#print axioms Rec0Rotation.CompactDonorNineJointLowEightObstruction.b_one_one38_nine_joint_low_right
#check @Rec0Rotation.CompactDonorNineJointLowEightObstruction.b_one_one38_nine_joint_low_eight_no_terminal_cap
#print axioms Rec0Rotation.CompactDonorNineJointLowEightObstruction.b_one_one38_nine_joint_low_eight_no_terminal_cap
