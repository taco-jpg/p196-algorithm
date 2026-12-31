import CompactDonorNineHigh39Tail
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

#check @Rec0Rotation.CompactDonorNineHigh39Tail.b_one_one38_nine_high39_tail
#print Rec0Rotation.CompactDonorNineHigh39Tail.b_one_one38_nine_high39_tail
#print axioms Rec0Rotation.CompactDonorNineHigh39Tail.b_one_one38_nine_high39_tail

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
    (hhigh39 : b (at80 j ⟨39,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    r (at80 j 46)=(⟨1,1,4⟩ : Port) ∧
    s (at80 j 44)=(⟨0,1,3⟩ : Port) ∧
    z (at80 j 45)=9 ∧
    s (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    z (at80 j 46)=9 ∧
    z (at80 j 47)=4 ∧
    z (at80 j 48)=9 ∧
    r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧
    s (at80 j 46)=(⟨1,1,0⟩ : Port) ∧
    s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧
    (s (at80 j 48)).hi=0 ∧
    a (at80 j 44)=13 ∧
    a (at80 j 45)=9 ∧
    a (at80 j 46)=9 ∧
    a (at80 j 47)=0 ∧
    t (at80 j 44)=(⟨1,0,6⟩ : Port) ∧
    t (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    t (at80 j 46)=(⟨1,1,0⟩ : Port) ∧
    b (at80 j 43)=12 ∧
    b (at80 j 44)=5 ∧
    u (at80 j 43)=(⟨1,1,0⟩ : Port) := by
  exact Rec0Rotation.CompactDonorNineHigh39Tail.b_one_one38_nine_high39_tail
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine hhigh39 E cs htail
