import CompactDonorLow30One38NineCarry

namespace Rec0Rotation.CompactDonorLow30One38NineCarryAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38NineContactHigh36
open Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction
open Rec0Rotation.CompactDonorZero50TailModes
open Rec0Rotation.CompactDonorZero50High48Sixth
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

#check @Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_low50
#print Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_low50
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
    (hnine : z (at80 j ⟨41,by omega⟩)=9) :
    (p (at80 j 50)).hi=0 := by
  exact Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_low50 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine
#print axioms Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_low50

#check @Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_terminal_readout
#print Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_terminal_readout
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
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (p (at80 j 50)).hi=0 ∧
    s (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    s (at80 j ⟨42,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    s (at80 j ⟨43,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    r (at80 j ⟨44,by omega⟩)=(⟨0,0,5⟩ : Port) ∧
    z (at80 j ⟨42,by omega⟩)=9 ∧ z (at80 j ⟨43,by omega⟩)=2 ∧
    z (at80 j ⟨44,by omega⟩)=5 ∧
    (q (at80 j 46)).hi=1 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=6 ∧ y (at80 j 46)=13 ∧ y (at80 j 47)=10 ∧
    r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=1 ∧
    (r (at80 j 46)).delay=3+(r (at80 j 46)).hi ∧
    a (at80 j ⟨37,by omega⟩)=12 ∧
    a (at80 j ⟨38,by omega⟩)=6 ∧
    a (at80 j ⟨39,by omega⟩)=8 ∧
    a (at80 j ⟨40,by omega⟩)=17 ∧
    s (at80 j ⟨40,by omega⟩)=(⟨0,1,7⟩ : Port) ∧
    t (at80 j ⟨36,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (t (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨38,by omega⟩)).delay=6+(t (at80 j ⟨38,by omega⟩)).hi ∧
    t (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) := by
  exact Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine E cs htail
#print axioms Rec0Rotation.CompactDonorLow30One38NineCarry.b_one_one38_nine_terminal_readout

end Rec0Rotation.CompactDonorLow30One38NineCarryAudit
