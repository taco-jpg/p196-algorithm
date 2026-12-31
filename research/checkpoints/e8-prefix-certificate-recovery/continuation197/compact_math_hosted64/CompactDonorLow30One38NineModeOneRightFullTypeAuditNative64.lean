import CompactDonorLow30One38NineModeOneRight

namespace Rec0Rotation.CompactDonorLow30One38NineModeOneRightAudit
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
open Rec0Rotation.CompactDonorLow30One38NineModeOneContact
open Rec0Rotation.CompactDonorZero50TailModes
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open Rec0Rotation.CompactDonorLow30One38NineModeOneRight

#check @Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_right_contact
#print Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_right_contact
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
    (hone : a (at80 j ⟨38,by omega⟩)=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    s (at80 j ⟨42,by omega⟩)=(⟨1,0,9⟩ : Port) ∧
    s (at80 j ⟨43,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j ⟨44,by omega⟩)=(⟨0,0,4⟩ : Port) := by
  exact Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_right_contact B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hone E cs htail
#print axioms Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_right_contact

#check @Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_high50
#print Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_high50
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
    (hone : a (at80 j ⟨38,by omega⟩)=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (p (at80 j 50)).hi=1 := by
  exact Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_high50 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hone E cs htail
#print axioms Rec0Rotation.CompactDonorLow30One38NineModeOneRight.b_one_one38_one_terminal_high50

end Rec0Rotation.CompactDonorLow30One38NineModeOneRightAudit
