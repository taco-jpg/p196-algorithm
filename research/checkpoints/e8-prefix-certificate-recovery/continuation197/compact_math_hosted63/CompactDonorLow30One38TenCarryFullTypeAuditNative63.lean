import CompactDonorLow30One38TenCarry

namespace Rec0Rotation.CompactDonorLow30One38TenCarryAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38TenContact
open Rec0Rotation.CompactDonorLow30One38TenZeroFifty
open Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction
open Rec0Rotation.CompactDonorHighFiftyLow48
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open Rec0Rotation.CompactDonorLow30One38TenCarry

#check @Rec0Rotation.CompactDonorLow30One38TenCarry.ten_high_fifty_readout
#print Rec0Rotation.CompactDonorLow30One38TenCarry.ten_high_fifty_readout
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (hhigh : (p (at80 j 50)).hi=1) :
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,0,6⟩ : Port) ∧
    z (at80 j 42)=0 ∧ z (at80 j 43)=2 ∧ z (at80 j 44)=6 ∧
    (q (at80 j 46)).hi=1 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=7 ∧ y (at80 j 46)=14+(p (at80 j 52)).hi ∧
    y (at80 j 47)=11+(p (at80 j 52)).hi ∧
    r (at80 j 45)=(⟨0,(p (at80 j 52)).hi,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,1,0⟩ : Port) ∧
    (r (at80 j 46)).lo=1 ∧
    (r (at80 j 46)).delay=4+(p (at80 j 52)).hi+(r (at80 j 46)).hi := by
  exact Rec0Rotation.CompactDonorLow30One38TenCarry.ten_high_fifty_readout B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 hhigh
#print axioms Rec0Rotation.CompactDonorLow30One38TenCarry.ten_high_fifty_readout

#check @Rec0Rotation.CompactDonorLow30One38TenCarry.ten_actual_right_carries
#print Rec0Rotation.CompactDonorLow30One38TenCarry.ten_actual_right_carries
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10) :
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,(p (at80 j 50)).hi,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,0,5+(p (at80 j 50)).hi⟩ : Port) ∧
    z (at80 j 42)=0 ∧ z (at80 j 43)=2 ∧
    z (at80 j 44)=5+(p (at80 j 50)).hi ∧
    y (at80 j 45)=6+(p (at80 j 50)).hi := by
  exact Rec0Rotation.CompactDonorLow30One38TenCarry.ten_actual_right_carries B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41
#print axioms Rec0Rotation.CompactDonorLow30One38TenCarry.ten_actual_right_carries

#check @Rec0Rotation.CompactDonorLow30One38TenCarry.ten_terminal_contact_or_low36
#print Rec0Rotation.CompactDonorLow30One38TenCarry.ten_terminal_contact_or_low36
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j ⟨36,by omega⟩)).hi=0 ∨ TenContact t u v a b c j := by
  exact Rec0Rotation.CompactDonorLow30One38TenCarry.ten_terminal_contact_or_low36 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 E cs hcap
#print axioms Rec0Rotation.CompactDonorLow30One38TenCarry.ten_terminal_contact_or_low36

end Rec0Rotation.CompactDonorLow30One38TenCarryAudit
