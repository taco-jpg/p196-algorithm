import CompactDonorLow30One38TenZeroFifty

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
open Rec0Rotation.CompactDonorZero50TailModes
open Rec0Rotation.CompactDonorZero50High48Sixth
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open Rec0Rotation.CompactDonorLow30One38TenZeroFifty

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

    (hzero : (p (at80 j 50)).hi=0) :
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,0,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,0,5⟩ : Port) ∧
    z (at80 j 42)=0 ∧ z (at80 j 43)=2 ∧ z (at80 j 44)=5 ∧
    (q (at80 j 46)).hi=1 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=6 ∧ y (at80 j 46)=13 ∧ y (at80 j 47)=10 ∧
    r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=1 ∧
    (r (at80 j 46)).delay=3+(r (at80 j 46)).hi :=
  @ten_zero_fifty_readout
    B p q r s t u v x y z a b c hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 hzero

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

    (hzero : (p (at80 j 50)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j ⟨36,by omega⟩)).hi=0 ∨ TenContact t u v a b c j :=
  @ten_zero_fifty_terminal_contact_or_low36
    B p q r s t u v x y z a b c hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 hzero E cs hcap

#check @Rec0Rotation.CompactDonorLow30One38TenZeroFifty.ten_zero_fifty_readout
#print axioms Rec0Rotation.CompactDonorLow30One38TenZeroFifty.ten_zero_fifty_readout
#check @Rec0Rotation.CompactDonorLow30One38TenZeroFifty.ten_zero_fifty_terminal_contact_or_low36
#print axioms Rec0Rotation.CompactDonorLow30One38TenZeroFifty.ten_zero_fifty_terminal_contact_or_low36
