import CompactDonorHigh34High36

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorHighFiftyHigh52
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorHigh34High36.patched_high34_high36_readout
#print Rec0Rotation.CompactDonorHigh34High36.patched_high34_high36_readout

example
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=1)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=1) :
    (q (at80 j ⟨36,by omega⟩)).hi=0 ∧
    y (at80 j ⟨33,by omega⟩)=12+(p (at80 j ⟨38,by omega⟩)).hi+
      4*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=4+2*(p (at80 j ⟨38,by omega⟩)).hi+
      9*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=11+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=3+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    (r (at80 j ⟨32,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨32,by omega⟩)).delay+(r (at80 j ⟨32,by omega⟩)).hi=
      6+(p (at80 j ⟨38,by omega⟩)).hi+4*(q (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨33,by omega⟩)=(⟨1,(q (at80 j ⟨34,by omega⟩)).hi,0⟩ : Port) ∧
    (r (at80 j ⟨34,by omega⟩)).lo=(q (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨34,by omega⟩)).delay+(q (at80 j ⟨34,by omega⟩)).hi=
      4+2*(p (at80 j ⟨38,by omega⟩)).hi+(r (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    ((q (at80 j ⟨34,by omega⟩)).hi=1 →
      (p (at80 j ⟨38,by omega⟩)).hi=0 ∧
      r (at80 j ⟨32,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
      r (at80 j ⟨33,by omega⟩)=(⟨1,1,0⟩ : Port)) := by
  exact Rec0Rotation.CompactDonorHigh34High36.patched_high34_high36_readout
    B p q r x y hfirst hsecond hthird hr j h30 h34 h36

#print axioms Rec0Rotation.CompactDonorHigh34High36.patched_high34_high36_readout

#check @Rec0Rotation.CompactDonorHigh34High36.b_one_high34_high36_terminal_readout
#print Rec0Rotation.CompactDonorHigh34High36.b_one_high34_high36_terminal_readout

example
    (B : Branches) (p q r s t u v w : Profile) (x y z a b c d : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v) (heighth : Link v d w)
    (j : Epoch) (hB : B j=1)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=1)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs w (fun i => portFamily i.val (E i))) :
    (q (at80 j ⟨34,by omega⟩)).hi=0 ∧
    (q (at80 j ⟨36,by omega⟩)).hi=0 ∧
    y (at80 j ⟨33,by omega⟩)=12+(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=4+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=11+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=3+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    (r (at80 j ⟨32,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨32,by omega⟩)).delay+(r (at80 j ⟨32,by omega⟩)).hi=
      6+(p (at80 j ⟨38,by omega⟩)).hi ∧
    r (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j ⟨34,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨34,by omega⟩)).delay=
      4+2*(p (at80 j ⟨38,by omega⟩)).hi+(r (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) := by
  exact Rec0Rotation.CompactDonorHigh34High36.b_one_high34_high36_terminal_readout
    B p q r s t u v w x y z a b c d hfirst hsecond hthird hfourth hfifth hsixth hseventh heighth j hB h34 h36 E cs htail

#print axioms Rec0Rotation.CompactDonorHigh34High36.b_one_high34_high36_terminal_readout
