import CompactDonorNineHigh38Left

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineLow39Left
open Rec0Rotation.CompactDonorPersistentNinePair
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
    (hK1 : (t (at80 j ⟨38,by omega⟩)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (c (at80 j ⟨37,by omega⟩)=7 ∨
      c (at80 j ⟨37,by omega⟩)=8 ∨ c (at80 j ⟨37,by omega⟩)=9) ∧
    v (at80 j ⟨34,by omega⟩)=
      (⟨1,(v (at80 j ⟨34,by omega⟩)).hi,8+(v (at80 j ⟨34,by omega⟩)).hi⟩ : Port) ∧
    v (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    c (at80 j ⟨36,by omega⟩)=7 ∧
    (v (at80 j ⟨36,by omega⟩)).lo=0 ∧
    (v (at80 j ⟨36,by omega⟩)).delay+(v (at80 j ⟨36,by omega⟩)).hi+7=
      c (at80 j ⟨37,by omega⟩) ∧
    (v (at80 j ⟨37,by omega⟩)).delay=0 ∧
    (c (at80 j ⟨37,by omega⟩)≤8 →
      (v (at80 j ⟨37,by omega⟩)).lo=0 ∧
      c (at80 j ⟨38,by omega⟩)=2*c (at80 j ⟨37,by omega⟩)+1+
        (v (at80 j ⟨37,by omega⟩)).hi ∧
      u (at80 j ⟨38,by omega⟩)=(⟨1,1,2⟩ : Port) ∧
      (v (at80 j ⟨38,by omega⟩)).lo=1 ∧
      (v (at80 j ⟨38,by omega⟩)).delay+9=
        2*c (at80 j ⟨37,by omega⟩)+(v (at80 j ⟨37,by omega⟩)).hi+
          (v (at80 j ⟨38,by omega⟩)).hi ∧
      c (at80 j ⟨39,by omega⟩)+6=
        2*c (at80 j ⟨37,by omega⟩)+(v (at80 j ⟨37,by omega⟩)).hi) ∧
    (c (at80 j ⟨37,by omega⟩)=9 →
      v (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      c (at80 j ⟨38,by omega⟩)=9 ∧
      u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
      (u (at80 j ⟨38,by omega⟩)).hi=(v (at80 j ⟨38,by omega⟩)).hi ∧
      c (at80 j ⟨39,by omega⟩)=1+(v (at80 j ⟨38,by omega⟩)).hi ∧
      c (at80 j ⟨40,by omega⟩)=2+2*(v (at80 j ⟨38,by omega⟩)).hi+
        (v (at80 j ⟨39,by omega⟩)).hi ∧
      ((v (at80 j ⟨38,by omega⟩)=(⟨1,0,9⟩ : Port) ∧
          v (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port)) ∨
       (v (at80 j ⟨38,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
          v (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port)) ∨
       (v (at80 j ⟨38,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
          v (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port)))) :=
  Rec0Rotation.CompactDonorNineHigh38Left.b_one_one38_nine_low39_high38
    B p q r s t u v x y z a b c hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK1 E cs htail

#check @Rec0Rotation.CompactDonorNineHigh38Left.b_one_one38_nine_low39_high38
#print axioms Rec0Rotation.CompactDonorNineHigh38Left.b_one_one38_nine_low39_high38
