import CompactDonorNineHigh38NinePrefix

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineHigh38Left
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
    (h9 : c (at80 j ⟨37,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j ⟨40,by omega⟩)=(⟨1,1,7⟩ : Port) ∧
    t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    t (at80 j ⟨42,by omega⟩)=(⟨1,0,1⟩ : Port) ∧
    t (at80 j ⟨43,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    s (at80 j ⟨44,by omega⟩)=(⟨0,0,4⟩ : Port) ∧
    b (at80 j ⟨40,by omega⟩)=16 ∧
    b (at80 j ⟨41,by omega⟩)=c (at80 j ⟨40,by omega⟩)+7 ∧
    b (at80 j ⟨42,by omega⟩)≤6 ∧
    b (at80 j ⟨43,by omega⟩)=b (at80 j ⟨42,by omega⟩)+2 ∧
    a (at80 j ⟨44,by omega⟩)=4 :=
  Rec0Rotation.CompactDonorNineHigh38NinePrefix.b_one_one38_nine_high38_nine_prefix
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK1 h9 E cs htail

#check @Rec0Rotation.CompactDonorNineHigh38NinePrefix.b_one_one38_nine_high38_nine_prefix
#print axioms Rec0Rotation.CompactDonorNineHigh38NinePrefix.b_one_one38_nine_high38_nine_prefix
