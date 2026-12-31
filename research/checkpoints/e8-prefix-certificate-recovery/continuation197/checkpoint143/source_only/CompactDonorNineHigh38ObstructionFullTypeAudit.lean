import CompactDonorNineHigh38Obstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactDonorNineHigh38SevenObstruction
open Rec0Rotation.CompactDonorNineJointLowEightObstruction
open Rec0Rotation.CompactDonorNineHigh38JointHighObstruction
open Rec0Rotation.CompactDonorNineHigh38Zero39Obstruction

#print Rec0Rotation.CompactDonorNineHigh38Obstruction.b_one_one38_nine_high38_no_terminal_cap
#check @Rec0Rotation.CompactDonorNineHigh38Obstruction.b_one_one38_nine_high38_no_terminal_cap
#print axioms Rec0Rotation.CompactDonorNineHigh38Obstruction.b_one_one38_nine_high38_no_terminal_cap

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
    (htail : Joined cs v (fun i => portFamily i.val (E i))) : False := by
  exact Rec0Rotation.CompactDonorNineHigh38Obstruction.b_one_one38_nine_high38_no_terminal_cap B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK1 E cs htail
