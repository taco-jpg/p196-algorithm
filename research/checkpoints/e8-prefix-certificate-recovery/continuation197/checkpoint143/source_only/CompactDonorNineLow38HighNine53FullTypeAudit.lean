import CompactDonorNineLow38HighNine53

open Rec0Rotation W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false

#check @Rec0Rotation.CompactDonorNineLow38HighNine53.b_one_one38_nine_low38_high_nine53_window
#print Rec0Rotation.CompactDonorNineLow38HighNine53.b_one_one38_nine_low38_high_nine53_window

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
    (hK0 : (t (at80 j ⟨38,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i)))
    (hr : (r (at80 j 53)).hi=1)
    (hz : z (at80 j 53)=9) :
    s (at80 j 53)=(⟨1,1,0⟩ : Port) ∧ a (at80 j 53)≤12 ∧
    a (at80 j 54)≤6 ∧ s (at80 j 54)=(⟨0,0,0⟩ : Port) ∧
    a (at80 j 55)=a (at80 j 54) ∧ a (at80 j 55)≤6 ∧
    s (at80 j 55)=(⟨0,0,0⟩ : Port) ∧ z (at80 j 56)=16 ∧
    r (at80 j 56)=(⟨1,1,7⟩ : Port) ∧ y (at80 j 57)=16 := by
  exact Rec0Rotation.CompactDonorNineLow38HighNine53.b_one_one38_nine_low38_high_nine53_window
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail hr hz

#print axioms Rec0Rotation.CompactDonorNineLow38HighNine53.b_one_one38_nine_low38_high_nine53_window
