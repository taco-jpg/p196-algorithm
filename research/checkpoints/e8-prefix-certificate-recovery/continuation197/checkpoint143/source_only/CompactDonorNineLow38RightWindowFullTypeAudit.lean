import CompactDonorNineLow38RightWindow

open Rec0Rotation W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false

#check @Rec0Rotation.CompactDonorNineLow38RightWindow.b_one_one38_nine_low38_right_window
#print Rec0Rotation.CompactDonorNineLow38RightWindow.b_one_one38_nine_low38_right_window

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
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (b (at80 j 47)=10 ∨ b (at80 j 47)=11) ∧
    t (at80 j 47)=(⟨0,1,0⟩ : Port) ∧
    a (at80 j 48)=5 ∧ z (at80 j 49)=14 ∧
    b (at80 j 48)≤3 ∧
    b (at80 j 48)+20=2*b (at80 j 47)+(u (at80 j 47)).hi ∧
    u (at80 j 47)=(⟨1,(u (at80 j 47)).hi,0⟩ : Port) ∧
    s (at80 j 48)=(⟨0,0,5⟩ : Port) ∧
    t (at80 j 48)=(⟨0,0,b (at80 j 48)⟩ : Port) ∧
    a (at80 j 49)=5+b (at80 j 48) ∧
    s (at80 j 49)=(⟨1,0,0⟩ : Port) ∧ z (at80 j 50)=8 ∧
    t (at80 j 49)=(⟨0,(t (at80 j 49)).hi,0⟩ : Port) ∧
    a (at80 j 50)=11+2*b (at80 j 48)+(t (at80 j 49)).hi ∧
    s (at80 j 50)=(⟨0,1,9⟩ : Port) ∧ z (at80 j 51)=17 ∧
    a (at80 j 51)=10+2*b (at80 j 48)+(t (at80 j 49)).hi ∧
    s (at80 j 51)=(⟨1,1,0⟩ : Port) ∧ z (at80 j 52)=16 ∧
    t (at80 j 51)=(⟨1,(t (at80 j 51)).hi,0⟩ : Port) ∧
    a (at80 j 52)=1+4*b (at80 j 48)+2*(t (at80 j 49)).hi+
      (t (at80 j 51)).hi ∧
    r (at80 j 52)=(⟨1,1,7⟩ : Port) ∧
    y (at80 j 53)=13 ∧ q (at80 j 54)=(⟨1,0,0⟩ : Port) := by
  exact Rec0Rotation.CompactDonorNineLow38RightWindow.b_one_one38_nine_low38_right_window
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail

#print axioms Rec0Rotation.CompactDonorNineLow38RightWindow.b_one_one38_nine_low38_right_window
