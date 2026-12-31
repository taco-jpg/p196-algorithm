import CompactDonorLow30One38NineSixthMiddle
import CompactDonorNineHigh39Obstruction
import CompactDonorNineHigh38Obstruction
import CompactDonorNineLow38RightWindow

/-! The complete right window for the same nine-contact terminal cap.
Both middle carry selections are consequences, and every supplied profile,
column and terminal choice remains unchanged. -/
namespace Rec0Rotation.CompactDonorNineRightWindow
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineHigh39Obstruction
open Rec0Rotation.CompactDonorNineHigh38Obstruction
open Rec0Rotation.CompactDonorNineLow38RightWindow
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem b_one_one38_nine_terminal_right_window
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
    b (at80 j ⟨39,by omega⟩)=8 ∧
    (t (at80 j ⟨38,by omega⟩)).hi=0 ∧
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
  obtain ⟨_,_,_,modes⟩ :=
    b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have h8 : b (at80 j ⟨39,by omega⟩)=8 := by
    rcases modes with eight | nine
    · exact eight.1
    · exact False.elim
        (b_one_one38_nine_high39_no_terminal_cap B p q r s t u v x y z a b c
          hfirst hsecond hthird hfourth hfifth hsixth hseventh
          j hB h30 h34 h36 h38 hmode hnine nine.1 E cs htail)
  have hK0 : (t (at80 j ⟨38,by omega⟩)).hi=0 := by
    have bound:=(hsixth (at80 j ⟨38,by omega⟩)).1.2.1
    by_cases high : (t (at80 j ⟨38,by omega⟩)).hi=1
    · exact False.elim
        (b_one_one38_nine_high38_no_terminal_cap B p q r s t u v x y z a b c
          hfirst hsecond hthird hfourth hfifth hsixth hseventh
          j hB h30 h34 h36 h38 hmode hnine h8 high E cs htail)
    · omega
  exact ⟨h8,hK0,
    b_one_one38_nine_low38_right_window B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail⟩

#check @b_one_one38_nine_terminal_right_window
#print axioms b_one_one38_nine_terminal_right_window
end Rec0Rotation.CompactDonorNineRightWindow
