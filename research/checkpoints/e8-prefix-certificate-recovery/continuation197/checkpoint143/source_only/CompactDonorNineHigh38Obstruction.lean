import CompactDonorNineHigh38SevenObstruction
import CompactDonorNineJointLowEightObstruction
import CompactDonorNineHigh38JointHighObstruction
import CompactDonorNineHigh38Zero39Obstruction

/-! Complete source-level exclusion of the actual high-T38 b39=8 nine contact. -/
namespace Rec0Rotation.CompactDonorNineHigh38Obstruction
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_joint_low_seven_or_eight
    (H : Nat) (u40 u41 u42 u43 : Port) (b41 b42 b43 b44 : Nat)
    (f40 : Step 0 (⟨1,1,8⟩ : Port) 17 b41 u40)
    (f41 : Step 1 (⟨1,0,0⟩ : Port) b41 b42 u41)
    (f42 : Step 2 (⟨1,H,2+H⟩ : Port) b42 b43 u42)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) b43 b44 u43)
    (h40 : u40.hi≤1) (h41 : u41.hi≤1)
    (h42 : u42.hi≤1) (h43 : u43.hi≤1) :
    b41=7 ∨ b41=8 := by
  have boundH:=f42.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f40 f41 f42 f43
  have lower : 7≤b41 := by omega
  have upper : b41≤9 := by omega
  have not9 : b41≠9 := by
    intro nine
    have nine42 : b42=9 := by omega
    have small43 : b43≤3 := by omega
    omega
  omega

theorem b_one_one38_nine_high38_no_terminal_cap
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
  have hJ1 : (u (at80 j ⟨39,by omega⟩)).hi=1 := by
    have bound:=(hseventh (at80 j ⟨39,by omega⟩)).1.2.1
    by_cases hJ0 : (u (at80 j ⟨39,by omega⟩)).hi=0
    · exact False.elim
        (b_one_one38_nine_high38_no_zero39 B p q r s t u v x y z a b c
          hfirst hsecond hthird hfourth hfifth hsixth hseventh
          j hB h30 h34 h36 h38 hmode hnine h8 hK1 hJ0 E cs htail)
    · omega
  have hL0 : (t (at80 j ⟨41,by omega⟩)).hi=0 := by
    have bound:=(hsixth (at80 j ⟨41,by omega⟩)).1.2.1
    by_cases hL1 : (t (at80 j ⟨41,by omega⟩)).hi=1
    · exact False.elim
        (b_one_one38_nine_high38_no_joint_high B p q r s t u v x y z a b c
          hfirst hsecond hthird hfourth hfifth hsixth hseventh
          j hB h30 h34 h36 h38 hmode hnine h8 hK1 hJ1 hL1 E cs htail)
    · omega
  obtain ⟨et41,et42,et43,_⟩ :=
    b_one_one38_nine_joint_low_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hJ1 hL0 E cs htail
  obtain ⟨_,hb40,_,modes⟩ :=
    b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  obtain ⟨et40,eb40⟩ :
      t (at80 j ⟨40,by omega⟩)=(⟨1,1,8⟩ : Port) ∧
      b (at80 j ⟨40,by omega⟩)=17 := by
    rcases modes with eight | nine
    · obtain ⟨_,pt40,_,ea41,_⟩:=eight
      refine ⟨?_,?_⟩
      · simpa only [hJ1,(show (7 : Nat)+1=8 from rfl)] using pt40
      · omega
    · have bad39:=nine.1
      omega
  have phase40 : (⟨40,by omega⟩ : Fin 80).val%4=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : (⟨41,by omega⟩ : Fin 80).val%4=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have phase42 : (⟨42,by omega⟩ : Fin 80).val%4=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : (⟨43,by omega⟩ : Fin 80).val%4=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have f40 : Step 0 (⟨1,1,8⟩ : Port) 17
      (b (at80 j 41)) (u (at80 j 40)) := by
    simpa only [phase40,et40,eb40] using
      (lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl))
  have f41 : Step 1 (⟨1,0,0⟩ : Port)
      (b (at80 j 41)) (b (at80 j 42)) (u (at80 j 41)) := by
    simpa only [phase41,et41] using
      (lowThirtyLinkAt _ _ _ hsixth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl))
  have f42 : Step 2 (⟨1,(t (at80 j 42)).hi,2+(t (at80 j 42)).hi⟩ : Port)
      (b (at80 j 42)) (b (at80 j 43)) (u (at80 j 42)) := by
    have raw:=lowThirtyLinkAt _ _ _ hsixth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
    simp only [phase42] at raw
    rw [et42] at raw
    exact raw
  have f43 : Step 3 (⟨0,1,0⟩ : Port)
      (b (at80 j 43)) (b (at80 j 44)) (u (at80 j 43)) := by
    simpa only [phase43,et43] using
      (lowThirtyLinkAt _ _ _ hsixth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl))
  have choices:=local_joint_low_seven_or_eight
    (f40 := f40) (f41 := f41) (f42 := f42) (f43 := f43)
    (h40 := (hseventh (at80 j 40)).1.2.1)
    (h41 := (hseventh (at80 j 41)).1.2.1)
    (h42 := (hseventh (at80 j 42)).1.2.1)
    (h43 := (hseventh (at80 j 43)).1.2.1)
  rcases choices with seven | eight
  · exact b_one_one38_nine_high38_seven_no_terminal_cap B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK1 hJ1 seven E cs htail
  · exact b_one_one38_nine_joint_low_eight_no_terminal_cap B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hJ1 hL0 eight E cs htail

#check @b_one_one38_nine_high38_no_terminal_cap
#print axioms b_one_one38_nine_high38_no_terminal_cap
end Rec0Rotation.CompactDonorNineHigh38Obstruction
