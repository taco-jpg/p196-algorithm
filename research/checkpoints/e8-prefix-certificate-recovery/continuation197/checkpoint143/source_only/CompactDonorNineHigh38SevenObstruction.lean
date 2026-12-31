import CompactDonorNineHigh38Left
import CompactZeroHighFourFrame

/-! The actual high-T38/J1/b41=7 branch produces the forbidden four-port frame. -/
namespace Rec0Rotation.CompactDonorNineHigh38SevenObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineHigh38Left
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactZeroHighFourFrame
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_seven40
    (u40 v39 v40 : Port) (c39 c40 c41 : Nat)
    (f40 : Step 0 (⟨1,1,8⟩ : Port) 17 7 u40)
    (g39 : Step 3 (⟨0,1,0⟩ : Port) c39 c40 v39)
    (g40 : Step 0 u40 c40 c41 v40)
    (bu40 : u40.hi≤1) (bv39 : v39.hi≤1) (bv40 : v40.hi≤1) :
    c40=9 ∧ (c39=9 ∨ c39=14) := by
  have f:=f40
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f
  have eu40 : u40=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)
  rw [eu40] at g40
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g39 g40
  have hc40 : c40=9 := by omega
  refine ⟨hc40,?_⟩
  omega

private theorem local_nine39 (v39 : Port)
    (g39 : Step 3 (⟨0,1,0⟩ : Port) 9 9 v39)
    (bv39 : v39.hi≤1) : v39=(⟨0,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g39
  exact lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)

theorem b_one_one38_nine_high38_seven_no_terminal_cap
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
    (hJ1 : (u (at80 j ⟨39,by omega⟩)).hi=1)
    (hseven : b (at80 j ⟨41,by omega⟩)=7)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) : False := by
  obtain ⟨_,hb40,pu39,modes⟩ :=
    b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have eu39 : u (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [hJ1] using pu39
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
  obtain ⟨choices,_,_,ec36,lv36,dv36,dv37,below,nine⟩ :=
    b_one_one38_nine_low39_high38 B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK1 E cs htail
  have not9 : c (at80 j ⟨37,by omega⟩)≠9 := by
    intro hc9
    have eu39zero:=(nine hc9).2.2.1
    have hu39zero : (u (at80 j ⟨39,by omega⟩)).hi=0 :=
      congrArg Port.hi eu39zero
    omega
  have upper37 : c (at80 j ⟨37,by omega⟩)≤8 := by omega
  obtain ⟨lv37,ec38,eu38,lv38,dv38,ec39⟩:=below upper37
  have phase39 : (⟨39,by omega⟩ : Fin 80).val%4=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : (⟨40,by omega⟩ : Fin 80).val%4=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have f40 : Step 0 (⟨1,1,8⟩ : Port) 17 7 (u (at80 j ⟨40,by omega⟩)) := by
    simpa only [phase40,et40,eb40,hseven] using
      (lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl))
  have g39 : Step 3 (⟨0,1,0⟩ : Port)
      (c (at80 j ⟨39,by omega⟩)) (c (at80 j ⟨40,by omega⟩))
      (v (at80 j ⟨39,by omega⟩)) := by
    simpa only [phase39,eu39] using
      (lowThirtyLinkAt _ _ _ hseventh j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl))
  have g40 : Step 0 (u (at80 j ⟨40,by omega⟩))
      (c (at80 j ⟨40,by omega⟩)) (c (at80 j ⟨41,by omega⟩))
      (v (at80 j ⟨40,by omega⟩)) := by
    simpa only [phase40] using
      (lowThirtyLinkAt _ _ _ hseventh j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl))
  have hv (i : Time) : Valid i.val (v i) :=
    (joined_rows_physical E cs v htail i).1
  obtain ⟨hc40,choices39⟩:=local_seven40 (f40 := f40) (g39 := g39) (g40 := g40)
    (bu40 := (hseventh (at80 j ⟨40,by omega⟩)).1.2.1)
    (bv39 := (hv (at80 j ⟨39,by omega⟩)).2.1)
    (bv40 := (hv (at80 j ⟨40,by omega⟩)).2.1)
  have bv37:=(hv (at80 j ⟨37,by omega⟩)).2.1
  have hc39 : c (at80 j ⟨39,by omega⟩)=9 := by omega
  have hc37 : c (at80 j ⟨37,by omega⟩)=7 := by omega
  have hv37 : (v (at80 j ⟨37,by omega⟩)).hi=1 := by omega
  have ev36 : v (at80 j ⟨36,by omega⟩)=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 lv36 (by omega) (by omega)
  have ev37 : v (at80 j ⟨37,by omega⟩)=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq _ 0 1 0 lv37 hv37 dv37
  have ev38 : v (at80 j ⟨38,by omega⟩)=
      (⟨1,(v (at80 j ⟨38,by omega⟩)).hi,6+(v (at80 j ⟨38,by omega⟩)).hi⟩ : Port) :=
    lowThirtyPortEq _ 1 _ _ lv38 rfl (by omega)
  have ev39 : v (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    rw [hc39,hc40] at g39
    exact local_nine39 (g39 := g39)
      (bv39 := (hv (at80 j ⟨39,by omega⟩)).2.1)
  exact (zero_high_four_frame_no_terminal_cap E cs v j
    (v (at80 j ⟨38,by omega⟩)).hi ev36 ev37 ev38 ev39) htail

#check @b_one_one38_nine_high38_seven_no_terminal_cap
#print axioms b_one_one38_nine_high38_seven_no_terminal_cap
end Rec0Rotation.CompactDonorNineHigh38SevenObstruction
