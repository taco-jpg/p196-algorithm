import CompactDonorNineLow38Fifth52
import CompactDonorNineLow38TailCoupling

/-! The high actual R53 carry and actual z53=9 branch force a shared
fourth/fifth52..56 window. Both fifth52 source modes are retained. -/
namespace Rec0Rotation.CompactDonorNineLow38HighNine53
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorNineLow38Fifth52
open Rec0Rotation.CompactDonorNineLow38TailCoupling
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_small53
    (s52 t52 : Port) (a52 a53 : Nat)
    (entry : a52=2 ∨ a52=11)
    (g52 : Step 0 s52 a52 a53 t52)
    (bt52 : t52.hi≤1) (dt52 : t52.delay≤9) : a53≤12 := by
  have originalBind:=g52.2.2.2.2.2.2
  change (a52+t52.hi)%10+t52.delay=a53 at originalBind
  rcases entry with two | eleven
  · rw [two] at originalBind
    omega
  · rw [eleven] at originalBind
    omega

private theorem local_high_nine53
    (s53 t53 : Port) (a53 a54 : Nat)
    (small53 : a53≤12)
    (f53 : Step 1 (⟨1,1,0⟩ : Port) 9 0 s53)
    (g53 : Step 1 s53 a53 a54 t53)
    (bs53 : s53.hi≤1) (bt53 : t53.hi≤1) :
    s53=(⟨1,1,0⟩ : Port) ∧ a54≤6 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f53
  have es53 : s53=(⟨1,1,0⟩ : Port) :=
    lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)
  rw [es53] at g53
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g53
  exact ⟨es53,by omega⟩

private theorem local_zero54
    (s54 t54 : Port) (a54 a55 : Nat)
    (small54 : a54≤6)
    (f54 : Step 2 (⟨0,0,8⟩ : Port) 0 8 s54)
    (g54 : Step 2 s54 a54 a55 t54)
    (bs54 : s54.hi≤1) (bt54 : t54.hi≤1) :
    s54=(⟨0,0,0⟩ : Port) ∧ a55=a54 ∧ a55≤6 := by
  have originalHigh:=g54.2.2.2.2.1
  change (a54+t54.hi)/10=s54.hi at originalHigh
  have hs54 : s54.hi=0 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f54
  have es54 : s54=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 (by omega) hs54 (by omega)
  rw [es54] at g54
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g54
  exact ⟨es54,by omega,by omega⟩

private theorem local_zero55
    (s55 t55 : Port) (a55 a56 z56 : Nat)
    (small55 : a55≤6)
    (f55 : Step 3 (⟨0,0,0⟩ : Port) 8 z56 s55)
    (g55 : Step 3 s55 a55 a56 t55)
    (bs55 : s55.hi≤1) (bt55 : t55.hi≤1) :
    s55=(⟨0,0,0⟩ : Port) ∧ z56=16 := by
  have originalHigh:=g55.2.2.2.2.1
  change (a55+t55.hi)/10=s55.hi at originalHigh
  have hs55 : s55.hi=0 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f55
  exact ⟨lowThirtyPortEq _ 0 0 0 (by omega) hs55 (by omega),by omega⟩

private theorem local_moving56
    (r56 s56 : Port) (z57 : Nat)
    (lr56 : r56.lo=1)
    (f56 : Step 0 r56 16 z57 s56)
    (bs56 : s56.hi≤1) : r56=(⟨1,1,7⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lr56] at f56
  exact lowThirtyPortEq _ 1 1 7 lr56 (by omega) (by omega)

theorem b_one_one38_nine_low38_high_nine53_window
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
  obtain ⟨er53,_,_,_,_,_,_,_,lr56,ey57,_,highMode,correlated⟩ :=
    b_one_one38_nine_low38_tail_coupling B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
  have er53high : r (at80 j 53)=(⟨1,1,0⟩ : Port) := by
    simpa only [hr] using er53
  have rightMode : z (at80 j 54)=0 ∧ z (at80 j 55)=8 ∧
      r (at80 j 54)=(⟨0,0,8⟩ : Port) := by
    rcases highMode hr with first | second | third
    · exact first.2
    · have impossible:=second.1
      omega
    · have impossible:=third.1
      omega
  obtain ⟨ez54,ez55,er54⟩ := rightMode
  have er55 : r (at80 j 55)=(⟨0,0,0⟩ : Port) := by
    rcases correlated with low | high
    · have lowHigh:=congrArg Port.hi low.1
      change (r (at80 j 53)).hi=0 at lowHigh
      omega
    · exact high.2.1
  have a52modes : a (at80 j 52)=2 ∨ a (at80 j 52)=11 := by
    have modes := b_one_one38_nine_low38_nine52_modes
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail hz
    rcases modes with ⟨_,_,_,ha,_,_⟩ | ⟨_,_,_,ha,_,_⟩
    · exact Or.inl ha
    · exact Or.inr ha
  have phase52 : (52 : Fin 80).val%4=0 := by
    change (52 : Nat)%4=0
    decide +kernel
  have phase53 : (53 : Fin 80).val%4=1 := by
    change (53 : Nat)%4=1
    decide +kernel
  have phase54 : (54 : Fin 80).val%4=2 := by
    change (54 : Nat)%4=2
    decide +kernel
  have phase55 : (55 : Fin 80).val%4=3 := by
    change (55 : Nat)%4=3
    decide +kernel
  have phase56 : (56 : Fin 80).val%4=0 := by
    change (56 : Nat)%4=0
    decide +kernel
  have f5_52 : Step 0 (s (at80 j 52)) (a (at80 j 52)) (a (at80 j 53)) (t (at80 j 52)) := by
    simpa only [phase52] using
      (lowThirtyLinkAt _ _ _ hfifth j (52 : Fin 80) (53 : Fin 80) (by rfl))
  have small53 : a (at80 j 53)≤12 :=
    local_small53 (entry := a52modes) (g52 := f5_52)
      (bt52 := (hsixth (at80 j 52)).1.2.1)
      (dt52 := (hsixth (at80 j 52)).1.2.2.1)
  have f4_53 : Step 1 (⟨1,1,0⟩ : Port) 9 0 (s (at80 j 53)) := by
    simpa only [phase53,er53high,hz,ez54] using
      (lowThirtyLinkAt _ _ _ hfourth j (53 : Fin 80) (54 : Fin 80) (by rfl))
  have f5_53 : Step 1 (s (at80 j 53)) (a (at80 j 53)) (a (at80 j 54)) (t (at80 j 53)) := by
    simpa only [phase53] using
      (lowThirtyLinkAt _ _ _ hfifth j (53 : Fin 80) (54 : Fin 80) (by rfl))
  obtain ⟨es53,small54⟩ :=
    local_high_nine53 (small53 := small53) (f53 := f4_53) (g53 := f5_53)
      (bs53 := (hfifth (at80 j 53)).1.2.1)
      (bt53 := (hsixth (at80 j 53)).1.2.1)
  have f4_54 : Step 2 (⟨0,0,8⟩ : Port) 0 8 (s (at80 j 54)) := by
    simpa only [phase54,er54,ez54,ez55] using
      (lowThirtyLinkAt _ _ _ hfourth j (54 : Fin 80) (55 : Fin 80) (by rfl))
  have f5_54 : Step 2 (s (at80 j 54)) (a (at80 j 54)) (a (at80 j 55)) (t (at80 j 54)) := by
    simpa only [phase54] using
      (lowThirtyLinkAt _ _ _ hfifth j (54 : Fin 80) (55 : Fin 80) (by rfl))
  obtain ⟨es54,ea55,small55⟩ :=
    local_zero54 (small54 := small54) (f54 := f4_54) (g54 := f5_54)
      (bs54 := (hfifth (at80 j 54)).1.2.1)
      (bt54 := (hsixth (at80 j 54)).1.2.1)
  have f4_55 : Step 3 (⟨0,0,0⟩ : Port) 8 (z (at80 j 56)) (s (at80 j 55)) := by
    simpa only [phase55,er55,ez55] using
      (lowThirtyLinkAt _ _ _ hfourth j (55 : Fin 80) (56 : Fin 80) (by rfl))
  have f5_55 : Step 3 (s (at80 j 55)) (a (at80 j 55)) (a (at80 j 56)) (t (at80 j 55)) := by
    simpa only [phase55] using
      (lowThirtyLinkAt _ _ _ hfifth j (55 : Fin 80) (56 : Fin 80) (by rfl))
  obtain ⟨es55,ez56⟩ :=
    local_zero55 (small55 := small55) (f55 := f4_55) (g55 := f5_55)
      (bs55 := (hfifth (at80 j 55)).1.2.1)
      (bt55 := (hsixth (at80 j 55)).1.2.1)
  have f4_56 : Step 0 (r (at80 j 56)) 16 (z (at80 j 57)) (s (at80 j 56)) := by
    simpa only [phase56,ez56] using
      (lowThirtyLinkAt _ _ _ hfourth j (56 : Fin 80) (57 : Fin 80) (by rfl))
  have er56 : r (at80 j 56)=(⟨1,1,7⟩ : Port) :=
    local_moving56 (lr56 := lr56) (f56 := f4_56)
      (bs56 := (hfifth (at80 j 56)).1.2.1)
  have ey57exact : y (at80 j 57)=16 := by
    simpa only [hr,er56] using ey57
  exact ⟨es53,small53,small54,es54,ea55,small55,es55,ez56,er56,ey57exact⟩

#print axioms b_one_one38_nine_low38_high_nine53_window
end Rec0Rotation.CompactDonorNineLow38HighNine53
