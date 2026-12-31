import CompactDonorNineHigh39Tail
import CompactDonorThirdSeam4856

/-! The actual high39 tail cannot continue through the SAME next two
right-hand Step cells. The existing finite-tail readout supplies the
premises; no independently valid final profile is introduced. -/
namespace Rec0Rotation.CompactDonorNineHigh39Obstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorNineHigh39Tail
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_small_b47
    (u44 u45 u46 : Port) (b45 b46 b47 : Nat)
    (f44 : Step 0 (⟨1,0,6⟩ : Port) 5 b45 u44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) b45 b46 u45)
    (f46 : Step 2 (⟨1,1,0⟩ : Port) b46 b47 u46)
    (bu44 : u44.hi≤1) (du44 : u44.delay≤9)
    (bu45 : u45.hi≤1) (bu46 : u46.hi≤1) :
    b47≤2 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45 f46
  have upper45 : b45≤15 := by omega
  have lower46 : 9≤b46 := by omega
  have upper46 : b46≤11 := by omega
  omega

private theorem local_small48
    (t47 u47 : Port) (a48 b47 b48 : Nat)
    (small47 : b47≤2)
    (f47 : Step 3 (⟨0,0,0⟩ : Port) 0 a48 t47)
    (g47 : Step 3 t47 b47 b48 u47)
    (bu47 : u47.hi≤1) :
    a48=0 ∧ b48≤5 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f47 g47
  have ht47 : t47.hi=0 := by omega
  have lt47 : t47.lo=0 := by omega
  exact ⟨by omega,by omega⟩

private theorem local_zero48
    (s48 t48 u48 : Port) (z49 a49 b48 b49 : Nat)
    (small48 : b48≤5)
    (f48 : Step 0 (⟨0,0,9⟩ : Port) 9 z49 s48)
    (g48 : Step 0 s48 0 a49 t48)
    (k48 : Step 0 t48 b48 b49 u48)
    (bu48 : u48.hi≤1) :
    z49=9 ∧ a49≤5 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f48 g48 k48
  have ls48 : s48.lo=0 := by omega
  have hs48 : s48.hi=0 := by omega
  have ds48 : s48.delay=0 := by omega
  have lt48 : t48.lo=0 := by omega
  have ht48 : t48.hi=0 := by omega
  have dt48 : t48.delay=b48 := by omega
  exact ⟨by omega,by omega⟩

private theorem local_final49
    (s49 t49 : Port) (z50 a49 a50 : Nat)
    (small49 : a49≤5)
    (f49 : Step 1 (⟨0,1,0⟩ : Port) 9 z50 s49)
    (g49 : Step 1 s49 a49 a50 t49)
    (bt49 : t49.hi≤1) : False := by
  have bs49:=g49.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f49 g49
  have hs49 : s49.hi=1 := by omega
  omega

theorem b_one_one38_nine_high39_no_terminal_cap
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
    (hhigh39 : b (at80 j ⟨39,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    : ¬ Joined cs v (fun i => portFamily i.val (E i)) := by
  intro htail
  obtain ⟨hp50,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  obtain ⟨_,_,_,_,_,_,ez48,er48,_,es47,_,_,_,_,ea47,et44,et45,et46,_,eb44,_⟩ :=
    b_one_one38_nine_high39_tail B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine hhigh39 E cs htail
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have er49:=(b_one_zero_fifty B p q r x y hfirst hsecond hthird hr j hB hp50).third49
  have phase44 : (44 : Fin 80).val%4=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have phase48 : (48 : Fin 80).val%4=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have phase49 : (49 : Fin 80).val%4=1 := by
    change (49 : Nat)%4=1
    decide +kernel
  have f6_44 : Step 0 (⟨1,0,6⟩ : Port) 5 (b (at80 j 45)) (u (at80 j 44)) := by
    simpa only [phase44,et44,eb44] using
      (lowThirtyLinkAt _ _ _ hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have f6_45 : Step 1 (⟨0,1,0⟩ : Port)
      (b (at80 j 45)) (b (at80 j 46)) (u (at80 j 45)) := by
    simpa only [phase45,et45] using
      (lowThirtyLinkAt _ _ _ hsixth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f6_46 : Step 2 (⟨1,1,0⟩ : Port)
      (b (at80 j 46)) (b (at80 j 47)) (u (at80 j 46)) := by
    simpa only [phase46,et46] using
      (lowThirtyLinkAt _ _ _ hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have small47:=local_small_b47
    (f44 := f6_44) (f45 := f6_45) (f46 := f6_46)
    (bu44 := (hseventh (at80 j 44)).1.2.1)
    (du44 := (hseventh (at80 j 44)).1.2.2.1)
    (bu45 := (hseventh (at80 j 45)).1.2.1)
    (bu46 := (hseventh (at80 j 46)).1.2.1)
  have f5_47 : Step 3 (⟨0,0,0⟩ : Port) 0 (a (at80 j 48)) (t (at80 j 47)) := by
    simpa only [phase47,es47,ea47] using
      (lowThirtyLinkAt _ _ _ hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have f6_47 : Step 3 (t (at80 j 47))
      (b (at80 j 47)) (b (at80 j 48)) (u (at80 j 47)) := by
    simpa only [phase47] using
      (lowThirtyLinkAt _ _ _ hsixth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  obtain ⟨ea48,small48⟩:=local_small48
    (small47 := small47) (f47 := f5_47) (g47 := f6_47)
    (bu47 := (hseventh (at80 j 47)).1.2.1)
  have f4_48 : Step 0 (⟨0,0,9⟩ : Port) 9 (z (at80 j 49)) (s (at80 j 48)) := by
    simpa only [phase48,er48,ez48] using
      (lowThirtyLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have f5_48 : Step 0 (s (at80 j 48)) 0 (a (at80 j 49)) (t (at80 j 48)) := by
    simpa only [phase48,ea48] using
      (lowThirtyLinkAt _ _ _ hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have f6_48 : Step 0 (t (at80 j 48))
      (b (at80 j 48)) (b (at80 j 49)) (u (at80 j 48)) := by
    simpa only [phase48] using
      (lowThirtyLinkAt _ _ _ hsixth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  obtain ⟨ez49,small49⟩:=local_zero48
    (small48 := small48) (f48 := f4_48) (g48 := f5_48) (k48 := f6_48)
    (bu48 := (hseventh (at80 j 48)).1.2.1)
  have f4_49 : Step 1 (⟨0,1,0⟩ : Port) 9 (z (at80 j 50)) (s (at80 j 49)) := by
    simpa only [phase49,er49,ez49] using
      (lowThirtyLinkAt _ _ _ hfourth j (49 : Fin 80) (50 : Fin 80) (by rfl))
  have f5_49 : Step 1 (s (at80 j 49))
      (a (at80 j 49)) (a (at80 j 50)) (t (at80 j 49)) := by
    simpa only [phase49] using
      (lowThirtyLinkAt _ _ _ hfifth j (49 : Fin 80) (50 : Fin 80) (by rfl))
  exact local_final49 (small49 := small49) (f49 := f4_49) (g49 := f5_49)
    (bt49 := (hsixth (at80 j 49)).1.2.1)

#check @b_one_one38_nine_high39_no_terminal_cap
#print axioms b_one_one38_nine_high39_no_terminal_cap
end Rec0Rotation.CompactDonorNineHigh39Obstruction
