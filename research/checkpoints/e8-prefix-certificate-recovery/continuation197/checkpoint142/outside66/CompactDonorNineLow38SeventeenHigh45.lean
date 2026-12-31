import CompactDonorNineLow38High43Right
import Lean.PrivateName

/-! The c44=17 contact requires the actual U45 high carry.
The contradiction retains all seven supplied Links and the same Joined tail. -/
namespace Rec0Rotation.CompactDonorNineLow38SeventeenHigh45
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorNineLow39Left
open Rec0Rotation.CompactDonorNineLow38High43
open Rec0Rotation.CompactDonorNineLow38High43Right
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "seventeenBoundary44" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineLow38High43Right
    `Rec0Rotation.CompactDonorNineLow38High43Right.local_boundary44))
macro "seventeenFourthRight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineLow38High43Right
    `Rec0Rotation.CompactDonorNineLow38High43Right.local_fourth_right))

private theorem seventeen_low45_prefix
    (t47 u46 u47 v44 v45 v46 v47 : Port)
    (c45 c46 c47 c48 b48 : Nat)
    (lt47 : t47.lo=0) (dt47 : t47.delay=0)
    (g44 : Step 0 (⟨0,1,7⟩ : Port) 17 c45 v44)
    (g45 : Step 1 (⟨0,0,0⟩ : Port) c45 c46 v45)
    (f46 : Step 2 (⟨1,1,2⟩ : Port) 16 9 u46)
    (g46 : Step 2 u46 c46 c47 v46)
    (f47 : Step 3 t47 9 b48 u47)
    (g47 : Step 3 u47 c47 c48 v47)
    (bv44 : v44.hi≤1) (bv45 : v45.hi≤1)
    (bv46 : v46.hi≤1) (bv47 : v47.hi≤1) :
    t47.hi=1 ∧ b48=9 ∧ 12≤c47 ∧ u47=(⟨0,1,0⟩ : Port) := by
  have bu46:=g46.1.2.1
  have bu47:=g47.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g44 g45 f46 g46 f47 g47
  have lower45 : 7≤c45 := by omega
  have upper45 : c45≤9 := by omega
  have lower46 : 14≤c46 := by omega
  have hu46 : u46.hi=1 := by omega
  have lower47 : 12≤c47 := by omega
  have hu47 : u47.hi=1 := by omega
  exact ⟨by omega,by omega,lower47,
    lowThirtyPortEq _ 0 1 0 (by omega) hu47 (by omega)⟩

private theorem seventeen_low45_middle
    (s48 s49 s50 t48 t49 t50 u48 : Port)
    (a49 a50 a51 z50 z51 b49 : Nat)
    (f48 : Step 0 (⟨0,0,9⟩ : Port) 9 14 s48)
    (g48 : Step 0 s48 5 a49 t48)
    (h48 : Step 0 t48 9 b49 u48)
    (f49 : Step 1 (⟨0,1,0⟩ : Port) 14 z50 s49)
    (g49 : Step 1 s49 a49 a50 t49)
    (f50 : Step 2 (⟨0,0,9⟩ : Port) z50 z51 s50)
    (g50 : Step 2 s50 a50 a51 t50)
    (bt48 : t48.hi≤1) (bt49 : t49.hi≤1)
    (bt50 : t50.hi≤1) (bu48 : u48.hi≤1) :
    t48=(⟨0,0,9⟩ : Port) ∧ t49=(⟨1,0,0⟩ : Port) := by
  have bs48:=g48.1.2.1
  have bs49:=g49.1.2.1
  have bs50:=g50.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f48 g48 h48 f49 g49 f50 g50
  have ls48 : s48.lo=0 := by omega
  have hs48 : s48.hi=0 := by omega
  have ds48 : s48.delay=5 := by omega
  have lt48 : t48.lo=0 := by omega
  have dt48 : t48.delay=9 := by omega
  have join49 : a49=14+t48.hi := by omega
  have hs49 : s49.hi=1 := by omega
  have ez50 : z50=9 := by omega
  have hs50 : s50.hi=0 := by omega
  have upper50 : a50≤9 := by omega
  have join50 : a50=9+2*t48.hi+t49.hi := by omega
  have ht48 : t48.hi=0 := by omega
  have ht49 : t49.hi=0 := by omega
  exact ⟨lowThirtyPortEq _ 0 0 9 lt48 ht48 dt48,
    lowThirtyPortEq _ 1 0 0 (by omega) ht49 (by omega)⟩

private theorem seventeen_low45_final
    (u48 u49 v47 v48 : Port) (b49 b50 c47 c48 c49 : Nat)
    (lower47 : 12≤c47)
    (f48 : Step 0 (⟨0,0,9⟩ : Port) 9 b49 u48)
    (f49 : Step 1 (⟨1,0,0⟩ : Port) b49 b50 u49)
    (g47 : Step 3 (⟨0,1,0⟩ : Port) c47 c48 v47)
    (g48 : Step 0 u48 c48 c49 v48)
    (bu48 : u48.hi≤1) (bu49 : u49.hi≤1)
    (bv47 : v47.hi≤1) (bv48 : v48.hi≤1) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f48 f49 g47 g48
  have hu48 : u48.hi=0 := by omega
  have lu48 : u48.lo=0 := by omega
  have lower49 : 9≤b49 := by omega
  have upper49 : b49≤9 := by omega
  have du48 : u48.delay=0 := by omega
  have ec48 : c48=0 := by omega
  omega

theorem b_one_one38_nine_low38_seventeen_high45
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
    (h17 : c (at80 j 44)=17) :
    (u (at80 j 45)).hi=1 := by
  by_cases high : (u (at80 j 45)).hi=1
  · exact high
  · exfalso
    have hu45zero : (u (at80 j 45)).hi=0 := by
      have bound:=(hseventh (at80 j 45)).1.2.1
      omega
    obtain ⟨_,_,_,_,_,_,et46,et47,join48,join49,_,_,_,_,_,_,_,_,
        shape45,join46,join47,modes⟩ :=
      b_one_one38_nine_low38_right_contact B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
    have selected : u (at80 j 44)=(⟨0,1,7⟩ : Port) ∧ b (at80 j 45)=8 := by
      rcases modes with nine | seventeen | eighteen
      · have wrong:=nine.1
        omega
      · exact seventeen.2
      · have wrong:=eighteen.1
        omega
    obtain ⟨eu44,eb45⟩:=selected
    have eu45 : u (at80 j 45)=(⟨0,0,0⟩ : Port) := by
      simpa only [hu45zero] using shape45
    have eb46 : b (at80 j 46)=16 := by omega
    have eb47 : b (at80 j 47)=9 := by omega
    have lt47 : (t (at80 j 47)).lo=0 := by
      have h:=congrArg Port.lo et47
      change (t (at80 j 47)).lo=0 at h
      exact h
    have dt47 : (t (at80 j 47)).delay=0 := by
      have h:=congrArg Port.delay et47
      change (t (at80 j 47)).delay=0 at h
      exact h
    have hv : ∀ i : Time, Valid i.val (v i) :=
      fun i => (joined_rows_physical E cs v htail i).1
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
    have phase50 : (50 : Fin 80).val%4=2 := by
      change (50 : Nat)%4=2
      decide +kernel
    have f7_44 : Step 0 (⟨0,1,7⟩ : Port) 17 (c (at80 j 45)) (v (at80 j 44)) := by
      simpa only [phase44,eu44,h17] using
        (lowThirtyLinkAt _ _ _ hseventh j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have f7_45 : Step 1 (⟨0,0,0⟩ : Port) (c (at80 j 45)) (c (at80 j 46)) (v (at80 j 45)) := by
      simpa only [phase45,eu45] using
        (lowThirtyLinkAt _ _ _ hseventh j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have f6_46 : Step 2 (⟨1,1,2⟩ : Port) 16 9 (u (at80 j 46)) := by
      simpa only [phase46,et46,eb46,eb47] using
        (lowThirtyLinkAt _ _ _ hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    have f7_46 : Step 2 (u (at80 j 46)) (c (at80 j 46)) (c (at80 j 47)) (v (at80 j 46)) := by
      simpa only [phase46] using
        (lowThirtyLinkAt _ _ _ hseventh j (46 : Fin 80) (47 : Fin 80) (by rfl))
    have f6_47 : Step 3 (t (at80 j 47)) 9 (b (at80 j 48)) (u (at80 j 47)) := by
      simpa only [phase47,eb47] using
        (lowThirtyLinkAt _ _ _ hsixth j (47 : Fin 80) (48 : Fin 80) (by rfl))
    have f7_47 : Step 3 (u (at80 j 47)) (c (at80 j 47)) (c (at80 j 48)) (v (at80 j 47)) := by
      simpa only [phase47] using
        (lowThirtyLinkAt _ _ _ hseventh j (47 : Fin 80) (48 : Fin 80) (by rfl))
    obtain ⟨ht47,eb48,lower47,eu47⟩:=seventeen_low45_prefix
      (lt47 := lt47) (dt47 := dt47)
      (g44 := f7_44) (g45 := f7_45) (f46 := f6_46) (g46 := f7_46)
      (f47 := f6_47) (g47 := f7_47)
      (bv44 := (hv (at80 j 44)).2.1) (bv45 := (hv (at80 j 45)).2.1)
      (bv46 := (hv (at80 j 46)).2.1) (bv47 := (hv (at80 j 47)).2.1)
    have ea48 : a (at80 j 48)=5 := by omega
    have ez49 : z (at80 j 49)=14 := by omega
    obtain ⟨hp50,_,_,_,er44,_,_,ez44,_,hq48,_,_,_,er45,_,lr46,dr46,
        _,_,_,_,_,_,_,_,_,_⟩ :=
      b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    have high43:=b_one_one38_nine_low38_high43 B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
    obtain ⟨_,_,_,_,_,_,_,_,join44,_,_,_,_,_⟩ :=
      b_one_one38_nine_low39_low38 B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
    have ea44 : a (at80 j 44)=5 := by simpa only [high43] using join44
    have tail48:=b_one_zero50_low48_five_links B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB hp50 hq48
    have choices47 : z (at80 j 47)=4 ∨ z (at80 j 47)=8 := by
      rcases tail48 with low | high
      · exact Or.inl low.2.1
      · exact Or.inr high.2.1
    have f4_44 : Step 0 (⟨0,0,5⟩ : Port) 5 (z (at80 j 45)) (s (at80 j 44)) := by
      simpa only [phase44,er44,ez44] using
        (lowThirtyLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have f5_44 : Step 0 (s (at80 j 44)) 5 (a (at80 j 45)) (t (at80 j 44)) := by
      simpa only [phase44,ea44] using
        (lowThirtyLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    obtain ⟨_,ez45⟩:=seventeenBoundary44 (f44 := f4_44) (g44 := f5_44)
      (bt44 := (hsixth (at80 j 44)).1.2.1)
    have f4_45 : Step 1 (⟨0,1,0⟩ : Port) 10 (z (at80 j 46)) (s (at80 j 45)) := by
      simpa only [phase45,er45,ez45] using
        (lowThirtyLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have f4_46 : Step 2 (r (at80 j 46)) (z (at80 j 46)) (z (at80 j 47)) (s (at80 j 46)) := by
      simpa only [phase46] using
        (lowThirtyLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    have ez47 : z (at80 j 47)=4 :=
      (seventeenFourthRight (lr46 := lr46) (dr46 := dr46) (choices := choices47)
        (f45 := f4_45) (f46 := f4_46)
        (bs45 := (hfifth (at80 j 45)).1.2.1)
        (bs46 := (hfifth (at80 j 46)).1.2.1)).2.2.1
    have low48 : r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧ z (at80 j 48)=9 := by
      rcases tail48 with low | high
      · exact ⟨low.1,low.2.2.1⟩
      · have wrong:=high.2.1
        omega
    obtain ⟨er48,ez48⟩:=low48
    have seam:=b_one_zero_fifty B p q r x y hfirst hsecond hthird
      (fun i => (hfourth i).1) j hB hp50
    have f4_48 : Step 0 (⟨0,0,9⟩ : Port) 9 14 (s (at80 j 48)) := by
      simpa only [phase48,er48,ez48,ez49] using
        (lowThirtyLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
    have f5_48 : Step 0 (s (at80 j 48)) 5 (a (at80 j 49)) (t (at80 j 48)) := by
      simpa only [phase48,ea48] using
        (lowThirtyLinkAt _ _ _ hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
    have f6_48 : Step 0 (t (at80 j 48)) 9 (b (at80 j 49)) (u (at80 j 48)) := by
      simpa only [phase48,eb48] using
        (lowThirtyLinkAt _ _ _ hsixth j (48 : Fin 80) (49 : Fin 80) (by rfl))
    have f4_49 : Step 1 (⟨0,1,0⟩ : Port) 14 (z (at80 j 50)) (s (at80 j 49)) := by
      simpa only [phase49,seam.third49,ez49] using
        (lowThirtyLinkAt _ _ _ hfourth j (49 : Fin 80) (50 : Fin 80) (by rfl))
    have f5_49 : Step 1 (s (at80 j 49)) (a (at80 j 49)) (a (at80 j 50)) (t (at80 j 49)) := by
      simpa only [phase49] using
        (lowThirtyLinkAt _ _ _ hfifth j (49 : Fin 80) (50 : Fin 80) (by rfl))
    have f4_50 : Step 2 (⟨0,0,9⟩ : Port) (z (at80 j 50)) (z (at80 j 51)) (s (at80 j 50)) := by
      simpa only [phase50,seam.third50] using
        (lowThirtyLinkAt _ _ _ hfourth j (50 : Fin 80) (51 : Fin 80) (by rfl))
    have f5_50 : Step 2 (s (at80 j 50)) (a (at80 j 50)) (a (at80 j 51)) (t (at80 j 50)) := by
      simpa only [phase50] using
        (lowThirtyLinkAt _ _ _ hfifth j (50 : Fin 80) (51 : Fin 80) (by rfl))
    obtain ⟨et48,et49⟩:=seventeen_low45_middle
      (f48 := f4_48) (g48 := f5_48) (h48 := f6_48)
      (f49 := f4_49) (g49 := f5_49) (f50 := f4_50) (g50 := f5_50)
      (bt48 := (hsixth (at80 j 48)).1.2.1)
      (bt49 := (hsixth (at80 j 49)).1.2.1)
      (bt50 := (hsixth (at80 j 50)).1.2.1)
      (bu48 := (hseventh (at80 j 48)).1.2.1)
    have f6_49 : Step 1 (⟨1,0,0⟩ : Port) (b (at80 j 49)) (b (at80 j 50)) (u (at80 j 49)) := by
      simpa only [phase49,et49] using
        (lowThirtyLinkAt _ _ _ hsixth j (49 : Fin 80) (50 : Fin 80) (by rfl))
    have f7_48 : Step 0 (u (at80 j 48)) (c (at80 j 48)) (c (at80 j 49)) (v (at80 j 48)) := by
      simpa only [phase48] using
        (lowThirtyLinkAt _ _ _ hseventh j (48 : Fin 80) (49 : Fin 80) (by rfl))
    exact seventeen_low45_final (lower47 := lower47)
      (f48 := by simpa only [et48] using f6_48) (f49 := f6_49)
      (g47 := by simpa only [eu47] using f7_47) (g48 := f7_48)
      (bu48 := (hseventh (at80 j 48)).1.2.1)
      (bu49 := (hseventh (at80 j 49)).1.2.1)
      (bv47 := (hv (at80 j 47)).2.1) (bv48 := (hv (at80 j 48)).2.1)

#print axioms b_one_one38_nine_low38_seventeen_high45
end Rec0Rotation.CompactDonorNineLow38SeventeenHigh45
