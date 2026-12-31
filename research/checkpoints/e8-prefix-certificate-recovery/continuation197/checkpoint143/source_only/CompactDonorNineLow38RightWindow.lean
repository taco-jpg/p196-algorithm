import CompactDonorNineLow38SeventeenHigh45

/-! The shared right window of the three remaining low38 contacts.
All source profiles and columns remain the supplied ones.
The terminal bound is supplied only by the same Joined tail. -/
namespace Rec0Rotation.CompactDonorNineLow38RightWindow
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorNineLow38High43Right
open Rec0Rotation.CompactDonorNineLow38SeventeenHigh45
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_prefix47
    (t47 u47 : Port) (b47 b48 : Nat)
    (lt47 : t47.lo=0) (dt47 : t47.delay=0)
    (lower47 : 10≤b47) (upper47 : b47≤11)
    (f47 : Step 3 t47 b47 b48 u47) (bu47 : u47.hi≤1) :
    t47=(⟨0,1,0⟩ : Port) ∧ b48≤3 ∧
    b48+20=2*b47+u47.hi ∧
    u47=(⟨1,u47.hi,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f47
  have ht47 : t47.hi=1 := by omega
  have eq48 : b48+20=2*b47+u47.hi := by omega
  exact ⟨lowThirtyPortEq _ 0 1 0 lt47 ht47 dt47,by omega,eq48,
    lowThirtyPortEq _ 1 u47.hi 0 (by omega) rfl (by omega)⟩

private theorem local_not_high47
    (t47 : Port) (a48 : Nat)
    (f47 : Step 3 (⟨0,1,0⟩ : Port) 2 a48 t47)
    (bt47 : t47.hi≤1) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f47
  omega

private theorem local_boundary48
    (s48 t48 u48 : Port) (b48 a49 b49 : Nat)
    (small48 : b48≤3)
    (f48 : Step 0 (⟨0,0,9⟩ : Port) 9 14 s48)
    (g48 : Step 0 s48 5 a49 t48)
    (h48 : Step 0 t48 b48 b49 u48)
    (bu48 : u48.hi≤1) :
    s48=(⟨0,0,5⟩ : Port) ∧
    t48=(⟨0,0,b48⟩ : Port) ∧ a49=5+b48 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f48 g48 h48
  have ls48 : s48.lo=0 := by omega
  have hs48 : s48.hi=0 := by omega
  have ds48 : s48.delay=5 := by omega
  have lt48 : t48.lo=0 := by omega
  have ht48 : t48.hi=0 := by omega
  have dt48 : t48.delay=b48 := by omega
  exact ⟨lowThirtyPortEq _ 0 0 5 ls48 hs48 ds48,
    lowThirtyPortEq _ 0 0 b48 lt48 ht48 dt48,by omega⟩

private theorem local_49
    (s49 t49 : Port) (b48 a49 a50 z50 : Nat)
    (small48 : b48≤3) (entry : a49=5+b48)
    (f49 : Step 1 (⟨0,1,0⟩ : Port) 14 z50 s49)
    (g49 : Step 1 s49 a49 a50 t49) (bt49 : t49.hi≤1) :
    s49=(⟨1,0,0⟩ : Port) ∧ z50=8 ∧
    t49=(⟨0,t49.hi,0⟩ : Port) ∧
    a50=11+2*b48+t49.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f49 g49
  have lower49 : 5≤a49 := by omega
  have upper49 : a49≤8 := by omega
  have hs49 : s49.hi=0 := by omega
  have ls49 : s49.lo=1 := by omega
  have ez50 : z50=8 := by omega
  have eq50 : a50=2*a49+1+t49.hi := by omega
  exact ⟨lowThirtyPortEq _ 1 0 0 ls49 hs49 (by omega),ez50,
    lowThirtyPortEq _ 0 t49.hi 0 (by omega) rfl (by omega),by omega⟩

private theorem local_50_51
    (s50 s51 t49 t50 t51 : Port)
    (b48 a50 a51 a52 z51 z52 : Nat)
    (entry : a50=11+2*b48+t49.hi)
    (f50 : Step 2 (⟨0,0,9⟩ : Port) 8 z51 s50)
    (g50 : Step 2 s50 a50 a51 t50)
    (f51 : Step 3 (⟨1,1,0⟩ : Port) z51 z52 s51)
    (g51 : Step 3 s51 a51 a52 t51)
    (bt50 : t50.hi≤1) (bt51 : t51.hi≤1) :
    s50=(⟨0,1,9⟩ : Port) ∧ z51=17 ∧
    a51=10+2*b48+t49.hi ∧
    s51=(⟨1,1,0⟩ : Port) ∧ z52=16 ∧
    t51=(⟨1,t51.hi,0⟩ : Port) ∧
    a52=1+4*b48+2*t49.hi+t51.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f50 g50 f51 g51
  have lower50 : 11≤a50 := by omega
  have hs50 : s50.hi=1 := by omega
  have ls50 : s50.lo=0 := by omega
  have ds50 : s50.delay=9 := by omega
  have ez51 : z51=17 := by omega
  have join51 : a51+1=a50 := by omega
  have lower51 : 10≤a51 := by omega
  have hs51 : s51.hi=1 := by omega
  have ez52 : z52=16 := by omega
  have join52 : a52+20=2*a51+1+t51.hi := by omega
  exact ⟨lowThirtyPortEq _ 0 1 9 ls50 hs50 ds50,ez51,by omega,
    lowThirtyPortEq _ 1 1 0 (by omega) hs51 (by omega),ez52,
    lowThirtyPortEq _ 1 t51.hi 0 (by omega) rfl (by omega),by omega⟩

private theorem local_52
    (r52 s52 : Port) (z53 : Nat)
    (lr52 : r52.lo=1)
    (f52 : Step 0 r52 16 z53 s52) (bs52 : s52.hi≤1) :
    r52=(⟨1,1,7⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f52
  exact lowThirtyPortEq _ 1 1 7 lr52 (by omega) (by omega)

theorem b_one_one38_nine_low38_right_window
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
  obtain ⟨_,_,_,_,_,ea47,_,shape47,join48,join49,_,_,_,_,_,_,_,_,
      _,join46,join47,modes⟩ :=
    b_one_one38_nine_low38_right_contact B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
  have upper46 : b (at80 j 46)≤18 := (hsixth (at80 j 46)).2.1
  have choices47 : b (at80 j 47)=10 ∨ b (at80 j 47)=11 := by
    rcases modes with nine | seventeen | eighteen
    · have eb45:=nine.2.2
      exact Or.inr (by omega)
    · have hu45:=b_one_one38_nine_low38_seventeen_high45
        B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail seventeen.1
      have eb45:=seventeen.2.2
      exact Or.inl (by omega)
    · have eb45:=eighteen.2.2
      exact Or.inr (by omega)
  have lower47 : 10≤b (at80 j 47) := by
    rcases choices47 with ten | eleven <;> omega
  have upper47 : b (at80 j 47)≤11 := by
    rcases choices47 with ten | eleven <;> omega
  have lt47 : (t (at80 j 47)).lo=0 := by
    have h:=congrArg Port.lo shape47
    change (t (at80 j 47)).lo=0 at h
    exact h
  have dt47 : (t (at80 j 47)).delay=0 := by
    have h:=congrArg Port.delay shape47
    change (t (at80 j 47)).delay=0 at h
    exact h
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
  have phase51 : (51 : Fin 80).val%4=3 := by
    change (51 : Nat)%4=3
    decide +kernel
  have phase52 : (52 : Fin 80).val%4=0 := by
    change (52 : Nat)%4=0
    decide +kernel
  have f6_47 : Step 3 (t (at80 j 47)) (b (at80 j 47)) (b (at80 j 48)) (u (at80 j 47)) := by
    simpa only [phase47] using
      (lowThirtyLinkAt _ _ _ hsixth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  obtain ⟨et47,small48,balance48,eu47⟩:=local_prefix47
    (lt47 := lt47) (dt47 := dt47) (lower47 := lower47) (upper47 := upper47)
    (f47 := f6_47) (bu47 := (hseventh (at80 j 47)).1.2.1)
  have ht47 : (t (at80 j 47)).hi=1 := by
    have h:=congrArg Port.hi et47
    change (t (at80 j 47)).hi=1 at h
    exact h
  have ea48 : a (at80 j 48)=5 := by omega
  have ez49 : z (at80 j 49)=14 := by omega
  obtain ⟨hp50,_,_,_,_,_,_,_,_,hq48,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have tail48:=b_one_zero50_low48_five_links B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp50 hq48
  have low48 : r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧ z (at80 j 48)=9 := by
    rcases tail48 with low | high
    · exact ⟨low.1,low.2.2.1⟩
    · have f5_47 : Step 3 (⟨0,1,0⟩ : Port) 2
          (a (at80 j 48)) (t (at80 j 47)) := by
        simpa only [phase47,high.2.2.2,ea47] using
          (lowThirtyLinkAt _ _ _ hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
      exact False.elim (local_not_high47 (f47 := f5_47)
        (bt47 := (hsixth (at80 j 47)).1.2.1))
  obtain ⟨er48,ez48⟩:=low48
  have seam:=b_one_zero_fifty B p q r x y hfirst hsecond hthird
    (fun i => (hfourth i).1) j hB hp50
  have f4_48 : Step 0 (⟨0,0,9⟩ : Port) 9 14 (s (at80 j 48)) := by
    simpa only [phase48,er48,ez48,ez49] using
      (lowThirtyLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have f5_48 : Step 0 (s (at80 j 48)) 5 (a (at80 j 49)) (t (at80 j 48)) := by
    simpa only [phase48,ea48] using
      (lowThirtyLinkAt _ _ _ hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have f6_48 : Step 0 (t (at80 j 48)) (b (at80 j 48)) (b (at80 j 49)) (u (at80 j 48)) := by
    simpa only [phase48] using
      (lowThirtyLinkAt _ _ _ hsixth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  obtain ⟨es48,et48,ea49⟩:=local_boundary48
    (small48 := small48) (f48 := f4_48) (g48 := f5_48) (h48 := f6_48)
    (bu48 := (hseventh (at80 j 48)).1.2.1)
  have f4_49 : Step 1 (⟨0,1,0⟩ : Port) 14 (z (at80 j 50)) (s (at80 j 49)) := by
    simpa only [phase49,seam.third49,ez49] using
      (lowThirtyLinkAt _ _ _ hfourth j (49 : Fin 80) (50 : Fin 80) (by rfl))
  have f5_49 : Step 1 (s (at80 j 49)) (a (at80 j 49)) (a (at80 j 50)) (t (at80 j 49)) := by
    simpa only [phase49] using
      (lowThirtyLinkAt _ _ _ hfifth j (49 : Fin 80) (50 : Fin 80) (by rfl))
  obtain ⟨es49,ez50,et49,ea50⟩:=local_49
    (small48 := small48) (entry := ea49) (f49 := f4_49) (g49 := f5_49)
    (bt49 := (hsixth (at80 j 49)).1.2.1)
  have f4_50 : Step 2 (⟨0,0,9⟩ : Port) 8 (z (at80 j 51)) (s (at80 j 50)) := by
    simpa only [phase50,seam.third50,ez50] using
      (lowThirtyLinkAt _ _ _ hfourth j (50 : Fin 80) (51 : Fin 80) (by rfl))
  have f5_50 : Step 2 (s (at80 j 50)) (a (at80 j 50)) (a (at80 j 51)) (t (at80 j 50)) := by
    simpa only [phase50] using
      (lowThirtyLinkAt _ _ _ hfifth j (50 : Fin 80) (51 : Fin 80) (by rfl))
  have f4_51 : Step 3 (⟨1,1,0⟩ : Port) (z (at80 j 51)) (z (at80 j 52)) (s (at80 j 51)) := by
    simpa only [phase51,seam.third51] using
      (lowThirtyLinkAt _ _ _ hfourth j (51 : Fin 80) (52 : Fin 80) (by rfl))
  have f5_51 : Step 3 (s (at80 j 51)) (a (at80 j 51)) (a (at80 j 52)) (t (at80 j 51)) := by
    simpa only [phase51] using
      (lowThirtyLinkAt _ _ _ hfifth j (51 : Fin 80) (52 : Fin 80) (by rfl))
  obtain ⟨es50,ez51,ea51,es51,ez52,et51,ea52⟩:=local_50_51
    (entry := ea50) (f50 := f4_50) (g50 := f5_50)
    (f51 := f4_51) (g51 := f5_51)
    (bt50 := (hsixth (at80 j 50)).1.2.1)
    (bt51 := (hsixth (at80 j 51)).1.2.1)
  have f4_52 : Step 0 (r (at80 j 52)) 16 (z (at80 j 53)) (s (at80 j 52)) := by
    simpa only [phase52,ez52] using
      (lowThirtyLinkAt _ _ _ hfourth j (52 : Fin 80) (53 : Fin 80) (by rfl))
  have er52 : r (at80 j 52)=(⟨1,1,7⟩ : Port) :=
    local_52 (lr52 := seam.thirdLow52) (f52 := f4_52)
      (bs52 := (hfifth (at80 j 52)).1.2.1)
  have ey53 : y (at80 j 53)=13 := by
    have h:=seam.thirdDelay52
    rw [er52] at h
    change (13 : Nat)=y (at80 j 53) at h
    exact h.symm
  have hq54 : (q (at80 j 54)).hi=0 := by
    have bound:=(hthird (at80 j 54)).1.2.1
    by_cases high : (q (at80 j 54)).hi=1
    · have lower:=(seam.high54_branch high).1
      omega
    · omega
  have eq54 : q (at80 j 54)=(⟨1,0,0⟩ : Port) := by
    simpa only [hq54] using seam.second54
  exact ⟨choices47,et47,ea48,ez49,small48,balance48,eu47,es48,et48,ea49,
    es49,ez50,et49,ea50,es50,ez51,ea51,es51,ez52,et51,ea52,er52,ey53,eq54⟩

#print axioms b_one_one38_nine_low38_right_window
end Rec0Rotation.CompactDonorNineLow38RightWindow
