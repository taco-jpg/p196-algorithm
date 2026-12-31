import CompactDonorLow30One38ModeTwo
import Lean.PrivateName

/-! Actual remaining C1 modes at37..44. Both actual high carries are retained. -/
namespace Rec0Rotation.CompactDonorLow30One38OtherModes
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "otherModesFourthRight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorLow30One38ModeTwo
    `Rec0Rotation.CompactDonorLow30One38ModeTwo.local_fourth_right))

private theorem local_nine_right
    (r42 r44 s41 s42 s43 s44 : Port) (z42 z43 z44 z45 : Nat)
    (lr42 : r42.lo=1) (dr42 : r42.delay=1+r42.hi)
    (lr44 : r44.lo=0)
    (f41 : Step 1 (⟨0,1,0⟩ : Port) 9 z42 s41)
    (f42 : Step 2 r42 z42 z43 s42)
    (f43 : Step 3 (⟨1,0,0⟩ : Port) z43 z44 s43)
    (f44 : Step 0 r44 z44 z45 s44)
    (b41 : s41.hi≤1) (b42 : s42.hi≤1)
    (b43 : s43.hi≤1) (b44 : s44.hi≤1) :
    r42=(⟨1,s42.hi,1+s42.hi⟩ : Port) ∧
    s41=(⟨0,1,0⟩ : Port) ∧
    s42.lo=1 ∧ s42.delay+9*s42.hi=9 ∧
    s43.lo=0 ∧ s43.delay=0 ∧
    z42=9 ∧ z43=1+s42.hi ∧ z44=3+2*s42.hi+s43.hi ∧
    r44=(⟨0,0,3+2*s42.hi+s43.hi⟩ : Port) := by
  have br42:=f42.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f41 f42 f43 f44
  have ez42 : z42=9 := by omega
  have equalHigh : r42.hi=s42.hi := by
    have cases42 : s42.hi=0 ∨ s42.hi=1 := by omega
    rcases cases42 with hzero | hone <;> omega
  have ez43 : z43=1+s42.hi := by omega
  have upper43 : z43≤2 := by omega
  have ez44 : z44=3+2*s42.hi+s43.hi := by omega
  have upper44 : z44≤6 := by omega
  exact ⟨lowThirtyPortEq r42 1 s42.hi (1+s42.hi) lr42 equalHigh (by omega),
    lowThirtyPortEq s41 0 1 0 (by omega) (by omega) (by omega),
    by omega,by omega,by omega,by omega,ez42,ez43,ez44,
    lowThirtyPortEq r44 0 0 (3+2*s42.hi+s43.hi) lr44 (by omega) (by omega)⟩

private theorem local_nine_high_sum
    (s42 s43 t41 t42 t43 : Port) (a41 a42 a43 a44 : Nat)
    (ls42 : s42.lo=1) (ds42 : s42.delay+9*s42.hi=9)
    (ls43 : s43.lo=0) (ds43 : s43.delay=0)
    (g41 : Step 1 (⟨0,1,0⟩ : Port) a41 a42 t41)
    (g42 : Step 2 s42 a42 a43 t42)
    (g43 : Step 3 s43 a43 a44 t43)
    (bt41 : t41.hi≤1) (bt42 : t42.hi≤1) (bt43 : t43.hi≤1) :
    s42.hi+s43.hi≤1 := by
  have bs42:=g42.1.2.1
  have bs43:=g43.1.2.1
  by_cases hz42 : s42.hi=0
  · omega
  · have ho42 : s42.hi=1 := by omega
    have zd42 : s42.delay=0 := by omega
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
      at g41 g42 g43
    have lower41 : 9≤a41 := by omega
    have upper42 : a42≤17 := by
      by_cases he : a41=9
      · omega
      · have hn : 10≤a41 := by omega
        omega
    have upper43 : a43≤8 := by omega
    have zero43 : s43.hi=0 := by omega
    omega

theorem b_one_one38_other_modes_right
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
    (hmode : a (at80 j ⟨38,by omega⟩)≠2) :
    (r (at80 j ⟨44,by omega⟩)).lo=0 ∧ (r (at80 j ⟨44,by omega⟩)).hi=0 ∧
    ((z (at80 j ⟨41,by omega⟩)=9 ∧
      r (at80 j ⟨42,by omega⟩)=(⟨1,(s (at80 j ⟨42,by omega⟩)).hi,1+(s (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
      s (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
      (s (at80 j ⟨42,by omega⟩)).lo=1 ∧
      (s (at80 j ⟨42,by omega⟩)).delay+9*(s (at80 j ⟨42,by omega⟩)).hi=9 ∧
      (s (at80 j ⟨43,by omega⟩)).lo=0 ∧
      (s (at80 j ⟨43,by omega⟩)).delay=0 ∧
      z (at80 j ⟨42,by omega⟩)=9 ∧
      z (at80 j ⟨43,by omega⟩)=1+(s (at80 j ⟨42,by omega⟩)).hi ∧
      z (at80 j ⟨44,by omega⟩)=3+2*(s (at80 j ⟨42,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi ∧
      (s (at80 j ⟨42,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi≤1 ∧
      r (at80 j ⟨44,by omega⟩)=(⟨0,0,3+2*(s (at80 j ⟨42,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi⟩ : Port)) ∨
     (a (at80 j ⟨38,by omega⟩)=6 ∧
      (t (at80 j ⟨39,by omega⟩)).hi=1 ∧
      z (at80 j ⟨41,by omega⟩)=10 ∧
      r (at80 j ⟨42,by omega⟩)=(⟨1,0,1⟩ : Port) ∧
      (s (at80 j ⟨41,by omega⟩)).lo=1 ∧
      (s (at80 j ⟨41,by omega⟩)).delay=0 ∧
      (s (at80 j ⟨42,by omega⟩)).lo=0 ∧
      (s (at80 j ⟨42,by omega⟩)).delay=(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨42,by omega⟩)).hi ∧
      (s (at80 j ⟨43,by omega⟩)).lo=0 ∧
      (s (at80 j ⟨43,by omega⟩)).delay=0 ∧
      z (at80 j ⟨42,by omega⟩)=(s (at80 j ⟨41,by omega⟩)).hi ∧
      z (at80 j ⟨43,by omega⟩)=2+(s (at80 j ⟨41,by omega⟩)).hi ∧
      z (at80 j ⟨44,by omega⟩)=5+2*(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi ∧
      r (at80 j ⟨44,by omega⟩)=(⟨0,0,5+2*(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi⟩ : Port))) := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  obtain ⟨es38,lt38,dt38,modes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  obtain ⟨zeroE,_,_,_,_,_,_,_,_,ls40,exit40,
      _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  obtain ⟨aa,bb,cc,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have hp44ctor:=(patched_third_first_carries B p q r x y
    hfirst hsecond hthird j).2.2 hB
  have index41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=(41 : Fin 80).val
    decide +kernel
  have index42 : (⟨42,by omega⟩ : Fin 80)=(42 : Fin 80) := by
    apply Fin.ext
    change (42 : Nat)=(42 : Fin 80).val
    decide +kernel
  have index43 : (⟨43,by omega⟩ : Fin 80)=(43 : Fin 80) := by
    apply Fin.ext
    change (43 : Nat)=(43 : Fin 80).val
    decide +kernel
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [index44] using hp44ctor
  have zeroE' : (q (at80 j 44)).hi=0 := by
    simpa only [index44] using zeroE
  have right:=b_one_five_links_right_window B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
  have er41 : r (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [index41] using right.port41
  have lr42 : (r (at80 j ⟨42,by omega⟩)).lo=1 := by
    simpa only [index42] using right.low42
  have dr42 : (r (at80 j ⟨42,by omega⟩)).delay=1+(r (at80 j ⟨42,by omega⟩)).hi := by
    simpa only [index42,zeroE',Nat.mul_zero,Nat.add_zero] using right.delay42
  have er43 : r (at80 j ⟨43,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa only [index43,zeroE'] using right.port43
  have lr44 : (r (at80 j ⟨44,by omega⟩)).lo=0 := by
    simpa only [index44,zeroE'] using right.low44
  have selected : z (at80 j ⟨41,by omega⟩)=9 ∨
      (a (at80 j ⟨38,by omega⟩)=6 ∧
       (t (at80 j ⟨39,by omega⟩)).hi=1 ∧
       z (at80 j ⟨41,by omega⟩)=10) := by
    rcases modes with m1 | m2 | m3
    · rcases m1 with ⟨_,_,_,_,es40,_,_⟩
      have hh40 : (s (at80 j ⟨40,by omega⟩)).hi=0 := congrArg Port.hi es40
      have hd40 : (s (at80 j ⟨40,by omega⟩)).delay=8 := congrArg Port.delay es40
      exact Or.inl (by omega)
    · exact False.elim (hmode m2.2.1)
    · rcases m3 with ⟨_,ha38,_,_,es40,_,_,_⟩
      have hh40 : (s (at80 j ⟨40,by omega⟩)).hi=1 := congrArg Port.hi es40
      have hd40 : (s (at80 j ⟨40,by omega⟩)).delay=
          7+(t (at80 j ⟨39,by omega⟩)).hi := congrArg Port.delay es40
      have bt39:=(ht (at80 j ⟨39,by omega⟩)).2.1
      by_cases hz39 : (t (at80 j ⟨39,by omega⟩)).hi=0
      · exact Or.inl (by omega)
      · have ho39 : (t (at80 j ⟨39,by omega⟩)).hi=1 := by omega
        exact Or.inr ⟨ha38,ho39,by omega⟩
  have phase41 : ((⟨41,by omega⟩ : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have phase42 : ((⟨42,by omega⟩ : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : ((⟨43,by omega⟩ : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : ((⟨44,by omega⟩ : Fin 80).val%4)=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have f41:=lowThirtyLinkAt _ _ _ hfourth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at f41
  have f42:=lowThirtyLinkAt _ _ _ hfourth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [phase42] at f42
  have f43:=lowThirtyLinkAt _ _ _ hfourth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [phase43] at f43
  have f44:=lowThirtyLinkAt _ _ _ hfourth j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl)
  simp only [phase44] at f44
  have g41:=lowThirtyLinkAt _ _ _ hfifth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at g41
  have g42:=lowThirtyLinkAt _ _ _ hfifth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [phase42] at g42
  have g43:=lowThirtyLinkAt _ _ _ hfifth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [phase43] at g43
  rw [er41] at f41
  rw [er43] at f43
  have bs41:=(hs (at80 j ⟨41,by omega⟩)).2.1
  have bs42:=(hs (at80 j ⟨42,by omega⟩)).2.1
  have bs43:=(hs (at80 j ⟨43,by omega⟩)).2.1
  have bs44:=(hs (at80 j ⟨44,by omega⟩)).2.1
  rcases selected with ez41 | ⟨ha38,ht39,ez41⟩
  · rw [ez41] at f41
    obtain ⟨er42',es41,ls42,ds42,ls43,ds43,ez42,ez43,ez44,er44⟩ :=
      local_nine_right (lr42 := lr42) (dr42 := dr42) (lr44 := lr44)
        (f41 := f41) (f42 := f42) (f43 := f43) (f44 := f44)
        (b41 := bs41) (b42 := bs42) (b43 := bs43) (b44 := bs44)
    rw [es41] at g41
    have highSum :=
      local_nine_high_sum (ls42 := ls42) (ds42 := ds42)
        (ls43 := ls43) (ds43 := ds43)
        (g41 := g41) (g42 := g42) (g43 := g43)
        (bt41 := (ht (at80 j ⟨41,by omega⟩)).2.1)
        (bt42 := (ht (at80 j ⟨42,by omega⟩)).2.1)
        (bt43 := (ht (at80 j ⟨43,by omega⟩)).2.1)
    exact ⟨congrArg Port.lo er44,congrArg Port.hi er44,
      Or.inl ⟨ez41,er42',es41,ls42,ds42,ls43,ds43,ez42,ez43,ez44,highSum,er44⟩⟩
  · rw [ez41] at f41
    obtain ⟨er42',ls41,ds41,ls42,ds42,ls43,ds43,ez42,ez43,ez44⟩ :=
      otherModesFourthRight (k := 0) (bk := by omega)
        (lr42 := lr42) (dr42 := dr42) (lr44 := lr44)
        (f41 := f41) (f42 := f42) (f43 := f43) (f44 := f44)
        (b41 := bs41) (b42 := bs42) (b43 := bs43) (b44 := bs44)
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at ds42 ez42 ez43 ez44
    have upper44 : z (at80 j ⟨44,by omega⟩)≤8 := by omega
    have h44:=f44
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h44
    have er44 : r (at80 j ⟨44,by omega⟩)=
        (⟨0,0,5+2*(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi⟩ : Port) :=
      lowThirtyPortEq _ 0 0 _ lr44 (by omega) (by omega)
    exact ⟨congrArg Port.lo er44,congrArg Port.hi er44,
      Or.inr ⟨ha38,ht39,ez41,er42',ls41,ds41,ls42,ds42,ls43,ds43,ez42,ez43,ez44,er44⟩⟩

#print axioms b_one_one38_other_modes_right
end Rec0Rotation.CompactDonorLow30One38OtherModes
