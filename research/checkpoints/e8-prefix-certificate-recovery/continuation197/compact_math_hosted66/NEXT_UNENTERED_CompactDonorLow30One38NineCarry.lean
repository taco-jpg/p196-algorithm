import CompactDonorLow30One38NineModeOneObstruction
import CompactDonorZero50TailModes
import CompactDonorZero50High48Sixth

/-! The actual nine-contact branch with a finite terminal continuation.
The full-profile result retains the SAME seven Links and arbitrary tail. -/
namespace Rec0Rotation.CompactDonorLow30One38NineCarry
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38NineContactHigh36
open Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction
open Rec0Rotation.CompactDonorZero50TailModes
open Rec0Rotation.CompactDonorZero50High48Sixth
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem nine_column45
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
    (hnine : z (at80 j ⟨41,by omega⟩)=9) :
    y (at80 j 45)=4+2*(s (at80 j ⟨42,by omega⟩)).hi+
      (s (at80 j ⟨43,by omega⟩)).hi ∧
    (s (at80 j ⟨42,by omega⟩)).hi+
      (s (at80 j ⟨43,by omega⟩)).hi≤1 := by
  obtain ⟨_,_,modes⟩ :=
    b_one_one38_other_modes_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  rcases modes with nine | ten
  · rcases nine with ⟨_,_,_,_,_,_,_,_,_,_,bound,er44⟩
    have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
      apply Fin.ext
      change (44 : Nat)=(44 : Fin 80).val
      decide +kernel
    have er44' : r (at80 j 44)=
        (⟨0,0,3+2*(s (at80 j ⟨42,by omega⟩)).hi+
          (s (at80 j ⟨43,by omega⟩)).hi⟩ : Port) := by
      simpa only [index44] using er44
    have qzero := (b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38).1
    have qzero' : (q (at80 j 44)).hi=0 := by
      simpa only [index44] using qzero
    have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
      simpa only [index44] using
        ((patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB)
    obtain ⟨aa,bb,cc,_,_,_,hp,_⟩ :=
      donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
    have right := b_one_five_links_right_window B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
    have exit44:=right.exit44
    rw [er44'] at exit44
    change (3+2*(s (at80 j ⟨42,by omega⟩)).hi+
      (s (at80 j ⟨43,by omega⟩)).hi)+0+1=
        y (at80 j 45)+(q (at80 j 44)).hi at exit44
    exact ⟨by omega,bound⟩
  · have ht:=ten.2.2.1
    omega

theorem b_one_one38_nine_low50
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
    (hnine : z (at80 j ⟨41,by omega⟩)=9) :
    (p (at80 j 50)).hi=0 := by
  obtain ⟨eq45,bound⟩ := nine_column45 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine
  have bp50:=(hsecond (at80 j 50)).1.2.1
  by_cases hz : (p (at80 j 50)).hi=0
  · exact hz
  · have ho : (p (at80 j 50)).hi=1 := by omega
    have modes:=(b_one_four_links_high50_column45 B p q r s x y z
      hfirst hsecond hthird hfourth j hB ho).1
    omega

theorem b_one_one38_nine_terminal_readout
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
    (p (at80 j 50)).hi=0 ∧
    s (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    s (at80 j ⟨42,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    s (at80 j ⟨43,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    r (at80 j ⟨44,by omega⟩)=(⟨0,0,5⟩ : Port) ∧
    z (at80 j ⟨42,by omega⟩)=9 ∧ z (at80 j ⟨43,by omega⟩)=2 ∧
    z (at80 j ⟨44,by omega⟩)=5 ∧
    (q (at80 j 46)).hi=1 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=6 ∧ y (at80 j 46)=13 ∧ y (at80 j 47)=10 ∧
    r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=1 ∧
    (r (at80 j 46)).delay=3+(r (at80 j 46)).hi ∧
    a (at80 j ⟨37,by omega⟩)=12 ∧
    a (at80 j ⟨38,by omega⟩)=6 ∧
    a (at80 j ⟨39,by omega⟩)=8 ∧
    a (at80 j ⟨40,by omega⟩)=17 ∧
    s (at80 j ⟨40,by omega⟩)=(⟨0,1,7⟩ : Port) ∧
    t (at80 j ⟨36,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (t (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨38,by omega⟩)).delay=6+(t (at80 j ⟨38,by omega⟩)).hi ∧
    t (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) := by
  have hzero:=b_one_one38_nine_low50 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine
  obtain ⟨eq45,bound⟩ := nine_column45 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine
  have tailmodes := (b_one_zero50_tail_modes B p q r x y
    hfirst hsecond hthird (fun i => (hfourth i).1) j hB hzero).1
  have lowtail :
      (q (at80 j 46)).hi=1 ∧ (q (at80 j 48)).hi=0 ∧
      y (at80 j 45)=6 ∧ y (at80 j 46)=13 ∧ y (at80 j 47)=10 ∧
      r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
      r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
      (r (at80 j 46)).lo=1 ∧
      (r (at80 j 46)).delay=3+(r (at80 j 46)).hi := by
    rcases tailmodes with low | nine | fourteen
    · rcases low with ⟨hq48,ey47,ey46,ey45,er45,er47,lr46,dr46⟩
      have hq46 : (q (at80 j 46)).hi=1 := by omega
      refine ⟨hq46,hq48,by omega,by omega,ey47,?_,er47,by omega,by omega⟩
      simpa only [hq46] using er45
    · rcases nine with ⟨hq48,_,_,ey45,_,_,_,_⟩
      have hq46:=(b_one_zero50_high48_six_links B p q r s t u x y z a b
        hfirst hsecond hthird hfourth hfifth hsixth j hB hzero hq48).1
      omega
    · rcases fourteen with ⟨hq48,_,_,ey45,_,_,_,_⟩
      have hq46:=(b_one_zero50_high48_six_links B p q r s t u x y z a b
        hfirst hsecond hthird hfourth hfifth hsixth j hB hzero hq48).1
      have hs42 : (s (at80 j ⟨42,by omega⟩)).hi=0 := by omega
      have hs43 : (s (at80 j ⟨43,by omega⟩)).hi=0 := by omega
      have htailS : Joined (a::b::c::cs) s (fun i => portFamily i.val (E i)) :=
        ⟨t,hfifth,⟨u,hsixth,⟨v,hseventh,htail⟩⟩⟩
      exact False.elim ((c1_nine_zero_bits_no_terminal_cap
        B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine hs42 hs43 E (a::b::c::cs)) htailS)
  rcases lowtail with ⟨hq46,hq48,ey45,ey46,ey47,er45,er47,lr46,dr46⟩
  have hs42 : (s (at80 j ⟨42,by omega⟩)).hi=1 := by omega
  have hs43 : (s (at80 j ⟨43,by omega⟩)).hi=0 := by omega
  obtain ⟨_,_,rightmodes⟩ :=
    b_one_one38_other_modes_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  have right :
      s (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
      s (at80 j ⟨42,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      s (at80 j ⟨43,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
      r (at80 j ⟨44,by omega⟩)=(⟨0,0,5⟩ : Port) ∧
      z (at80 j ⟨42,by omega⟩)=9 ∧
      z (at80 j ⟨43,by omega⟩)=2 ∧
      z (at80 j ⟨44,by omega⟩)=5 := by
    rcases rightmodes with nine | ten
    · rcases nine with ⟨_,_,es41,ls42,ds42,ls43,ds43,ez42,ez43,ez44,_,er44⟩
      refine ⟨es41,lowThirtyPortEq _ 1 1 0 ls42 hs42 (by omega),
        lowThirtyPortEq _ 0 0 0 ls43 hs43 ds43,?_,ez42,by omega,by omega⟩
      simpa only [hs42,hs43,Nat.mul_one,Nat.add_zero,
        show (3 : Nat)+2=5 from rfl] using er44
    · have ht:=ten.2.2.1
      omega
  rcases right with ⟨es41,es42,es43,er44,ez42,ez43,ez44⟩
  obtain ⟨_,lt38,dt38,middlemodes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have six :
      a (at80 j ⟨37,by omega⟩)=12 ∧
      a (at80 j ⟨38,by omega⟩)=6 ∧
      a (at80 j ⟨39,by omega⟩)=8 ∧
      a (at80 j ⟨40,by omega⟩)=17+(t (at80 j ⟨39,by omega⟩)).hi ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,1,7+(t (at80 j ⟨39,by omega⟩)).hi⟩ : Port) ∧
      t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      (t (at80 j ⟨39,by omega⟩)).lo=0 ∧
      (t (at80 j ⟨39,by omega⟩)).delay=0 := by
    rcases middlemodes with one | two | six
    · exact False.elim ((b_one_one38_one_no_terminal_cap B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 one.2.1 E cs) htail)
    · exact False.elim (hmode two.2.1)
    · exact six
  rcases six with ⟨ea37,ea38,ea39,ea40,es40,et37,lt39,dt39⟩
  have ht36:=b_one_one38_nine_terminal_cap_low36 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine E cs htail
  obtain ⟨_,_,_,_,_,_,_,_,_,_,exit40,
      _,_,_,_,_,_,_,_,_,_,_,_,_,_,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have hs40h : (s (at80 j ⟨40,by omega⟩)).hi=1 := congrArg Port.hi es40
  have hs40d : (s (at80 j ⟨40,by omega⟩)).delay=
      7+(t (at80 j ⟨39,by omega⟩)).hi := congrArg Port.delay es40
  have ht39 : (t (at80 j ⟨39,by omega⟩)).hi=0 := by omega
  have es40' : s (at80 j ⟨40,by omega⟩)=(⟨0,1,7⟩ : Port) := by
    simpa only [ht39,Nat.add_zero] using es40
  exact ⟨hzero,es41,es42,es43,er44,ez42,ez43,ez44,
    hq46,hq48,ey45,ey46,ey47,er45,er47,lr46,dr46,
    ea37,ea38,ea39,by omega,es40',
    lowThirtyPortEq _ 0 0 8 lt36 ht36 (by omega),et37,lt38,by omega,
    lowThirtyPortEq _ 0 0 0 lt39 ht39 dt39⟩

#check @b_one_one38_nine_low50
#print axioms b_one_one38_nine_low50
#check @b_one_one38_nine_terminal_readout
#print axioms b_one_one38_nine_terminal_readout
end Rec0Rotation.CompactDonorLow30One38NineCarry
