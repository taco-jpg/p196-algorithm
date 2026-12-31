import CompactDonorLow30One38TenZeroFifty
import CompactDonorLow30One38NineModeOneObstruction

/-! The actual coefficient-ten arm fixes its phase41 high carry for both
phase50 choices. The same seven profiles and columns are retained. -/
namespace Rec0Rotation.CompactDonorLow30One38TenCarry
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38TenContact
open Rec0Rotation.CompactDonorLow30One38TenZeroFifty
open Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction
open Rec0Rotation.CompactDonorHighFiftyLow48
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem ten_high_fifty_readout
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (hhigh : (p (at80 j 50)).hi=1) :
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,0,6⟩ : Port) ∧
    z (at80 j 42)=0 ∧ z (at80 j 43)=2 ∧ z (at80 j 44)=6 ∧
    (q (at80 j 46)).hi=1 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=7 ∧ y (at80 j 46)=14+(p (at80 j 52)).hi ∧
    y (at80 j 47)=11+(p (at80 j 52)).hi ∧
    r (at80 j 45)=(⟨0,(p (at80 j 52)).hi,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,1,0⟩ : Port) ∧
    (r (at80 j 46)).lo=1 ∧
    (r (at80 j 46)).delay=4+(p (at80 j 52)).hi+(r (at80 j 46)).hi := by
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
  have hz : z (at80 j 41)=10 := by
    simpa only [index41] using hz41
  have other := b_one_one38_other_modes_right B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode
  simp only [index41,index42,index43,index44] at other
  rcases other with ⟨_,_,nine | ten⟩
  · have h9:=nine.1
    omega
  · rcases ten with
      ⟨_,_,_,_,ls41,ds41,_,_,ls43,ds43,ez42,ez43,ez44,er44⟩
    have zero44ctor := (b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38).1
    have zero44 : (q (at80 j 44)).hi=0 := by
      simpa only [index44] using zero44ctor
    obtain ⟨aa,bb,cc,_,_,_,hp,_⟩ :=
      donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
    have hp44ctor := (patched_third_first_carries B p q r x y
      hfirst hsecond hthird j).2.2 hB
    have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
      simpa only [index44] using hp44ctor
    have right := b_one_five_links_right_window B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
    have exit44:=right.exit44
    simp only [zero44,Nat.add_zero] at exit44
    rw [er44] at exit44
    change (5+2*(s (at80 j 41)).hi+(s (at80 j 43)).hi)+0+1=
      y (at80 j 45) at exit44
    have lower45 : 6≤y (at80 j 45) := by omega
    have shared := b_one_four_links_high50_column45 B p q r s x y z
      hfirst hsecond hthird hfourth j hB hhigh
    obtain ⟨ey45,hq46,ey46,er45,lr46,dr46⟩ := shared.2 lower45
    have hk : (s (at80 j 41)).hi=0 := by omega
    have hg : (s (at80 j 43)).hi=1 := by omega
    have high := b_one_four_links_high_fifty_low48 B p q r s x y z
      hfirst hsecond hthird hfourth j hB hhigh
    have es41 : s (at80 j 41)=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq _ 1 0 0 ls41 hk ds41
    have es43 : s (at80 j 43)=(⟨0,1,0⟩ : Port) :=
      lowThirtyPortEq _ 0 1 0 ls43 hg ds43
    have er44one : r (at80 j 44)=(⟨0,0,6⟩ : Port) := by
      simpa only [hk,hg,Nat.mul_zero,Nat.add_zero,
        show (5 : Nat)+1=6 from rfl] using er44
    exact ⟨es41,es43,er44one,by omega,by omega,by omega,
      hq46,high.1,ey45,ey46,high.2.1,er45,high.2.2,lr46,dr46⟩

theorem ten_actual_right_carries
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10) :
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,(p (at80 j 50)).hi,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,0,5+(p (at80 j 50)).hi⟩ : Port) ∧
    z (at80 j 42)=0 ∧ z (at80 j 43)=2 ∧
    z (at80 j 44)=5+(p (at80 j 50)).hi ∧
    y (at80 j 45)=6+(p (at80 j 50)).hi := by
  have bound50:=(hsecond (at80 j 50)).1.2.1
  by_cases hzero : (p (at80 j 50)).hi=0
  · obtain ⟨es41,es43,er44,ez42,ez43,ez44,_,_,ey45,_,_,_,_,_,_⟩ :=
      ten_zero_fifty_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hz41 hzero
    refine ⟨es41,?_,?_,ez42,ez43,?_,?_⟩
    · simpa only [hzero] using es43
    · simpa only [hzero,Nat.add_zero] using er44
    · simpa only [hzero,Nat.add_zero] using ez44
    · simpa only [hzero,Nat.add_zero] using ey45
  · have hhigh : (p (at80 j 50)).hi=1 := by omega
    obtain ⟨es41,es43,er44,ez42,ez43,ez44,_,_,ey45,_,_,_,_,_,_⟩ :=
      ten_high_fifty_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hz41 hhigh
    refine ⟨es41,?_,?_,ez42,ez43,?_,?_⟩
    · simpa only [hhigh] using es43
    · simpa only [hhigh,show (5 : Nat)+1=6 from rfl] using er44
    · simpa only [hhigh,show (5 : Nat)+1=6 from rfl] using ez44
    · simpa only [hhigh,show (6 : Nat)+1=7 from rfl] using ey45

theorem ten_terminal_contact_or_low36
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j ⟨36,by omega⟩)).hi=0 ∨ TenContact t u v a b c j := by
  have data := ten_actual_right_carries B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41
  have sh41:=congrArg Port.hi data.1
  change (s (at80 j 41)).hi=0 at sh41
  have index41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=(41 : Fin 80).val
    decide +kernel
  have alternatives := ten_terminal_cap_contact_or_carry B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 E cs hcap
  simp only [index41] at alternatives
  rcases alternatives with low36 | high41 | contact
  · exact Or.inl low36
  · omega
  · exact Or.inr contact

#check @Rec0Rotation.CompactDonorLow30One38TenCarry.ten_high_fifty_readout
#print axioms Rec0Rotation.CompactDonorLow30One38TenCarry.ten_high_fifty_readout
#check @Rec0Rotation.CompactDonorLow30One38TenCarry.ten_actual_right_carries
#print axioms Rec0Rotation.CompactDonorLow30One38TenCarry.ten_actual_right_carries
#check @Rec0Rotation.CompactDonorLow30One38TenCarry.ten_terminal_contact_or_low36
#print axioms Rec0Rotation.CompactDonorLow30One38TenCarry.ten_terminal_contact_or_low36
end Rec0Rotation.CompactDonorLow30One38TenCarry
