import CompactDonorLow30One38TenContact
import CompactDonorZero50TailModes
import CompactDonorZero50High48Sixth

/-! The actual coefficient-ten arm joined to the zero-H50 tail.
All profiles and columns remain those of the same seven Links. -/
namespace Rec0Rotation.CompactDonorLow30One38TenZeroFifty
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
open Rec0Rotation.CompactDonorZero50TailModes
open Rec0Rotation.CompactDonorZero50High48Sixth
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem ten_zero_fifty_readout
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

    (hzero : (p (at80 j 50)).hi=0) :
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,0,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,0,5⟩ : Port) ∧
    z (at80 j 42)=0 ∧ z (at80 j 43)=2 ∧ z (at80 j 44)=5 ∧
    (q (at80 j 46)).hi=1 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=6 ∧ y (at80 j 46)=13 ∧ y (at80 j 47)=10 ∧
    r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=1 ∧
    (r (at80 j 46)).delay=3+(r (at80 j 46)).hi := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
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
  · have h9 := nine.1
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
    have exit44 := right.exit44
    simp only [zero44,Nat.add_zero] at exit44
    rw [er44] at exit44
    change (5+2*(s (at80 j 41)).hi+(s (at80 j 43)).hi)+0+1=
      y (at80 j 45) at exit44
    have tail := (b_one_zero50_tail_modes B p q r x y
      hfirst hsecond hthird hr j hB hzero).1
    rcases tail with low | nine | fourteen
    · rcases low with ⟨h48,ey47,ey46,ey45,er45,er47,lr46,dr46⟩
      have fbound := (hthird (at80 j 46)).1.2.1
      have f1 : (q (at80 j 46)).hi=1 := by omega
      have sh41 : (s (at80 j 41)).hi=0 := by omega
      have sh43 : (s (at80 j 43)).hi=0 := by omega
      have es41 : s (at80 j 41)=(⟨1,0,0⟩ : Port) :=
        lowThirtyPortEq _ 1 0 0 ls41 sh41 ds41
      have es43 : s (at80 j 43)=(⟨0,0,0⟩ : Port) :=
        lowThirtyPortEq _ 0 0 0 ls43 sh43 ds43
      have er44zero : r (at80 j 44)=(⟨0,0,5⟩ : Port) := by
        simpa only [sh41,sh43,Nat.mul_zero,Nat.add_zero] using er44
      have er45one : r (at80 j 45)=(⟨0,1,0⟩ : Port) := by
        simpa only [f1] using er45
      exact ⟨es41,es43,er44zero,by omega,by omega,by omega,
        f1,h48,by omega,by omega,ey47,er45one,er47,by omega,by omega⟩
    · rcases nine with ⟨h48,_,_,ey45,_,_,_,_⟩
      have f0 := (b_one_zero50_high48_six_links B p q r s t u x y z a b
        hfirst hsecond hthird hfourth hfifth hsixth j hB hzero h48).1
      omega
    · rcases fourteen with ⟨h48,_,_,ey45,_,_,_,_⟩
      have f0 := (b_one_zero50_high48_six_links B p q r s t u x y z a b
        hfirst hsecond hthird hfourth hfifth hsixth j hB hzero h48).1
      omega

theorem ten_zero_fifty_terminal_contact_or_low36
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

    (hzero : (p (at80 j 50)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j ⟨36,by omega⟩)).hi=0 ∨ TenContact t u v a b c j := by
  have data := ten_zero_fifty_readout B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 hzero
  have sh41 := congrArg Port.hi data.1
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

#check @ten_zero_fifty_readout
#print axioms ten_zero_fifty_readout
#check @ten_zero_fifty_terminal_contact_or_low36
#print axioms ten_zero_fifty_terminal_contact_or_low36
end Rec0Rotation.CompactDonorLow30One38TenZeroFifty
