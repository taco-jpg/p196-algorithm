import CompactDonorLow30One38ModeTwo
import CompactDonorZero50TailModes
import CompactDonorZero50High48Sixth

/-! The coefficient-two C1 mode joined to the actual zero-H50 tail.
Every column and profile belongs to the same seven-Link chain.
The remaining phase46 high field is retained. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38ModeTwo
open Rec0Rotation.CompactDonorZero50TailModes
open Rec0Rotation.CompactDonorZero50High48Sixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem moving_high_one (H y : Nat) (q : Port)
    (hH : H≤1) (h : Step 0 (⟨0,1,0⟩ : Port) (9+H) y q) :
    H=1 := by
  by_cases hz : H=0
  · simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hz] at h
  · omega

theorem b_one_mode_two_zero_fifty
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
    (hmode : a (at80 j ⟨38,by omega⟩)=2)
    (hzero : (p (at80 j 50)).hi=0) :
    s (at80 j 40)=(⟨0,1,9⟩ : Port) ∧
    s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    s (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    r (at80 j 44)=(⟨0,1,0⟩ : Port) ∧
    (q (at80 j 46)).hi=0 ∧ (q (at80 j 48)).hi=0 ∧
    y (at80 j 45)=2 ∧ y (at80 j 46)=4 ∧ y (at80 j 47)=10 ∧
    r (at80 j 45)=(⟨0,0,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=0 ∧
    (r (at80 j 46)).delay=4+(r (at80 j 46)).hi := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have index40 : (⟨40,by omega⟩ : Fin 80)=(40 : Fin 80) := by
    apply Fin.ext
    change (40 : Nat)=(40 : Fin 80).val
    decide +kernel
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
  have mode := b_one_one38_mode_two_right B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode
  simp only [index40,index41,index42,index43,index44] at mode
  rcases mode with
    ⟨_,_,_,_,_,ls43,ds43,_,_,_,coefficient44,modes⟩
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
  have tail := (b_one_zero50_tail_modes B p q r x y
    hfirst hsecond hthird hr j hB hzero).1
  have alternatives : y (at80 j 45)=2 ∨
      y (at80 j 45)=4 ∨ y (at80 j 45)=6 := by
    rcases tail with low | nine | fourteen
    · rcases low with ⟨_,_,_,ey45,_,_,_,_⟩
      have bf := (hthird (at80 j 46)).1.2.1
      have casesF : (q (at80 j 46)).hi=0 ∨ (q (at80 j 46)).hi=1 := by omega
      rcases casesF with f0 | f1
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
    · rcases nine with ⟨high,_,_,_,_,_,_,d46⟩
      have highData := b_one_zero50_high48_six_links B p q r s t u x y z a b
        hfirst hsecond hthird hfourth hfifth hsixth j hB hzero high
      have f0 := highData.1
      have r46 := highData.2.1
      have rd46 := congrArg Port.delay r46
      have rh46 := congrArg Port.hi r46
      change (r (at80 j 46)).delay=9 at rd46
      change (r (at80 j 46)).hi=1 at rh46
      omega
    · rcases fourteen with ⟨high,_,_,ey45,_,_,_,_⟩
      have f0 := (b_one_zero50_high48_six_links B p q r s t u x y z a b
        hfirst hsecond hthird hfourth hfifth hsixth j hB hzero high).1
      exact Or.inr (Or.inl (by omega))
  have selected :
      s (at80 j 40)=(⟨0,1,9⟩ : Port) ∧
      s (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
      r (at80 j 44)=(⟨0,1,0⟩ : Port) := by
    rcases modes with low | high
    · rcases low with ⟨_,_,er44⟩
      have he := exit44
      rw [er44] at he
      change (7+(s (at80 j 43)).hi)+0+1=y (at80 j 45) at he
      omega
    · rcases high with ⟨es40,rest⟩
      rcases rest with low41 | high41
      · rcases low41 with ⟨es41,exits⟩
        rcases exits with nine0 | nine1 | zero1
        · have he := exit44
          rw [nine0] at he
          change 9+0+1=y (at80 j 45) at he
          omega
        · have he := exit44
          rw [nine1] at he
          change 9+1+1=y (at80 j 45) at he
          omega
        · exact ⟨es40,es41,zero1⟩
      · rcases high41 with ⟨_,_,_,er44,_,_,_,_,_⟩
        have he := exit44
        rw [er44] at he
        change 1+1+1=y (at80 j 45) at he
        omega
  rcases selected with ⟨es40,es41,er44⟩
  have ey45 : y (at80 j 45)=2 := by
    have he := exit44
    rw [er44] at he
    change 0+1+1=y (at80 j 45) at he
    omega
  have sh40 := congrArg Port.hi es40
  have sh41 := congrArg Port.hi es41
  change (s (at80 j 40)).hi=1 at sh40
  change (s (at80 j 41)).hi=0 at sh41
  have ez44 : z (at80 j 44)=9+(s (at80 j 43)).hi := by omega
  have phase44 : ((44 : Fin 80).val%4)=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have f44 : Step 0 (⟨0,1,0⟩ : Port) (9+(s (at80 j 43)).hi)
      (z (at80 j 45)) (s (at80 j 44)) := by
    simpa only [phase44,er44,ez44] using
      (lowThirtyLinkAt r s z hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have sh43 := moving_high_one _ _ _ (hs (at80 j 43)).2.1 f44
  have es43 : s (at80 j 43)=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq _ 0 1 0 ls43 sh43 ds43
  rcases tail with low | nine | fourteen
  · rcases low with ⟨h48,ey47,ey46,ey45low,er45,er47,rl46,rd46⟩
    have f0 : (q (at80 j 46)).hi=0 := by omega
    have er45zero : r (at80 j 45)=(⟨0,0,0⟩ : Port) := by
      simpa only [f0] using er45
    exact ⟨es40,es41,es43,er44,f0,h48,ey45,by omega,
      ey47,er45zero,er47,by omega,by omega⟩
  · rcases nine with ⟨_,_,_,ey45nine,_,_,_,_⟩
    omega
  · rcases fourteen with ⟨_,_,_,ey45fourteen,_,_,_,_⟩
    omega

#check @b_one_mode_two_zero_fifty
#print axioms b_one_mode_two_zero_fifty
end Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
