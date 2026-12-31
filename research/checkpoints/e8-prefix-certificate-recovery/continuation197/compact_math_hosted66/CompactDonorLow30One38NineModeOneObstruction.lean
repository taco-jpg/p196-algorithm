import CompactDonorLow30One38NineModeOneRight
import CompactDonorHighFiftyLow48

/-! The actual coefficient-one terminal cap is impossible.
The new target bounds come from the SAME fourth Link. -/
namespace Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38NineModeOneRight
open Rec0Rotation.CompactDonorHighFiftyLow48
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem third45_modes
    (h : Nat) (bh : h≤1)
    (q46 r45 r46 : Port) (y45 y46 y47 : Nat)
    (ql46 : q46.lo=1) (qd46 : q46.delay=5+q46.hi)
    (g45 : Step 1 (⟨0,0,0⟩ : Port) y45 y46 r45)
    (g46 : Step 2 q46 y46 y47 r46)
    (br45 : r45.hi≤1) (br46 : r46.hi≤1)
    (e47 : y47=11+h) :
    (y45=2 ∨ y45=3 ∨ y45=7) ∧
    (6≤y45 → y45=7 ∧ q46.hi=1 ∧ y46=14+h ∧
      r45=(⟨0,h,0⟩ : Port) ∧ r46.lo=1 ∧
      r46.delay=4+h+r46.hi) := by
  have low45:=g45.2.2.2.1
  have high45:=g45.2.2.2.2.1
  have low46:=g46.2.2.2.1
  have high46:=g46.2.2.2.2.1
  have bq46:=g46.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g45 g46
  have pair45 : y46=2*y45+r45.hi := by omega
  have shape46 : y46=5+h+9*q46.hi := by
    have hq : q46.hi=0 ∨ q46.hi=1 := by omega
    rcases hq with hz | ho <;> omega
  have modes : y45=2 ∨ y45=3 ∨ y45=7 := by
    have hq : q46.hi=0 ∨ q46.hi=1 := by omega
    rcases hq with hz | ho <;> omega
  refine ⟨modes,?_⟩
  intro hlarge
  have eq45 : y45=7 := by omega
  have qh46 : q46.hi=1 := by omega
  have eq46 : y46=14+h := by omega
  have rl45 : r45.lo=0 := by omega
  have rh45 : r45.hi=h := by omega
  have rd45 : r45.delay=0 := by omega
  have rl46 : r46.lo=1 := by omega
  have rd46 : r46.delay=4+h+r46.hi := by omega
  exact ⟨eq45,qh46,eq46,lowThirtyPortEq r45 0 h 0 rl45 rh45 rd45,rl46,rd46⟩

theorem b_one_four_links_high50_column45
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    (y (at80 j 45)=2 ∨ y (at80 j 45)=3 ∨ y (at80 j 45)=7) ∧
    (6≤y (at80 j 45) →
      y (at80 j 45)=7 ∧ (q (at80 j 46)).hi=1 ∧
      y (at80 j 46)=14+(p (at80 j 52)).hi ∧
      r (at80 j 45)=(⟨0,(p (at80 j 52)).hi,0⟩ : Port) ∧
      (r (at80 j 46)).lo=1 ∧
      (r (at80 j 46)).delay=4+(p (at80 j 52)).hi+(r (at80 j 46)).hi) := by
  have late:=b_one_four_links_high_fifty_low48 B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [index44] using
      ((patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB)
  rcases Rec0Rotation.CompactDonorBOneActualWindow.b_one_third_window
      B p q r x y hfirst hsecond hthird j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q45,ql46,qd46,_,_⟩
  have phase45 : (45 : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have g45:=lowThirtyLinkAt _ _ _ hthird j (45 : Fin 80) (46 : Fin 80) (by rfl)
  simp only [phase45,q45] at g45
  have g46:=lowThirtyLinkAt _ _ _ hthird j (46 : Fin 80) (47 : Fin 80) (by rfl)
  simp only [phase46] at g46
  exact third45_modes
    (h := (p (at80 j 52)).hi) (bh := (hsecond (at80 j 52)).1.2.1)
    (ql46 := ql46) (qd46 := qd46) (g45 := g45) (g46 := g46)
    (br45 := (hfourth (at80 j 45)).1.2.1)
    (br46 := (hfourth (at80 j 46)).1.2.1) (e47 := late.2.1)

theorem b_one_four_links_high50_ne_five
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    y (at80 j 45)≠5 := by
  have modes:=(b_one_four_links_high50_column45 B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50).1
  omega

theorem b_one_one38_one_no_terminal_cap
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
    (hone : a (at80 j ⟨38,by omega⟩)=1)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs v (fun i => portFamily i.val (E i)) := by
  intro htail
  have h50:=b_one_one38_one_terminal_high50
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hone E cs htail
  have neFive:=b_one_four_links_high50_ne_five B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
  apply neFive
  have contact:=b_one_one38_one_terminal_right_contact
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hone E cs htail
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have er44 : r (at80 j 44)=(⟨0,0,4⟩ : Port) := by
    simpa only [index44] using contact.2.2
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
  rw [er44] at exit44
  change 4+0+1=y (at80 j 45)+(q (at80 j 44)).hi at exit44
  omega

#check @b_one_four_links_high50_column45
#print axioms b_one_four_links_high50_column45
#check @b_one_four_links_high50_ne_five
#print axioms b_one_four_links_high50_ne_five
#check @b_one_one38_one_no_terminal_cap
#print axioms b_one_one38_one_no_terminal_cap
end Rec0Rotation.CompactDonorLow30One38NineModeOneObstruction
