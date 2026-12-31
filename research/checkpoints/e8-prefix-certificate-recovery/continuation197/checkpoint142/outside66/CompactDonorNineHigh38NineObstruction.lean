import CompactDonorNineHigh38NinePrefix
import CompactDonorNineLow38High43
import Lean.PrivateName

/-! The SAME high-T38 coefficient9 contact has no full terminal cap. -/
namespace Rec0Rotation.CompactDonorNineHigh38NineObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorNineLow39Left
open Rec0Rotation.CompactDonorNineHigh38NinePrefix
open Rec0Rotation.CompactDonorNineLow38High43
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorHighFiftyHigh52
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


macro "high38NoFourBoundary44" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineLow38High43
    `Rec0Rotation.CompactDonorNineLow38High43.local_boundary44))
macro "high38NoFourFourthTail" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineLow38High43
    `Rec0Rotation.CompactDonorNineLow38High43.local_fourth_tail))
macro "high38NoFourFifthModes" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineLow38High43
    `Rec0Rotation.CompactDonorNineLow38High43.local_fifth_modes))
macro "high38NoFourSmall47" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineLow38High43
    `Rec0Rotation.CompactDonorNineLow38High43.local_small_b47))

theorem b_one_one38_nine_no_four44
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
    (ea44 : a (at80 j 44)=4)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    False := by
  obtain ⟨hp50,_,_,_,er44,_,_,ez44,_,hq48,_,_,_,er45,_,lr46,dr46,_,_,_,_,_,_,_,_,_,_⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have er49:=(b_one_zero_fifty B p q r x y hfirst hsecond hthird hr j hB hp50).third49
  have tail48:=b_one_zero50_low48_five_links B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp50 hq48
  have choices47 : z (at80 j 47)=4 ∨ z (at80 j 47)=8 := by
    rcases tail48 with low | high
    · exact Or.inl low.2.1
    · exact Or.inr high.2.1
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
  have f4_44 : Step 0 (⟨0,0,5⟩ : Port) 5 (z (at80 j 45)) (s (at80 j 44)) := by
    simpa only [phase44,er44,ez44] using
      (lowThirtyLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have f5_44raw : Step 0 (s (at80 j 44)) 4 (a (at80 j 45)) (t (at80 j 44)) := by
    simpa only [phase44,ea44] using
      (lowThirtyLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  obtain ⟨es44,ez45⟩:=high38NoFourBoundary44 (f44 := f4_44) (g44 := f5_44raw)
    (bt44 := (hsixth (at80 j 44)).1.2.1)
  have f4_45 : Step 1 (⟨0,1,0⟩ : Port) 9 (z (at80 j 46)) (s (at80 j 45)) := by
    simpa only [phase45,er45,ez45] using
      (lowThirtyLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f4_46 : Step 2 (r (at80 j 46))
      (z (at80 j 46)) (z (at80 j 47)) (s (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨es45,ez47,es46⟩:=high38NoFourFourthTail
    (lr46 := lr46) (dr46 := dr46) (choices := choices47)
    (f45 := f4_45) (f46 := f4_46)
    (bs45 := (hfifth (at80 j 45)).1.2.1)
    (bs46 := (hfifth (at80 j 46)).1.2.1)
  have low48 :
      r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧ z (at80 j 47)=4 ∧ z (at80 j 48)=9 ∧
      s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (s (at80 j 48)).hi=0 := by
    rcases tail48 with good | bad
    · exact good
    · have impossible:=bad.2.1
      omega
  obtain ⟨er48,_,ez48,es47,_⟩:=low48
  have f5_44 : Step 0 (⟨0,0,4⟩ : Port) 4 (a (at80 j 45)) (t (at80 j 44)) := by
    simpa only [es44] using f5_44raw
  have f5_45 : Step 1 (⟨0,1,0⟩ : Port)
      (a (at80 j 45)) (a (at80 j 46)) (t (at80 j 45)) := by
    simpa only [phase45,es45] using
      (lowThirtyLinkAt _ _ _ hfifth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f5_46 : Step 2 (⟨1,1,0⟩ : Port)
      (a (at80 j 46)) (a (at80 j 47)) (t (at80 j 46)) := by
    simpa only [phase46,es46] using
      (lowThirtyLinkAt _ _ _ hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have modes:=high38NoFourFifthModes
    (f44 := f5_44) (f45 := f5_45) (f46 := f5_46)
    (bt44 := (hsixth (at80 j 44)).1.2.1)
    (dt44 := (hsixth (at80 j 44)).1.2.2.1)
    (bt45 := (hsixth (at80 j 45)).1.2.1)
    (bt46 := (hsixth (at80 j 46)).1.2.1)
  rcases modes with good | pair
  · obtain ⟨lt44,dt44,et45,et46,ea47⟩:=good
    have f6_44 : Step 0 (t (at80 j 44))
        (b (at80 j 44)) (b (at80 j 45)) (u (at80 j 44)) := by
      simpa only [phase44] using
        (lowThirtyLinkAt _ _ _ hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have f6_45 : Step 1 (⟨0,1,0⟩ : Port)
        (b (at80 j 45)) (b (at80 j 46)) (u (at80 j 45)) := by
      simpa only [phase45,et45] using
        (lowThirtyLinkAt _ _ _ hsixth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have f6_46 : Step 2 (⟨1,1,0⟩ : Port)
        (b (at80 j 46)) (b (at80 j 47)) (u (at80 j 46)) := by
      simpa only [phase46,et46] using
        (lowThirtyLinkAt _ _ _ hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    have small47:=high38NoFourSmall47 (lt44 := lt44) (dt44 := dt44)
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
    obtain ⟨ea48,small48⟩:=nineLowRightSmall48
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
    obtain ⟨ez49,small49⟩:=nineLowRightZero48
      (small48 := small48) (f48 := f4_48) (g48 := f5_48) (k48 := f6_48)
      (bu48 := (hseventh (at80 j 48)).1.2.1)
    have f4_49 : Step 1 (⟨0,1,0⟩ : Port) 9 (z (at80 j 50)) (s (at80 j 49)) := by
      simpa only [phase49,er49,ez49] using
        (lowThirtyLinkAt _ _ _ hfourth j (49 : Fin 80) (50 : Fin 80) (by rfl))
    have f5_49 : Step 1 (s (at80 j 49))
        (a (at80 j 49)) (a (at80 j 50)) (t (at80 j 49)) := by
      simpa only [phase49] using
        (lowThirtyLinkAt _ _ _ hfifth j (49 : Fin 80) (50 : Fin 80) (by rfl))
    exact nineLowRightFinal49 (small49 := small49) (f49 := f4_49) (g49 := f5_49)
      (bt49 := (hsixth (at80 j 49)).1.2.1)
  · have hj:=j.isLt
    have fullPhase44 : (at80 j (44 : Fin 80)).val%4=0 := by
      dsimp only [at80]
      change (80*j.val+44)%4=0
      omega
    have next44 : tick (at80 j (44 : Fin 80))=at80 j (45 : Fin 80) := by
      apply Fin.ext
      dsimp only [tick,at80]
      change (80*j.val+44+1)%240=80*j.val+45
      omega
    have hp : MovingNinePair t (at80 j 44) :=
      ⟨pair.1,by simpa only [next44] using pair.2⟩
    have tail : Joined (b::c::cs) t (fun i => portFamily i.val (E i)) :=
      ⟨u,hsixth,⟨v,hseventh,htail⟩⟩
    exact (moving_nine_pair_no_terminal_cap E (b::c::cs) t (at80 j 44) fullPhase44 hp) tail


theorem b_one_one38_nine_high38_nine_no_terminal_cap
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
    (hK1 : (t (at80 j ⟨38,by omega⟩)).hi=1)
    (h9 : c (at80 j ⟨37,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ea44⟩ :=
    b_one_one38_nine_high38_nine_prefix B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK1 h9 E cs htail
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  rw [index44] at ea44
  exact b_one_one38_nine_no_four44 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine ea44 E cs htail

#check @b_one_one38_nine_no_four44
#print axioms b_one_one38_nine_no_four44
#check @b_one_one38_nine_high38_nine_no_terminal_cap
#print axioms b_one_one38_nine_high38_nine_no_terminal_cap
end Rec0Rotation.CompactDonorNineHigh38NineObstruction
