import CompactDonorNineLow39Left
import CompactDonorNineHigh39Obstruction
import CompactDonorHighFiftyHigh52
import Lean.PrivateName

/-! The low38 arm of the actual eight-contact branch cannot retain low43.
The final47--49 contradiction reuses the exact High39Obstruction contracts. -/
namespace Rec0Rotation.CompactDonorNineLow38High43
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorNineLow39Left
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorHighFiftyHigh52
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "nineLowRightSmall48" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineHigh39Obstruction
    `Rec0Rotation.CompactDonorNineHigh39Obstruction.local_small48))
macro "nineLowRightZero48" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineHigh39Obstruction
    `Rec0Rotation.CompactDonorNineHigh39Obstruction.local_zero48))
macro "nineLowRightFinal49" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineHigh39Obstruction
    `Rec0Rotation.CompactDonorNineHigh39Obstruction.local_final49))

private theorem local_boundary44
    (s44 t44 : Port) (z45 a45 : Nat)
    (f44 : Step 0 (⟨0,0,5⟩ : Port) 5 z45 s44)
    (g44 : Step 0 s44 4 a45 t44)
    (bt44 : t44.hi≤1) :
    s44=(⟨0,0,4⟩ : Port) ∧ z45=9 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 g44
  have ls44 : s44.lo=0 := by omega
  have hs44 : s44.hi=0 := by omega
  have ds44 : s44.delay=4 := by omega
  exact ⟨lowThirtyPortEq _ 0 0 4 ls44 hs44 ds44,by omega⟩

private theorem local_fourth_tail
    (r46 s45 s46 : Port) (z46 z47 : Nat)
    (lr46 : r46.lo=1) (dr46 : r46.delay=3+r46.hi)
    (choices : z47=4 ∨ z47=8)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) 9 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (bs45 : s45.hi≤1) (bs46 : s46.hi≤1) :
    s45=(⟨0,1,0⟩ : Port) ∧ z47=4 ∧ s46=(⟨1,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45 f46
  have ez46 : z46=9 := by omega
  have ez47 : z47=3+r46.hi := by omega
  have hr46 : r46.hi=1 := by
    rcases choices with four | eight <;> omega
  exact ⟨lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
    by omega,lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_fifth_modes
    (t44 t45 t46 : Port) (a45 a46 a47 : Nat)
    (f44 : Step 0 (⟨0,0,4⟩ : Port) 4 a45 t44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) a45 a46 t45)
    (f46 : Step 2 (⟨1,1,0⟩ : Port) a46 a47 t46)
    (bt44 : t44.hi≤1) (dt44 : t44.delay≤9)
    (bt45 : t45.hi≤1) (bt46 : t46.hi≤1) :
    (t44.lo=0 ∧ t44.delay+t44.hi=5 ∧
      t45=(⟨0,1,0⟩ : Port) ∧ t46=(⟨1,1,0⟩ : Port) ∧ a47=0) ∨
    (t44=(⟨0,1,9⟩ : Port) ∧ t45=(⟨1,1,0⟩ : Port)) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45 f46
  have upper45 : a45≤14 := by omega
  have lower46 : 9≤a46 := by omega
  have choices45 : a45=9 ∨ a45=14 := by omega
  rcases choices45 with nine | fourteen
  · have ea46 : a46=9 := by omega
    exact Or.inl ⟨by omega,by omega,
      lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),by omega⟩
  · exact Or.inr ⟨lowThirtyPortEq _ 0 1 9 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_small_b47
    (t44 u44 u45 u46 : Port) (b44 b45 b46 b47 : Nat)
    (lt44 : t44.lo=0) (dt44 : t44.delay+t44.hi=5)
    (f44 : Step 0 t44 b44 b45 u44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) b45 b46 u45)
    (f46 : Step 2 (⟨1,1,0⟩ : Port) b46 b47 u46)
    (bu44 : u44.hi≤1) (du44 : u44.delay≤9)
    (bu45 : u45.hi≤1) (bu46 : u46.hi≤1) :
    b47≤2 := by
  have bt44:=f44.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45 f46
  have bits44 : t44.hi=0 ∨ t44.hi=1 := by omega
  have upper45 : b45≤15 := by
    rcases bits44 with zero | one <;> omega
  have lower46 : 9≤b46 := by omega
  have upper46 : b46≤11 := by omega
  omega

theorem b_one_one38_nine_low38_high43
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
    (t (at80 j 43)).hi=1 := by
  have bt43:=(hsixth (at80 j 43)).1.2.1
  by_cases hone : (t (at80 j 43)).hi=1
  · exact hone
  · exfalso
    have ht43zero : (t (at80 j 43)).hi=0 := by omega
    obtain ⟨hp50,_,_,_,er44,_,_,ez44,_,hq48,_,_,_,er45,_,lr46,dr46,_,_,_,_,_,_,_,_,_,_⟩ :=
      b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    obtain ⟨_,_,_,_,_,_,_,_,join44,_,_,_,_,_⟩ :=
      b_one_one38_nine_low39_low38 B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
    have ea44 : a (at80 j 44)=4 := by
      simpa only [ht43zero,Nat.add_zero] using join44
    have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
    have er49:=(b_one_zero_fifty B p q r x y hfirst hsecond hthird hr j hB hp50).third49
    have tail48:=b_one_zero50_low48_five_links B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB hp50 hq48
    have choices47 : z (at80 j 47)=4 ∨ z (at80 j 47)=8 := by
      rcases tail48 with low | high
      · exact Or.inl low.2.1
      · exact Or.inr high.2.2.1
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
    obtain ⟨es44,ez45⟩:=local_boundary44 (f44 := f4_44) (g44 := f5_44raw)
      (bt44 := (hsixth (at80 j 44)).1.2.1)
    have f4_45 : Step 1 (⟨0,1,0⟩ : Port) 9 (z (at80 j 46)) (s (at80 j 45)) := by
      simpa only [phase45,er45,ez45] using
        (lowThirtyLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have f4_46 : Step 2 (r (at80 j 46))
        (z (at80 j 46)) (z (at80 j 47)) (s (at80 j 46)) := by
      simpa only [phase46] using
        (lowThirtyLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    obtain ⟨es45,ez47,es46⟩:=local_fourth_tail
      (lr46 := lr46) (dr46 := dr46) (choices := choices47)
      (f45 := f4_45) (f46 := f4_46)
      (bs45 := (hfifth (at80 j 45)).1.2.1)
      (bs46 := (hfifth (at80 j 46)).1.2.1)
    have low48 :
        r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧ z (at80 j 47)=4 ∧ z (at80 j 48)=9 ∧
        s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (s (at80 j 48)).hi=0 := by
      rcases tail48 with good | bad
      · exact good
      · have impossible:=bad.2.2.1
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
    have modes:=local_fifth_modes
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
      have small47:=local_small_b47 (lt44 := lt44) (dt44 := dt44)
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

#check @b_one_one38_nine_low38_high43
#print axioms b_one_one38_nine_low38_high43
end Rec0Rotation.CompactDonorNineLow38High43
