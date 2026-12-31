import CompactDonorLow30One38OtherModes
import CompactDonorPersistentNinePair

/-! The actual z41=9 C1 branch: a high time36 source carry either already
contradicts the original seven Links or produces the SAME persistent pair.
No P50 premise or independent final-target validity is used. -/
namespace Rec0Rotation.CompactDonorLow30One38NineContactHigh36
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem low37_high36_impossible
    (u34 u35 u36 u37 v34 v35 v36 : Port)
    (b34 b35 b36 b37 b38 c34 c35 c36 c37 : Nat)
    (g34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (g35 : Step 3 (⟨1,0,0⟩ : Port) b35 b36 u35)
    (g36 : Step 0 (⟨0,1,5⟩ : Port) b36 b37 u36)
    (g37 : Step 1 (⟨1,0,0⟩ : Port) b37 b38 u37)
    (n34 : Step 2 u34 c34 c35 v34)
    (n35 : Step 3 u35 c35 c36 v35)
    (n36 : Step 0 u36 c36 c37 v36)
    (bu35 : u35.hi≤1) (bu36 : u36.hi≤1) : False := by
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have high37:=g37.2.2.2.2.1
  have bu34:=n34.1.2.1
  have lu36:=n36.1.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g34 g35 g36 g37
  have eb36 : b36=15 := by omega
  have eb35 : b35=7 := by omega
  have eb34 : b34=17 := by omega
  have lu34 : u34.lo=1 := by omega
  have du34 : u34.delay=7+u34.hi := by omega
  have eu35 : u35=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
  have one36 : u36.lo=1 := by omega
  have upper37 : b37≤9 := by omega
  have charge36 : u36.delay+u36.hi≤4 := by omega
  rw [eu35] at n35
  have highN34:=n34.2.2.2.2.1
  have highN35:=n35.2.2.2.2.1
  have highN36:=n36.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu34,one36]
    at n34 n35 n36
  have lower35 : 7≤c35 := by omega
  have lower36 : 14≤c36 := by omega
  have upper36 : c36≤12 := by omega
  omega

private theorem high37_high36_pair
    (t38 u34 u35 u36 u37 u38 u39 v34 v35 v36 : Port)
    (b34 b35 b36 b37 b38 b39 b40 c34 c35 c36 c37 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (g34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (g35 : Step 3 (⟨1,0,0⟩ : Port) b35 b36 u35)
    (g36 : Step 0 (⟨0,1,7⟩ : Port) b36 b37 u36)
    (g37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (g38 : Step 2 t38 b38 b39 u38)
    (g39 : Step 3 (⟨0,0,0⟩ : Port) b39 b40 u39)
    (n34 : Step 2 u34 c34 c35 v34)
    (n35 : Step 3 u35 c35 c36 v35)
    (n36 : Step 0 u36 c36 c37 v36)
    (bu35 : u35.hi≤1) (bu36 : u36.hi≤1)
    (bu37 : u37.hi≤1) (bu38 : u38.hi≤1) :
    v34=(⟨1,0,9⟩ : Port) ∧ v35=(⟨0,0,0⟩ : Port) := by
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have high37:=g37.2.2.2.2.1
  have high38:=g38.2.2.2.2.1
  have high39:=g39.2.2.2.2.1
  have bt38:=g38.1.2.1
  have bu34:=n34.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt38]
    at g34 g35 g36 g37 g38 g39
  have eb36 : b36=17 := by omega
  have eb35 : b35=8 := by omega
  have eb34 : b34=18 := by omega
  have lu34 : u34.lo=1 := by omega
  have du34 : u34.delay=8+u34.hi := by omega
  have eu35 : u35=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
  have one36 : u36.lo=1 := by omega
  have upper39 : b39≤9 := by omega
  have upper38 : b38≤12 := by
    have bit38 : t38.hi=0 ∨ t38.hi=1 := by omega
    rcases bit38 with h0 | h1 <;> omega
  have upper37 : b37≤15 := by omega
  have charge36 : u36.delay+u36.hi≤8 := by omega
  rw [eu35] at n35
  have highN34:=n34.2.2.2.2.1
  have highN35:=n35.2.2.2.2.1
  have highN36:=n36.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu34,one36]
    at n34 n35 n36
  have lower35 : 8≤c35 := by omega
  have lower36 : 16≤c36 := by omega
  have upper36 : c36≤16 := by omega
  have ec36 : c36=16 := by omega
  have ec35 : c35=8 := by omega
  have zero34 : u34.hi=0 := by omega
  have ec34 : c34=9 := by omega
  exact ⟨lowThirtyPortEq _ 1 0 9 (by omega) (by omega) (by omega),
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)⟩

theorem b_one_one38_nine_high36_pair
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
    (hhigh : (t (at80 j ⟨36,by omega⟩)).hi=1) :
    v (at80 j ⟨34,by omega⟩)=(⟨1,0,9⟩ : Port) ∧
    v (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) := by
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,exit40,_,_,_,_,_,_,_,_,_,_,_,_,et34,et35,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  obtain ⟨_,lt38,dt38,modes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have phase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have g34:=lowThirtyLinkAt _ _ _ hsixth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34,et34] at g34
  have g35:=lowThirtyLinkAt _ _ _ hsixth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35,et35] at g35
  have g36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  have g37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at g39
  have n34:=lowThirtyLinkAt _ _ _ hseventh j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at n34
  have n35:=lowThirtyLinkAt _ _ _ hseventh j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at n35
  have n36:=lowThirtyLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at n36
  rcases modes with m1 | m2 | m3
  · rcases m1 with ⟨ea37,_,_,_,_,et37,_⟩
    have et36 : t (at80 j ⟨36,by omega⟩)=(⟨0,1,5⟩ : Port) :=
      lowThirtyPortEq _ 0 1 5 lt36 hhigh (by omega)
    rw [et36] at g36
    rw [et37] at g37
    exact False.elim (low37_high36_impossible
      (g34 := g34) (g35 := g35) (g36 := g36) (g37 := g37)
      (n34 := n34) (n35 := n35) (n36 := n36)
      (bu35 := (hu (at80 j ⟨35,by omega⟩)).2.1)
      (bu36 := (hu (at80 j ⟨36,by omega⟩)).2.1))
  · exact False.elim (hmode m2.2.1)
  · rcases m3 with ⟨ea37,ea38,_,_,es40,et37,lt39,dt39⟩
    have hh40 : (s (at80 j ⟨40,by omega⟩)).hi=1 := congrArg Port.hi es40
    have hd40 : (s (at80 j ⟨40,by omega⟩)).delay=
        7+(t (at80 j ⟨39,by omega⟩)).hi := congrArg Port.delay es40
    have zero39 : (t (at80 j ⟨39,by omega⟩)).hi=0 := by omega
    have et39 : t (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) :=
      lowThirtyPortEq _ 0 0 0 lt39 zero39 dt39
    have et36 : t (at80 j ⟨36,by omega⟩)=(⟨0,1,7⟩ : Port) :=
      lowThirtyPortEq _ 0 1 7 lt36 hhigh (by omega)
    have dt38' : (t (at80 j ⟨38,by omega⟩)).delay=
        6+(t (at80 j ⟨38,by omega⟩)).hi := by omega
    rw [et36] at g36
    rw [et37] at g37
    rw [et39] at g39
    exact high37_high36_pair
      (lt38 := lt38) (dt38 := dt38')
      (g34 := g34) (g35 := g35) (g36 := g36) (g37 := g37)
      (g38 := g38) (g39 := g39)
      (n34 := n34) (n35 := n35) (n36 := n36)
      (bu35 := (hu (at80 j ⟨35,by omega⟩)).2.1)
      (bu36 := (hu (at80 j ⟨36,by omega⟩)).2.1)
      (bu37 := (hu (at80 j ⟨37,by omega⟩)).2.1)
      (bu38 := (hu (at80 j ⟨38,by omega⟩)).2.1)

theorem b_one_one38_nine_terminal_cap_low36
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
    (t (at80 j ⟨36,by omega⟩)).hi=0 := by
  have bt36 := (hsixth (at80 j ⟨36,by omega⟩)).1.2.1
  by_cases hz : (t (at80 j ⟨36,by omega⟩)).hi=0
  · exact hz
  · have ho : (t (at80 j ⟨36,by omega⟩)).hi=1 := by omega
    exfalso
    obtain ⟨ev34,ev35⟩ := b_one_one38_nine_high36_pair B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine ho
    have hj:=j.isLt
    have phase34 : (at80 j (⟨34,by omega⟩ : Fin 80)).val%4=2 := by
      change (80*j.val+34)%4=2
      omega
    have next34 : tick (at80 j (⟨34,by omega⟩ : Fin 80))=
        at80 j (⟨35,by omega⟩ : Fin 80) := by
      apply Fin.ext
      change ((80*j.val+34+1)%240)=80*j.val+35
      omega
    have hp : NinePair v (at80 j (⟨34,by omega⟩ : Fin 80)) :=
      ⟨ev34,by simpa only [next34] using ev35⟩
    exact (nine_pair_no_terminal_cap E cs v _ phase34 hp) htail

#print axioms b_one_one38_nine_high36_pair
#print axioms b_one_one38_nine_terminal_cap_low36
end Rec0Rotation.CompactDonorLow30One38NineContactHigh36
