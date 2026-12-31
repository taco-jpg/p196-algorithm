import CompactDonorLow30One38ModeTwoZeroFifty
import CompactDonorZero50Low48Fifth

/-! The actual coefficient-two C1/zero-H50 branch forces the surviving
fourth-column value eight. All seven Links belong to one chain. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoLow48
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
open Rec0Rotation.CompactDonorZero50Low48Fifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_fourth_four
    (r46 s44 s45 s46 s48 : Port) (z44 z45 z46 z49 : Nat)
    (rl46 : r46.lo=0) (rd46 : r46.delay=4+r46.hi)
    (bs44 : s44.hi≤1)
    (g44 : Step 0 (⟨0,1,0⟩ : Port) z44 z45 s44)
    (g45 : Step 1 (⟨0,0,0⟩ : Port) z45 z46 s45)
    (g46 : Step 2 r46 z46 4 s46)
    (g48 : Step 0 (⟨0,0,9⟩ : Port) 9 z49 s48) :
    s44=(⟨1,0,0⟩ : Port) ∧ s45=(⟨0,0,0⟩ : Port) ∧
    s46.lo=0 ∧ s46.delay=s46.hi ∧ s48.hi=0 := by
  have br46 : r46.hi≤1 := g46.1.2.1
  have carry46 := g46.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,rl46] at g44 g45 g46 g48
  have hr46 : r46.hi=0 := by omega
  have ez46 : z46=0 := by omega
  have ez45 : z45=0 := by omega
  have ez44 : z44=10 := by omega
  have es44 : s44=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)
  have es45 : s45=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
  exact ⟨es44,es45,by omega,by omega,by omega⟩

private theorem local_fifth_four
    (s46 s48 t44 t45 t46 t47 t48 : Port)
    (a44 a45 a46 a47 a48 a49 : Nat)
    (ls46 : s46.lo=0) (ds46 : s46.delay=s46.hi)
    (bs46 : s46.hi≤1) (hs48 : s48.hi=0)
    (f44 : Step 0 (⟨1,0,0⟩ : Port) a44 a45 t44)
    (f45 : Step 1 (⟨0,0,0⟩ : Port) a45 a46 t45)
    (f46 : Step 2 s46 a46 a47 t46)
    (f47 : Step 3 (⟨0,0,0⟩ : Port) a47 a48 t47)
    (f48 : Step 0 s48 a48 a49 t48) : False := by
  have carry48 := f48.2.2.2.2.1
  rw [hs48] at carry48
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ls46,ds46] at
    f44 f45 f46 f47
  have ea44 : a44=9 := by omega
  have ea45 : a45=9 := by omega
  have ea46 : a46=18 := by omega
  have hs46 : s46.hi=1 := by omega
  have ea47 : a47=9 := by omega
  have ea48 : a48=18 := by omega
  omega

theorem b_one_mode_two_zero50_forced_eight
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
    r (at80 j 48)=(⟨0,1,8⟩ : Port) ∧
    z (at80 j 47)=8 ∧ z (at80 j 48)=18 ∧
    s (at80 j 47)=(⟨0,1,0⟩ : Port) := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  obtain ⟨_,_,_,er44,_,hlow,_,_,_,er45,_,rl46,rd46⟩ :=
    b_one_mode_two_zero_fifty B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero
  have modes := b_one_zero50_low48_five_links B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hzero hlow
  rcases modes with low | high
  · rcases low with ⟨er48,ez47,ez48,es47,_⟩
    exfalso
    have phase44 : ((44 : Fin 80).val%4)=0 := by
      change (44 : Nat)%4=0
      decide +kernel
    have phase45 : ((45 : Fin 80).val%4)=1 := by
      change (45 : Nat)%4=1
      decide +kernel
    have phase46 : ((46 : Fin 80).val%4)=2 := by
      change (46 : Nat)%4=2
      decide +kernel
    have phase47 : ((47 : Fin 80).val%4)=3 := by
      change (47 : Nat)%4=3
      decide +kernel
    have phase48 : ((48 : Fin 80).val%4)=0 := by
      change (48 : Nat)%4=0
      decide +kernel
    have g44 : Step 0 (⟨0,1,0⟩ : Port) (z (at80 j 44))
        (z (at80 j 45)) (s (at80 j 44)) := by
      simpa only [phase44,er44] using
        (lowThirtyLinkAt r s z hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have g45 : Step 1 (⟨0,0,0⟩ : Port) (z (at80 j 45))
        (z (at80 j 46)) (s (at80 j 45)) := by
      simpa only [phase45,er45] using
        (lowThirtyLinkAt r s z hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have g46 : Step 2 (r (at80 j 46)) (z (at80 j 46)) 4
        (s (at80 j 46)) := by
      simpa only [phase46,ez47] using
        (lowThirtyLinkAt r s z hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    have g48 : Step 0 (⟨0,0,9⟩ : Port) 9 (z (at80 j 49))
        (s (at80 j 48)) := by
      simpa only [phase48,er48,ez48] using
        (lowThirtyLinkAt r s z hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
    obtain ⟨es44,es45,ls46,ds46,hs48⟩ :=
      local_fourth_four _ _ _ _ _ _ _ _ _ rl46 rd46
        (hs (at80 j 44)).2.1 g44 g45 g46 g48
    have f44 : Step 0 (⟨1,0,0⟩ : Port) (a (at80 j 44))
        (a (at80 j 45)) (t (at80 j 44)) := by
      simpa only [phase44,es44] using
        (lowThirtyLinkAt s t a hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have f45 : Step 1 (⟨0,0,0⟩ : Port) (a (at80 j 45))
        (a (at80 j 46)) (t (at80 j 45)) := by
      simpa only [phase45,es45] using
        (lowThirtyLinkAt s t a hfifth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have f46 : Step 2 (s (at80 j 46)) (a (at80 j 46))
        (a (at80 j 47)) (t (at80 j 46)) := by
      simpa only [phase46] using
        (lowThirtyLinkAt s t a hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    have f47 : Step 3 (⟨0,0,0⟩ : Port) (a (at80 j 47))
        (a (at80 j 48)) (t (at80 j 47)) := by
      simpa only [phase47,es47] using
        (lowThirtyLinkAt s t a hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
    have f48 : Step 0 (s (at80 j 48)) (a (at80 j 48))
        (a (at80 j 49)) (t (at80 j 48)) := by
      simpa only [phase48] using
        (lowThirtyLinkAt s t a hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
    exact local_fifth_four _ _ _ _ _ _ _ _ _ _ _ _ _
      ls46 ds46 (hs (at80 j 46)).2.1 hs48 f44 f45 f46 f47 f48
  · exact high

#check @b_one_mode_two_zero50_forced_eight
#print axioms b_one_mode_two_zero50_forced_eight
end Rec0Rotation.CompactDonorLow30One38ModeTwoLow48
