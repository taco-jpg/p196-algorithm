import CompactDonorBZeroActualWindow
import CompactDonorEscapeSecondBarrier
import Lean.PrivateName

/-! The B0, low48 arm has three exact actual third-column contacts.
The statement keeps all free target carries. It applies inside any SAME
terminal continuation without substituting a canonical profile. -/
namespace Rec0Rotation.CompactDonorBZeroLow48Contact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorBZeroActualWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "bZeroContactDelete" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.delete_linear))
macro "bZeroContactGrow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.grow_linear))
macro "bZeroContactOdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.odd_linear))

private theorem local_contacts
    (c : Nat) (bc : c≤1)
    (q46 q48 r44 r45 r46 r47 r48 : Port)
    (y45 y46 y47 y48 y49 : Nat)
    (lq46 : q46.lo=1) (dq46 : q46.delay=1+q46.hi)
    (lq48 : q48.lo=0) (dq48 : q48.delay+q48.hi=3+2*c)
    (f44 : Step 0 (⟨0,1,3⟩ : Port) 13 y45 r44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) y45 y46 r45)
    (f46 : Step 2 q46 y46 y47 r46)
    (f47 : Step 3 (⟨0,0,0⟩ : Port) y47 y48 r47)
    (f48 : Step 0 q48 y48 y49 r48)
    (bh44 : r44.hi≤1) (bd44 : r44.delay≤9)
    (bh45 : r45.hi≤1) (bh46 : r46.hi≤1)
    (bh47 : r47.hi≤1) (bh48 : r48.hi≤1) :
    (y45=9 ∧ q48.hi=0 ∧ c=q46.hi ∧
      y46=9 ∧ y47=1+c ∧ y48=3+2*c ∧
      r45=(⟨0,1,0⟩ : Port) ∧
      r46=(⟨1,c,9-9*c⟩ : Port) ∧
      r47=(⟨0,1,0⟩ : Port) ∧ r48.lo=0 ∧
      r48.delay+r48.hi+3+2*c=y49) ∨
    (y45=10 ∧ c=1 ∧ q46.hi=0 ∧ q48.hi=0 ∧
      y46=0 ∧ y47=2 ∧ y48=5 ∧
      r45=(⟨1,0,0⟩ : Port) ∧
      r46=(⟨0,r46.hi,r46.hi⟩ : Port) ∧
      r47=(⟨0,1,0⟩ : Port) ∧ r48.lo=0 ∧
      r48.delay+r48.hi+5=y49) ∨
    (y45=12 ∧ q46.hi=0 ∧ q48.hi=1 ∧
      y46=4+c ∧ y47=6+c ∧ y48=12+2*c ∧
      r45=(⟨1,c,0⟩ : Port) ∧
      r46=(⟨0,r46.hi,4+c+r46.hi⟩ : Port) ∧
      r47=(⟨0,0,0⟩ : Port) ∧ r48.lo=1 ∧
      r48.delay+r48.hi+2+2*c=y49) := by
  obtain ⟨_,_,_,_,_,_,e44,b44,_,_⟩ :=
    bZeroContactDelete 0 _ _ _ _ f44 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl45,dr45,e45,ll45,ul45,lh45,uh45⟩ :=
    bZeroContactOdd 1 _ _ _ _ f45 (by rfl) (by rfl)
  obtain ⟨_,bq46,_,_,_,bl46,dr46,e46,b46,ll46,ul46⟩ :=
    bZeroContactGrow 2 _ _ _ _ f46 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl47,dr47,e47,ll47,ul47,lh47,uh47⟩ :=
    bZeroContactOdd 3 _ _ _ _ f47 (by rfl) (by rfl)
  obtain ⟨_,bq48,_,_,_,bl48,e48,b48,lh48,uh48⟩ :=
    bZeroContactDelete 0 _ _ _ _ f48 (by rfl) (by rfl)
  clear f44 f45 f46 f47 f48
  change 13+0=10*r44.lo+3 at e44
  change 13+r44.hi+r44.delay=10*1+y45 at b44
  change 2*y45+0+r45.hi=10*r45.lo+10*1+y46 at e45
  change 10*r45.lo≤y45+0 at ll45
  change y45+0≤10*r45.lo+9 at ul45
  change 10*1≤y45+r45.hi at lh45
  change y45+r45.hi≤10*1+9 at uh45
  change 2*y47+0+r47.hi=10*r47.lo+10*0+y48 at e47
  change 10*r47.lo≤y47+0 at ll47
  change y47+0≤10*r47.lo+9 at ul47
  change 10*0≤y47+r47.hi at lh47
  change y47+r47.hi≤10*0+9 at uh47
  have lower45 : 9≤y45 := by omega
  have upper45 : y45≤13 := by omega
  by_cases h9 : y45=9
  · have lr45 : r45.lo=0 := by omega
    have hr45 : r45.hi=1 := by omega
    have ey46 : y46=9 := by omega
    have lr46 : r46.lo=1 := by omega
    have ey47 : y47=1+q46.hi := by omega
    have lr47 : r47.lo=0 := by omega
    have upper48 : y48≤5 := by omega
    have zero48 : q48.hi=0 := by omega
    have lr48 : r48.lo=0 := by omega
    have ey48 : y48=3+2*c := by omega
    have hc : c=q46.hi := by omega
    have hr47 : r47.hi=1 := by omega
    have hr46 : r46.hi=c := by omega
    have delay46 : r46.delay=9-9*c := by omega
    exact Or.inl ⟨h9,zero48,hc,ey46,by omega,ey48,
      seamPortEq _ 0 1 0 lr45 hr45 dr45,
      seamPortEq _ 1 c (9-9*c) lr46 hr46 delay46,
      seamPortEq _ 0 1 0 lr47 hr47 dr47,lr48,by omega⟩
  · have lower45' : 10≤y45 := by omega
    have lr45 : r45.lo=1 := by omega
    have upper46 : y46≤7 := by omega
    have zero46 : q46.hi=0 := by omega
    have lr46 : r46.lo=0 := by omega
    have ey47 : y47=y46+2 := by omega
    have lr47 : r47.lo=0 := by omega
    have ey48 : y48=2*y46+4+r47.hi := by omega
    by_cases zero48 : q48.hi=0
    · have lr48 : r48.lo=0 := by omega
      have hc : c=1 := by omega
      have out45 : y45=10 := by omega
      have out46 : y46=0 := by omega
      have hr45 : r45.hi=0 := by omega
      have hr47 : r47.hi=1 := by omega
      exact Or.inr (Or.inl ⟨out45,hc,zero46,zero48,
        out46,by omega,by omega,
        seamPortEq _ 1 0 0 lr45 hr45 dr45,
        seamPortEq _ 0 r46.hi r46.hi lr46 rfl (by omega),
        seamPortEq _ 0 1 0 lr47 hr47 dr47,lr48,by omega⟩)
    · have one48 : q48.hi=1 := by omega
      have lr48 : r48.lo=1 := by omega
      have out48 : y48=12+2*c := by omega
      have out46 : y46=4+c := by omega
      have out45 : y45=12 := by omega
      have hr45 : r45.hi=c := by omega
      have hr47 : r47.hi=0 := by omega
      exact Or.inr (Or.inr ⟨out45,zero46,one48,
        out46,by omega,out48,
        seamPortEq _ 1 c 0 lr45 hr45 dr45,
        seamPortEq _ 0 r46.hi (4+c+r46.hi) lr46 rfl (by omega),
        seamPortEq _ 0 0 0 lr47 hr47 dr47,lr48,by omega⟩)

theorem b_zero_low48_four_links_contacts
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0) :
    (p (at80 j 50)).hi=1 ∧
    ((y (at80 j 45)=9 ∧ (q (at80 j 48)).hi=0 ∧
      (p (at80 j 52)).hi=(q (at80 j 46)).hi ∧
      y (at80 j 46)=9 ∧ y (at80 j 47)=1+(p (at80 j 52)).hi ∧
      y (at80 j 48)=3+2*(p (at80 j 52)).hi ∧
      r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
      r (at80 j 46)=(⟨1,(p (at80 j 52)).hi,9-9*(p (at80 j 52)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,1,0⟩ : Port) ∧ (r (at80 j 48)).lo=0 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+3+2*(p (at80 j 52)).hi=
        y (at80 j 49)) ∨
    (y (at80 j 45)=10 ∧ (p (at80 j 52)).hi=1 ∧
      (q (at80 j 46)).hi=0 ∧ (q (at80 j 48)).hi=0 ∧
      y (at80 j 46)=0 ∧ y (at80 j 47)=2 ∧ y (at80 j 48)=5 ∧
      r (at80 j 45)=(⟨1,0,0⟩ : Port) ∧
      r (at80 j 46)=(⟨0,(r (at80 j 46)).hi,(r (at80 j 46)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,1,0⟩ : Port) ∧ (r (at80 j 48)).lo=0 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+5=y (at80 j 49)) ∨
    (y (at80 j 45)=12 ∧ (q (at80 j 46)).hi=0 ∧ (q (at80 j 48)).hi=1 ∧
      y (at80 j 46)=4+(p (at80 j 52)).hi ∧
      y (at80 j 47)=6+(p (at80 j 52)).hi ∧
      y (at80 j 48)=12+2*(p (at80 j 52)).hi ∧
      r (at80 j 45)=(⟨1,(p (at80 j 52)).hi,0⟩ : Port) ∧
      r (at80 j 46)=(⟨0,(r (at80 j 46)).hi,
        4+(p (at80 j 52)).hi+(r (at80 j 46)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (r (at80 j 48)).lo=1 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+2+2*(p (at80 j 52)).hi=
        y (at80 j 49))) := by
  obtain ⟨_,_,_,_,_,_,_,_,eq44,eq45,l46,d46,eq47,l48,d48,_,hy44,_,choice⟩ :=
    b_zero_four_links_right_window B p q r s x y z
      hfirst hsecond hthird hfourth j hB
  have bp50 := (hsecond (at80 j 50)).1.2.1
  have one50 : (p (at80 j 50)).hi=1 := by omega
  have bc := (hsecond (at80 j 52)).1.2.1
  have seam := donor_second_seam B p q x hfirst hsecond
    (fun i => (hthird i).1) j
  have a49 := seam.coefficient49
  change x (at80 j 49)=1+2*(p (at80 j 52)).hi+5*(p (at80 j 50)).hi at a49
  have charge48 : (q (at80 j 48)).delay+(q (at80 j 48)).hi=
      3+2*(p (at80 j 52)).hi := by omega
  have eq44' : q (at80 j 44)=(⟨0,1,3⟩ : Port) := by
    simpa only [h48,Nat.mul_zero,Nat.add_zero] using eq44
  have eq47' : q (at80 j 47)=(⟨0,0,0⟩ : Port) := by
    simpa only [h48] using eq47
  have l48' : (q (at80 j 48)).lo=0 := by simpa only [h48] using l48
  have d46' : (q (at80 j 46)).delay=1+(q (at80 j 46)).hi := by
    simpa only [h48,Nat.mul_zero,Nat.add_zero] using d46
  have hy44' : y (at80 j 44)=13 := by
    simpa only [h48,Nat.mul_zero,Nat.add_zero] using hy44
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
  have f44 := seamLinkAt _ _ _ hthird j (44 : Fin 80) (45 : Fin 80) (by rfl)
  have f45 := seamLinkAt _ _ _ hthird j (45 : Fin 80) (46 : Fin 80) (by rfl)
  have f46 := seamLinkAt _ _ _ hthird j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have f47 := seamLinkAt _ _ _ hthird j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have f48 := seamLinkAt _ _ _ hthird j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase44,eq44',hy44'] at f44
  simp only [phase45,eq45] at f45
  simp only [phase46] at f46
  simp only [phase47,eq47'] at f47
  simp only [phase48] at f48
  exact ⟨one50,local_contacts
    (bc := bc) (lq46 := l46) (dq46 := d46')
    (lq48 := l48') (dq48 := charge48)
    (f44 := f44) (f45 := f45) (f46 := f46) (f47 := f47) (f48 := f48)
    (bh44 := (hfourth (at80 j 44)).1.2.1)
    (bd44 := (hfourth (at80 j 44)).1.2.2.1)
    (bh45 := (hfourth (at80 j 45)).1.2.1)
    (bh46 := (hfourth (at80 j 46)).1.2.1)
    (bh47 := (hfourth (at80 j 47)).1.2.1)
    (bh48 := (hfourth (at80 j 48)).1.2.1)⟩

#print axioms b_zero_low48_four_links_contacts
end Rec0Rotation.CompactDonorBZeroLow48Contact
