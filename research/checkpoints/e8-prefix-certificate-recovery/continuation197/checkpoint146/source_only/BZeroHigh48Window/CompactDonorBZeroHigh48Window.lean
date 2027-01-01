import CompactDonorBZeroActualWindow
import CompactDonorEscapeSecondBarrier
import Lean.PrivateName

/-! Five necessary actual right contacts on the zero donor branch.
The first-target high carry at48 is one. Both later first-target carries
remain in the complete mode split. Four SAME Links supply every target
bound used below; no independent final-target validity is assumed. -/
namespace Rec0Rotation.CompactDonorBZeroHigh48Window
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBZeroActualWindow
open Rec0Rotation.CompactDonorSecondSeam4952
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "bZeroHigh48Delete" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.delete_linear))
macro "bZeroHigh48Grow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.grow_linear))
macro "bZeroHigh48Odd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.odd_linear))

private theorem local_high48
    (F C : Nat) (hF : F≤1) (hC : C≤1)
    (q46 q48 r44 r45 r46 r47 r48 : Port)
    (y45 y46 y47 y48 y49 : Nat)
    (lq46 : q46.lo=1) (dq46 : q46.delay=5+q46.hi)
    (lq48 : q48.lo=1) (dq48 : q48.delay+q48.hi+1=2*C+5*F)
    (g44 : Step 0 (⟨0,1,5⟩ : Port) 15 y45 r44)
    (g45 : Step 1 (⟨0,1,0⟩ : Port) y45 y46 r45)
    (g46 : Step 2 q46 y46 y47 r46)
    (g47 : Step 3 (⟨0,1,0⟩ : Port) y47 y48 r47)
    (g48 : Step 0 q48 y48 y49 r48)
    (br44 : r44.hi≤1) (dr44 : r44.delay≤9)
    (br45 : r45.hi≤1) (br46 : r46.hi≤1)
    (br47 : r47.hi≤1) (br48 : r48.hi≤1) :
    q46.hi=0 ∧
    r44.lo=1 ∧ r44.delay+r44.hi+5=y45 ∧
    r46.lo=0 ∧ r46.delay=y46+r46.hi ∧
    y47=y46+6 ∧
    r48.lo=q48.hi ∧
    r48.delay+r48.hi+y48=10*q48.hi+y49 ∧
    ((F=0 ∧ C=1 ∧ q48=(⟨1,1,0⟩ : Port) ∧
      y45=11 ∧ y46=3 ∧ y47=9 ∧ y48=9 ∧
      r45=(⟨1,1,0⟩ : Port) ∧ r47=(⟨0,1,0⟩ : Port)) ∨
     (F=0 ∧ C=1 ∧ q48=(⟨1,0,1⟩ : Port) ∧
      y45=12 ∧ y46=4 ∧ y47=10 ∧ y48=0 ∧
      r45=(⟨1,0,0⟩ : Port) ∧ r47=(⟨1,0,0⟩ : Port)) ∨
     (F=1 ∧ C=0 ∧ q48=(⟨1,0,4⟩ : Port) ∧
      y45=12 ∧ y46=5 ∧ y47=11 ∧ y48=3 ∧
      r45=(⟨1,1,0⟩ : Port) ∧ r47=(⟨1,1,0⟩ : Port)) ∨
     (F=1 ∧ C=1 ∧ q48=(⟨1,0,6⟩ : Port) ∧
      y45=13 ∧ y46=6 ∧ y47=12 ∧ y48=5 ∧
      r45=(⟨1,0,0⟩ : Port) ∧ r47=(⟨1,1,0⟩ : Port)) ∨
     (F=0 ∧ C=1 ∧ q48=(⟨1,1,0⟩ : Port) ∧
      y45=14 ∧ y46=8 ∧ y47=14 ∧ y48=9 ∧
      r45=(⟨1,0,0⟩ : Port) ∧ r47=(⟨1,1,0⟩ : Port))) := by
  obtain ⟨_,_,_,_,uy45,lr44,e44,balance44,_,_⟩ :=
    bZeroHigh48Delete 0 _ _ _ _ g44 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,uy46,lr45,d45,e45,ll45,ul45,lh45,uh45⟩ :=
    bZeroHigh48Odd 1 _ _ _ _ g45 (by rfl) (by rfl)
  obtain ⟨_,hq46,_,_,uy47,lr46,d46,e46,balance46,ll46,ul46⟩ :=
    bZeroHigh48Grow 2 _ _ _ _ g46 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,uy48,lr47,d47,e47,ll47,ul47,lh47,uh47⟩ :=
    bZeroHigh48Odd 3 _ _ _ _ g47 (by rfl) (by rfl)
  obtain ⟨_,hq48,dq48Bound,_,uy49,lr48,e48,balance48,lh48,uh48⟩ :=
    bZeroHigh48Delete 0 _ _ _ _ g48 (by rfl) (by rfl)
  clear g44 g45 g46 g47 g48
  change 15+0=10*r44.lo+5 at e44
  change 15+r44.hi+r44.delay=10*1+y45 at balance44
  change 2*y45+0+r45.hi=10*r45.lo+10*1+y46 at e45
  change 10*r45.lo≤y45+0 at ll45
  change y45+0≤10*r45.lo+9 at ul45
  change 10*1≤y45+r45.hi at lh45
  change y45+r45.hi≤10*1+9 at uh45
  change 2*y47+0+r47.hi=10*r47.lo+10*1+y48 at e47
  change 10*r47.lo≤y47+0 at ll47
  change y47+0≤10*r47.lo+9 at ul47
  change 10*1≤y47+r47.hi at lh47
  change y47+r47.hi≤10*1+9 at uh47
  have low44 : r44.lo=1 := by omega
  have charge44 : r44.delay+r44.hi+5=y45 := by omega
  have upper45 : y45≤15 := by omega
  have upper46 : y46≤11 := by omega
  have lower47 : 9≤y47 := by omega
  have zero46 : q46.hi=0 := by omega
  have low46 : r46.lo=0 := by omega
  have range46 : 3≤y46 ∧ y46≤8 := by omega
  have next47 : y47=y46+6 := by omega
  have delay46 : r46.delay=y46+r46.hi := by omega
  have low45 : r45.lo=1 := by omega
  have upper48 : y48≤9 := by omega
  have fbits : F=0 ∨ F=1 := by omega
  have cbits : C=0 ∨ C=1 := by omega
  have same48 : r48.lo=q48.hi := by
    rcases fbits with f0 | f1 <;> rcases cbits with c0 | c1 <;> omega
  refine ⟨zero46,low44,charge44,low46,delay46,next47,same48,by omega,?_⟩
  rcases fbits with f0 | f1
  · have c1 : C=1 := by omega
    by_cases qh0 : q48.hi=0
    · have q48eq : q48=(⟨1,0,1⟩ : Port) :=
        seamPortEq _ 1 0 1 lq48 qh0 (by omega)
      exact Or.inr (Or.inl ⟨f0,c1,q48eq,by omega,by omega,by omega,by omega,
        seamPortEq _ 1 0 0 low45 (by omega) d45,
        seamPortEq _ 1 0 0 (by omega) (by omega) d47⟩)
    · have qh1 : q48.hi=1 := by omega
      have q48eq : q48=(⟨1,1,0⟩ : Port) :=
        seamPortEq _ 1 1 0 lq48 qh1 (by omega)
      have modes : y46=3 ∨ y46=8 := by omega
      rcases modes with a3 | a8
      · exact Or.inl ⟨f0,c1,q48eq,by omega,a3,by omega,by omega,
          seamPortEq _ 1 1 0 low45 (by omega) d45,
          seamPortEq _ 0 1 0 (by omega) (by omega) d47⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨f0,c1,q48eq,by omega,a8,by omega,by omega,
            seamPortEq _ 1 0 0 low45 (by omega) d45,
            seamPortEq _ 1 1 0 (by omega) (by omega) d47⟩)))
  · have qh0 : q48.hi=0 := by omega
    rcases cbits with c0 | c1
    · have q48eq : q48=(⟨1,0,4⟩ : Port) :=
        seamPortEq _ 1 0 4 lq48 qh0 (by omega)
      exact Or.inr (Or.inr (Or.inl
        ⟨f1,c0,q48eq,by omega,by omega,by omega,by omega,
          seamPortEq _ 1 1 0 low45 (by omega) d45,
          seamPortEq _ 1 1 0 (by omega) (by omega) d47⟩))
    · have q48eq : q48=(⟨1,0,6⟩ : Port) :=
        seamPortEq _ 1 0 6 lq48 qh0 (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨f1,c1,q48eq,by omega,by omega,by omega,by omega,
          seamPortEq _ 1 0 0 low45 (by omega) d45,
          seamPortEq _ 1 1 0 (by omega) (by omega) d47⟩)))

/-- Complete necessary mode split for the actual zero branch with high48.
All targets and coefficients are those of the four supplied Links. -/
theorem b_zero_high48_third_window
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=1) :
    (q (at80 j 46)).hi=0 ∧
    (r (at80 j 44)).lo=1 ∧ (r (at80 j 44)).delay+(r (at80 j 44)).hi+5=y (at80 j 45) ∧
    (r (at80 j 46)).lo=0 ∧ (r (at80 j 46)).delay=y (at80 j 46)+(r (at80 j 46)).hi ∧
    y (at80 j 47)=y (at80 j 46)+6 ∧
    (r (at80 j 48)).lo=(q (at80 j 48)).hi ∧
    (r (at80 j 48)).delay+(r (at80 j 48)).hi+y (at80 j 48)=10*(q (at80 j 48)).hi+y (at80 j 49) ∧
    (((p (at80 j 50)).hi=0 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,1,0⟩ : Port) ∧
      y (at80 j 45)=11 ∧ y (at80 j 46)=3 ∧ y (at80 j 47)=9 ∧ y (at80 j 48)=9 ∧
      (r (at80 j 45))=(⟨1,1,0⟩ : Port) ∧ (r (at80 j 47))=(⟨0,1,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=0 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,0,1⟩ : Port) ∧
      y (at80 j 45)=12 ∧ y (at80 j 46)=4 ∧ y (at80 j 47)=10 ∧ y (at80 j 48)=0 ∧
      (r (at80 j 45))=(⟨1,0,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,0,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=1 ∧ (p (at80 j 52)).hi=0 ∧ (q (at80 j 48))=(⟨1,0,4⟩ : Port) ∧
      y (at80 j 45)=12 ∧ y (at80 j 46)=5 ∧ y (at80 j 47)=11 ∧ y (at80 j 48)=3 ∧
      (r (at80 j 45))=(⟨1,1,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,1,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=1 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,0,6⟩ : Port) ∧
      y (at80 j 45)=13 ∧ y (at80 j 46)=6 ∧ y (at80 j 47)=12 ∧ y (at80 j 48)=5 ∧
      (r (at80 j 45))=(⟨1,0,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,1,0⟩ : Port)) ∨
     ((p (at80 j 50)).hi=0 ∧ (p (at80 j 52)).hi=1 ∧ (q (at80 j 48))=(⟨1,1,0⟩ : Port) ∧
      y (at80 j 45)=14 ∧ y (at80 j 46)=8 ∧ y (at80 j 47)=14 ∧ y (at80 j 48)=9 ∧
      (r (at80 j 45))=(⟨1,0,0⟩ : Port) ∧ (r (at80 j 47))=(⟨1,1,0⟩ : Port))) := by
  obtain ⟨_,_,_,_,_,_,_,_,eq44,eq45,lq46,dq46,eq47,lq48,dq48,_,hy44,_,_⟩ :=
    b_zero_four_links_right_window B p q r s x y z
      hfirst hsecond hthird hfourth j hB
  have eq44' : q (at80 j 44)=(⟨0,1,5⟩ : Port) := by
    simpa only [h48] using eq44
  have eq47' : q (at80 j 47)=(⟨0,1,0⟩ : Port) := by
    simpa only [h48] using eq47
  have lq48' : (q (at80 j 48)).lo=1 := by
    simpa only [h48] using lq48
  have dq46' : (q (at80 j 46)).delay=5+(q (at80 j 46)).hi := by
    simpa only [h48] using dq46
  have hy44' : y (at80 j 44)=15 := by
    simpa only [h48] using hy44
  have seam := donor_second_seam B p q x hfirst hsecond
    (fun i => (hthird i).1) j
  have coef49 := seam.coefficient49
  have charge48 : (q (at80 j 48)).delay+(q (at80 j 48)).hi+1=
      2*(p (at80 j 52)).hi+5*(p (at80 j 50)).hi := by
    rw [h48,coef49] at dq48
    omega
  have phase44 : (44 : Fin 80).val%4=0 := by change (44 : Nat)%4=0; decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by change (45 : Nat)%4=1; decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by change (46 : Nat)%4=2; decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by change (47 : Nat)%4=3; decide +kernel
  have phase48 : (48 : Fin 80).val%4=0 := by change (48 : Nat)%4=0; decide +kernel
  have g44 := seamLinkAt _ _ _ hthird j (44 : Fin 80) (45 : Fin 80) (by rfl)
  have g45 := seamLinkAt _ _ _ hthird j (45 : Fin 80) (46 : Fin 80) (by rfl)
  have g46 := seamLinkAt _ _ _ hthird j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have g47 := seamLinkAt _ _ _ hthird j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have g48 := seamLinkAt _ _ _ hthird j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase44,eq44',hy44'] at g44
  simp only [phase45,eq45] at g45
  simp only [phase46] at g46
  simp only [phase47,eq47'] at g47
  simp only [phase48] at g48
  exact local_high48
    (hF := (hsecond (at80 j 50)).1.2.1)
    (hC := (hsecond (at80 j 52)).1.2.1)
    (lq46 := lq46) (dq46 := dq46') (lq48 := lq48') (dq48 := charge48)
    (g44 := g44) (g45 := g45) (g46 := g46) (g47 := g47) (g48 := g48)
    (br44 := (hfourth (at80 j 44)).1.2.1)
    (dr44 := (hfourth (at80 j 44)).1.2.2.1)
    (br45 := (hfourth (at80 j 45)).1.2.1)
    (br46 := (hfourth (at80 j 46)).1.2.1)
    (br47 := (hfourth (at80 j 47)).1.2.1)
    (br48 := (hfourth (at80 j 48)).1.2.1)

#print axioms b_zero_high48_third_window
end Rec0Rotation.CompactDonorBZeroHigh48Window
