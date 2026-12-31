import CompactDonorThirdSeam4856

namespace Rec0Rotation.CompactDonorZero50TailModes
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorThirdSeam4856
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def TailModes (q46 r45 r46 r47 : Port) (z45 z46 z47 H : Nat) : Prop :=
  (H=0 ∧ z47=10 ∧ z46=4+9*q46.hi ∧ z45=2+4*q46.hi ∧
    r45=(⟨0,q46.hi,0⟩ : Port) ∧ r47=(⟨1,0,0⟩ : Port) ∧
    r46.lo=q46.hi ∧ r46.delay+q46.hi=4+r46.hi) ∨
  (H=1 ∧ z47=9 ∧ z46=3+9*q46.hi ∧ z45=1+5*q46.hi ∧
    r45=(⟨0,1-q46.hi,0⟩ : Port) ∧ r47=(⟨0,1,0⟩ : Port) ∧
    r46.lo=q46.hi ∧ r46.delay+q46.hi=3+r46.hi) ∨
  (H=1 ∧ z47=14 ∧ z46=8+9*q46.hi ∧ z45=4+4*q46.hi ∧
    r45=(⟨0,q46.hi,0⟩ : Port) ∧ r47=(⟨1,1,0⟩ : Port) ∧
    r46.lo=q46.hi ∧ r46.delay+q46.hi=8+r46.hi)

private theorem local_tail
    (q46 r45 r46 r47 : Port) (z45 z46 z47 H : Nat)
    (hl46 : q46.lo=1) (hd46 : q46.delay=5+q46.hi)
    (hH : H≤1)
    (g45 : Step 1 (⟨0,0,0⟩ : Port) z45 z46 r45)
    (g46 : Step 2 q46 z46 z47 r46)
    (g47 : Step 3 (⟨0,1,0⟩ : Port) z47 (9*H) r47)
    (b45 : r45.hi≤1) (b46 : r46.hi≤1) (b47 : r47.hi≤1) :
    TailModes q46 r45 r46 r47 z45 z46 z47 H := by
  have bf:=g46.1.2.1
  have high45 : (z45+r45.hi)/10=0 := g45.2.2.2.2.1
  have high46 : (z46+r46.hi)/10=q46.hi := g46.2.2.2.2.1
  have high47 : (z47+r47.hi)/10=1 := g47.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g45 g46 g47
  have low47_bound : r47.lo≤1 := by omega
  have modes : (H=0 ∧ z47=10) ∨ (H=1 ∧ z47=9) ∨ (H=1 ∧ z47=14) := by
    rcases (show r47.lo=0 ∨ r47.lo=1 by omega) with hlo | hlo <;>
      rcases (show H=0 ∨ H=1 by omega) with hbit | hbit <;> omega
  rcases modes with h | h | h
  · refine Or.inl ?_
    have p45 : r45=(⟨0,q46.hi,0⟩ : Port) :=
      thirdSeamPortEq r45 0 q46.hi 0 (by omega) (by omega) (by omega)
    have p47 : r47=(⟨1,0,0⟩ : Port) :=
      thirdSeamPortEq r47 1 0 0 (by omega) (by omega) (by omega)
    exact ⟨h.1,h.2,by omega,
      (by rcases (show q46.hi=0 ∨ q46.hi=1 by omega) with hf | hf <;> omega),
      p45,p47,by omega,by omega⟩
  · refine Or.inr (Or.inl ?_)
    have p45 : r45=(⟨0,1-q46.hi,0⟩ : Port) :=
      thirdSeamPortEq r45 0 (1-q46.hi) 0 (by omega) (by omega) (by omega)
    have p47 : r47=(⟨0,1,0⟩ : Port) :=
      thirdSeamPortEq r47 0 1 0 (by omega) (by omega) (by omega)
    exact ⟨h.1,h.2,by omega,
      (by rcases (show q46.hi=0 ∨ q46.hi=1 by omega) with hf | hf <;> omega),
      p45,p47,by omega,by omega⟩
  · refine Or.inr (Or.inr ?_)
    have p45 : r45=(⟨0,q46.hi,0⟩ : Port) :=
      thirdSeamPortEq r45 0 q46.hi 0 (by omega) (by omega) (by omega)
    have p47 : r47=(⟨1,1,0⟩ : Port) :=
      thirdSeamPortEq r47 1 1 0 (by omega) (by omega) (by omega)
    exact ⟨h.1,h.2,by omega,
      (by rcases (show q46.hi=0 ∨ q46.hi=1 by omega) with hf | hf <;> omega),
      p45,p47,by omega,by omega⟩

theorem b_one_zero50_tail_modes
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    TailModes (q (at80 j 46)) (r (at80 j 45)) (r (at80 j 46))
      (r (at80 j 47)) (z (at80 j 45)) (z (at80 j 46)) (z (at80 j 47))
      (q (at80 j 48)).hi ∧
    ((q (at80 j 48)).hi=1 → r (at80 j 48)=(⟨1,1,9⟩ : Port)) := by
  have late:=b_one_zero_fifty B p q r y z hfirst hsecond hthird hr j hB hzero
  have i44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [i44] using
      ((patched_third_first_carries B p q r y z hfirst hsecond hthird j).2.2 hB)
  rcases b_one_third_window B p q r y z hfirst hsecond hthird j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q45,ql46,qd46,q47,_⟩
  have phase45 : ((45 : Fin 80).val%4)=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : ((46 : Fin 80).val%4)=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : ((47 : Fin 80).val%4)=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have g45 : Step 1 (⟨0,0,0⟩ : Port) (z (at80 j 45))
      (z (at80 j 46)) (r (at80 j 45)) := by
    simpa only [phase45,q45] using
      (thirdSeamLinkAt q r z hthird j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have g46 : Step 2 (q (at80 j 46)) (z (at80 j 46))
      (z (at80 j 47)) (r (at80 j 46)) := by
    simpa only [phase46] using
      (thirdSeamLinkAt q r z hthird j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have g47 : Step 3 (⟨0,1,0⟩ : Port) (z (at80 j 47))
      (9*(q (at80 j 48)).hi) (r (at80 j 47)) := by
    simpa only [phase47,q47,late.coefficient48] using
      (thirdSeamLinkAt q r z hthird j (47 : Fin 80) (48 : Fin 80) (by rfl))
  refine ⟨local_tail _ _ _ _ _ _ _ _ ql46 qd46
    (hthird (at80 j 48)).1.2.1 g45 g46 g47
    (hr (at80 j 45)).2.1 (hr (at80 j 46)).2.1 (hr (at80 j 47)).2.1,?_⟩
  intro hH
  have lh:=late.thirdLow48
  have dh:=late.thirdDelay48
  have hh:=late.thirdHigh48
  have bh:=(hr (at80 j 48)).2.1
  exact thirdSeamPortEq (r (at80 j 48)) 1 1 9 (by omega) (by omega) (by omega)

end Rec0Rotation.CompactDonorZero50TailModes
