import CompactDonorZero50TailModes

namespace Rec0Rotation.CompactDonorZero50Low48Contact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorZero50TailModes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def LowContact (r48 s47 s48 : Port) (w47 w48 : Nat) : Prop :=
  (r48=(⟨0,0,9⟩ : Port) ∧ w48=9 ∧ s48.hi=0 ∧
    ((w47=4 ∧ s47=(⟨0,0,0⟩ : Port)) ∨
     (w47=9 ∧ s47=(⟨1,0,0⟩ : Port)))) ∨
  (r48=(⟨0,1,8⟩ : Port) ∧ w48=18 ∧ w47=8 ∧
    s47=(⟨0,1,0⟩ : Port))

private theorem local_contact
    (r48 s47 s48 : Port) (w47 w48 w49 : Nat)
    (hl : r48.lo=0) (hd : r48.delay+r48.hi=9) (bh : r48.hi≤1)
    (g47 : Step 3 (⟨1,0,0⟩ : Port) w47 w48 s47)
    (g48 : Step 0 r48 w48 w49 s48)
    (b47 : s47.hi≤1) (b48 : s48.hi≤1) :
    LowContact r48 s47 s48 w47 w48 := by
  have bits : r48.hi=0 ∨ r48.hi=1 := by omega
  rcases bits with h | h
  · have pr : r48=(⟨0,0,9⟩ : Port) :=
      thirdSeamPortEq r48 0 0 9 hl h (by omega)
    rw [pr] at g48
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g47 g48
    refine Or.inl ⟨pr,by omega,by omega,?_⟩
    have choices : w47=4 ∨ w47=9 := by omega
    rcases choices with hw | hw
    · exact Or.inl ⟨hw,thirdSeamPortEq s47 0 0 0
        (by omega) (by omega) (by omega)⟩
    · exact Or.inr ⟨hw,thirdSeamPortEq s47 1 0 0
        (by omega) (by omega) (by omega)⟩
  · have pr : r48=(⟨0,1,8⟩ : Port) :=
      thirdSeamPortEq r48 0 1 8 hl h (by omega)
    rw [pr] at g48
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g47 g48
    exact Or.inr ⟨pr,by omega,by omega,
      thirdSeamPortEq s47 0 1 0 (by omega) (by omega) (by omega)⟩

theorem b_one_zero50_low48_contact
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (hs : ∀ i : Time, Valid i.val (s i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hlow : (q (at80 j 48)).hi=0) :
    z (at80 j 47)=10 ∧
    z (at80 j 46)=4+9*(q (at80 j 46)).hi ∧
    z (at80 j 45)=2+4*(q (at80 j 46)).hi ∧
    r (at80 j 45)=(⟨0,(q (at80 j 46)).hi,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j 46)).lo=(q (at80 j 46)).hi ∧
    (r (at80 j 46)).delay+(q (at80 j 46)).hi=4+(r (at80 j 46)).hi ∧
    LowContact (r (at80 j 48)) (s (at80 j 47)) (s (at80 j 48))
      (w (at80 j 47)) (w (at80 j 48)) := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  obtain ⟨modes,_⟩ :=
    b_one_zero50_tail_modes B p q r y z hfirst hsecond hthird hr j hB hzero
  have late:=b_one_zero_fifty B p q r y z hfirst hsecond hthird hr j hB hzero
  have lo48 : (r (at80 j 48)).lo=0 := by
    have h:=late.thirdLow48
    omega
  have delay48 : (r (at80 j 48)).delay+(r (at80 j 48)).hi=9 := by
    have h:=late.thirdDelay48
    omega
  rcases modes with m | m | m
  · rcases m with ⟨_,a47,a46,a45,p45,p47,l46,d46⟩
    have phase47 : ((47 : Fin 80).val%4)=3 := by
      change (47 : Nat)%4=3
      decide +kernel
    have phase48 : ((48 : Fin 80).val%4)=0 := by
      change (48 : Nat)%4=0
      decide +kernel
    have g47 : Step 3 (⟨1,0,0⟩ : Port) (w (at80 j 47))
        (w (at80 j 48)) (s (at80 j 47)) := by
      simpa only [phase47,p47] using
        (thirdSeamLinkAt r s w hfourth j (47 : Fin 80) (48 : Fin 80) (by rfl))
    have g48 : Step 0 (r (at80 j 48)) (w (at80 j 48))
        (w (at80 j 49)) (s (at80 j 48)) := by
      simpa only [phase48] using
        (thirdSeamLinkAt r s w hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
    exact ⟨a47,a46,a45,p45,p47,l46,d46,
      local_contact _ _ _ _ _ _ lo48 delay48 (hr (at80 j 48)).2.1
        g47 g48 (hs (at80 j 47)).2.1 (hs (at80 j 48)).2.1⟩
  · have h:=m.1
    omega
  · have h:=m.1
    omega

end Rec0Rotation.CompactDonorZero50Low48Contact
