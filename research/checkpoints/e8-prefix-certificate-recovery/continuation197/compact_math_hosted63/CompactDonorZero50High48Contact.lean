import CompactDonorZero50TailModes

namespace Rec0Rotation.CompactDonorZero50High48Contact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorZero50TailModes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_contact
    (r47 s47 s48 : Port) (w47 w48 w49 : Nat)
    (h47 : r47=(⟨0,1,0⟩ : Port) ∨ r47=(⟨1,1,0⟩ : Port))
    (g47 : Step 3 r47 w47 w48 s47)
    (g48 : Step 0 (⟨1,1,9⟩ : Port) w48 w49 s48)
    (b47 : s47.hi≤1) (b48 : s48.hi≤1) :
    r47=(⟨1,1,0⟩ : Port) ∧ w47=18 ∧ w48=18 ∧
      s47=(⟨1,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g48
  have x48 : w48=18 := by omega
  rcases h47 with h47 | h47
  · rw [h47] at g47
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g47
    omega
  · rw [h47] at g47
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g47
    have p47 : s47=(⟨1,1,0⟩ : Port) :=
      thirdSeamPortEq s47 1 1 0 (by omega) (by omega) (by omega)
    exact ⟨h47,by omega,x48,p47⟩

theorem b_one_zero50_high48_contact
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (hs : ∀ i : Time, Valid i.val (s i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hhigh : (q (at80 j 48)).hi=1) :
    z (at80 j 47)=14 ∧
    z (at80 j 46)=8+9*(q (at80 j 46)).hi ∧
    z (at80 j 45)=4+4*(q (at80 j 46)).hi ∧
    r (at80 j 45)=(⟨0,(q (at80 j 46)).hi,0⟩ : Port) ∧
    r (at80 j 47)=(⟨1,1,0⟩ : Port) ∧
    (r (at80 j 46)).lo=(q (at80 j 46)).hi ∧
    (r (at80 j 46)).delay+(q (at80 j 46)).hi=8+(r (at80 j 46)).hi ∧
    r (at80 j 48)=(⟨1,1,9⟩ : Port) ∧
    w (at80 j 47)=18 ∧ w (at80 j 48)=18 ∧
    s (at80 j 47)=(⟨1,1,0⟩ : Port) := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  obtain ⟨modes,high48⟩ :=
    b_one_zero50_tail_modes B p q r y z hfirst hsecond hthird hr j hB hzero
  have p48:=high48 hhigh
  have alternatives :
      r (at80 j 47)=(⟨0,1,0⟩ : Port) ∨
      r (at80 j 47)=(⟨1,1,0⟩ : Port) := by
    rcases modes with m | m | m
    · omega
    · exact Or.inl m.2.2.2.2.2.1
    · exact Or.inr m.2.2.2.2.2.1
  have phase47 : ((47 : Fin 80).val%4)=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have phase48 : ((48 : Fin 80).val%4)=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have g47 : Step 3 (r (at80 j 47)) (w (at80 j 47))
      (w (at80 j 48)) (s (at80 j 47)) := by
    simpa only [phase47] using
      (thirdSeamLinkAt r s w hfourth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have g48 : Step 0 (⟨1,1,9⟩ : Port) (w (at80 j 48))
      (w (at80 j 49)) (s (at80 j 48)) := by
    simpa only [phase48,p48] using
      (thirdSeamLinkAt r s w hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  obtain ⟨r47,x47,x48,s47⟩ :=
    local_contact _ _ _ _ _ _ alternatives g47 g48
      (hs (at80 j 47)).2.1 (hs (at80 j 48)).2.1
  rcases modes with m | m | m
  · have hm:=m.1
    omega
  · have lo47 : (r (at80 j 47)).lo=1 := congrArg Port.lo r47
    have zero47 : (r (at80 j 47)).lo=0 :=
      congrArg Port.lo m.2.2.2.2.2.1
    omega
  · rcases m with ⟨_,a47,a46,a45,p45,_,l46,d46⟩
    exact ⟨a47,a46,a45,p45,r47,l46,d46,p48,x47,x48,s47⟩

end Rec0Rotation.CompactDonorZero50High48Contact
