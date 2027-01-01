import CompactDonorBZeroHigh48Window
import CompactDonorZero50High48Seventh
import Lean.PrivateName

/-! The actual high second-target48 modes of the B0/high first-target48
window are incompatible with seven SAME Links. Only generic private
contracts of the accepted high48 modules are reused; their B1 wrappers
are not invoked. No terminal target or independent final validity is added. -/
namespace Rec0Rotation.CompactDonorBZeroHigh48Seven
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorBZeroHigh48Window
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "bZeroSevenContact" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorZero50High48Contact
    `Rec0Rotation.CompactDonorZero50High48Contact.local_contact))
macro "bZeroSevenFourth46" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorZero50High48Sixth
    `Rec0Rotation.CompactDonorZero50High48Sixth.local_fourth46))
macro "bZeroSevenFifth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorZero50High48Sixth
    `Rec0Rotation.CompactDonorZero50High48Sixth.local_fifth))
macro "bZeroSevenOddNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorZero50High48Seventh
    `Rec0Rotation.CompactDonorZero50High48Seventh.local_odd_nine))
macro "bZeroSevenGrowNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorZero50High48Seventh
    `Rec0Rotation.CompactDonorZero50High48Seventh.local_grow_nine))
macro "bZeroSevenInputLower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorZero50High48Seventh
    `Rec0Rotation.CompactDonorZero50High48Seventh.local_input_lower))
macro "bZeroSevenNonbinary" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorZero50High48Seventh
    `Rec0Rotation.CompactDonorZero50High48Seventh.local_nonbinary_high))

private theorem local_third48
    (r48 : Port) (y49 : Nat)
    (h : Step 0 (⟨1,1,0⟩ : Port) 9 y49 r48)
    (bh : r48.hi≤1) (bd : r48.delay≤9) (lower : 9≤y49) :
    r48=(⟨1,1,9⟩ : Port) ∧ y49=9 := by
  obtain ⟨_,_,_,_,_,_,e,balance,lh,_⟩ :=
    bZeroHigh48Delete 0 _ _ _ _ h (by rfl) (by rfl)
  clear h
  change 9+1=10*r48.lo+0 at e
  change 9+r48.hi+r48.delay=10*1+y49 at balance
  change 10*1≤9+r48.hi at lh
  exact ⟨seamPortEq _ 1 1 9 (by omega) (by omega) (by omega),by omega⟩

private theorem high_second48_nonbinary
    (B : Branches) (p q r s t u : Profile) (x y z a b : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t) (hsixth : Link t b u)
    (j : Epoch) (hB : B j=0) (hP48 : (p (at80 j 48)).hi=1)
    (hQ48 : (q (at80 j 48)).hi=1) :
    2≤(u (at80 j 47)).hi := by
  obtain ⟨_,_,_,rl46,rd46,_,_,_,modes⟩ :=
    b_zero_high48_third_window B p q r s x y z
      hfirst hsecond hthird hfourth j hB hP48
  have selected :
      (p (at80 j 50)).hi=0 ∧ q (at80 j 48)=(⟨1,1,0⟩ : Port) ∧
      y (at80 j 48)=9 ∧
      ((y (at80 j 46)=3 ∧ r (at80 j 47)=(⟨0,1,0⟩ : Port)) ∨
       (y (at80 j 46)=8 ∧ r (at80 j 47)=(⟨1,1,0⟩ : Port))) := by
    rcases modes with m | m | m | m | m
    · rcases m with ⟨f0,_,q48,_,y46,_,y48,_,r47⟩
      exact ⟨f0,q48,y48,Or.inl ⟨y46,r47⟩⟩
    · have low := congrArg Port.hi m.2.2.1
      change (q (at80 j 48)).hi=0 at low
      omega
    · have low := congrArg Port.hi m.2.2.1
      change (q (at80 j 48)).hi=0 at low
      omega
    · have low := congrArg Port.hi m.2.2.1
      change (q (at80 j 48)).hi=0 at low
      omega
    · rcases m with ⟨f0,_,q48,_,y46,_,y48,_,r47⟩
      exact ⟨f0,q48,y48,Or.inr ⟨y46,r47⟩⟩
  obtain ⟨zero50,q48,y48,alternatives⟩ := selected
  have r47cases : r (at80 j 47)=(⟨0,1,0⟩ : Port) ∨
      r (at80 j 47)=(⟨1,1,0⟩ : Port) := by
    rcases alternatives with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have seam := donor_second_seam B p q x hfirst hsecond
    (fun i => (hthird i).1) j
  have q49 : q (at80 j 49)=(⟨0,1,0⟩ : Port) := by
    simpa only [zero50] using seam.target49
  have phase46 : (46 : Fin 80).val%4=2 := by change (46 : Nat)%4=2; decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by change (47 : Nat)%4=3; decide +kernel
  have phase48 : (48 : Fin 80).val%4=0 := by change (48 : Nat)%4=0; decide +kernel
  have phase49 : (49 : Fin 80).val%4=1 := by change (49 : Nat)%4=1; decide +kernel
  have third48 := seamLinkAt _ _ _ hthird j (48 : Fin 80) (49 : Fin 80) (by rfl)
  have third49 := seamLinkAt _ _ _ hthird j (49 : Fin 80) (50 : Fin 80) (by rfl)
  simp only [phase48,q48,y48] at third48
  simp only [phase49,q49] at third49
  have lower49 := bZeroSevenInputLower _ _ _ third49
    (hfourth (at80 j 49)).1.2.1
  obtain ⟨r48,y49⟩ := local_third48 _ _ third48
    (hfourth (at80 j 48)).1.2.1 (hfourth (at80 j 48)).1.2.2.1 lower49
  rw [y49] at third49
  have r49 := bZeroSevenOddNine _ _ third49 (hfourth (at80 j 49)).1.2.1
  have fourth47 := seamLinkAt _ _ _ hfourth j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have fourth48 := seamLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase47] at fourth47
  simp only [phase48,r48] at fourth48
  obtain ⟨r47,z47,z48,s47⟩ :=
    bZeroSevenContact _ _ _ _ _ _ r47cases fourth47 fourth48
      (hfifth (at80 j 47)).1.2.1 (hfifth (at80 j 48)).1.2.1
  have y46 : y (at80 j 46)=8 := by
    rcases alternatives with low | high
    · have h0 := congrArg Port.lo low.2
      have h1 := congrArg Port.lo r47
      change (r (at80 j 47)).lo=0 at h0
      change (r (at80 j 47)).lo=1 at h1
      omega
    · exact high.1
  rw [y46] at rd46
  have fourth46 := seamLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl)
  simp only [phase46,z47] at fourth46
  obtain ⟨_,_,_,s46⟩ :=
    bZeroSevenFourth46 _ _ 0 _ rl46
      (by simpa only [Nat.add_zero] using rd46)
      (hfifth (at80 j 46)).1.2.1 fourth46
  rw [z48] at fourth48
  have fifth46 := seamLinkAt _ _ _ hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have fifth47 := seamLinkAt _ _ _ hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have fifth48 := seamLinkAt _ _ _ hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase46,s46] at fifth46
  simp only [phase47,s47] at fifth47
  simp only [phase48] at fifth48
  obtain ⟨_,z49,a47,_,t47,tl48,a49⟩ :=
    bZeroSevenFifth _ _ _ _ _ _ _ _ _ fourth48 fifth46 fifth47 fifth48
      (hsixth (at80 j 47)).1.2.1 (hsixth (at80 j 48)).1.2.1
  have fourth49 := seamLinkAt _ _ _ hfourth j (49 : Fin 80) (50 : Fin 80) (by rfl)
  simp only [phase49,r49,z49] at fourth49
  have s49 := bZeroSevenOddNine _ _ fourth49 (hfifth (at80 j 49)).1.2.1
  rw [a47] at fifth46
  have t46 := bZeroSevenGrowNine _ _ fifth46 (hsixth (at80 j 46)).1.2.1
  have fifth49 := seamLinkAt _ _ _ hfifth j (49 : Fin 80) (50 : Fin 80) (by rfl)
  simp only [phase49,s49] at fifth49
  have lowerA49 := bZeroSevenInputLower _ _ _ fifth49 (hsixth (at80 j 49)).1.2.1
  have td48 : 8≤(t (at80 j 48)).delay := by
    have th48 := (hsixth (at80 j 48)).1.2.1
    omega
  have sixth46 := seamLinkAt _ _ _ hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have sixth47 := seamLinkAt _ _ _ hsixth j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have sixth48 := seamLinkAt _ _ _ hsixth j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase46,t46] at sixth46
  simp only [phase47,t47] at sixth47
  simp only [phase48] at sixth48
  exact bZeroSevenNonbinary _ _ _ _ _ _ _ _ tl48 td48 sixth46 sixth47 sixth48

/-- Seven actual Links exclude the high second-target48 alternatives.
The final supplied Link supplies the high bound on its own source u. -/
theorem b_zero_seven_links_high48_low_second48
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=0) (hP48 : (p (at80 j 48)).hi=1) :
    (q (at80 j 48)).hi=0 := by
  by_cases low : (q (at80 j 48)).hi=0
  · exact low
  · have bound := (hthird (at80 j 48)).1.2.1
    have high : (q (at80 j 48)).hi=1 := by omega
    have nonbinary := high_second48_nonbinary B p q r s t u x y z a b
      hfirst hsecond hthird hfourth hfifth hsixth j hB hP48 high
    have actual := (hseventh (at80 j 47)).1.2.1
    omega

#print axioms b_zero_seven_links_high48_low_second48
end Rec0Rotation.CompactDonorBZeroHigh48Seven
