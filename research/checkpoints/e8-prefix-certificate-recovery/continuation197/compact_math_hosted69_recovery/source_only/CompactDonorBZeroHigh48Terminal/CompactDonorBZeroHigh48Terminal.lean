import CompactDonorBZeroHigh48Seven
import CompactGrowingZeroPair
import Lean.PrivateName

/-! The high-Q48 producer already gives a growing-zero pair in the
actual fourth target. A remaining SAME Joined tail supplies its validity
and is excluded by the existing generic pair theorem, including an empty
tail. The later fifth, sixth and seventh Links are not premises here. -/
namespace Rec0Rotation.CompactDonorBZeroHigh48Terminal
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorBZeroHigh48Window
open Rec0Rotation.CompactDonorBZeroHigh48Seven
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactGrowingZeroPair
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "bZeroCapThird48" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBZeroHigh48Seven
    `Rec0Rotation.CompactDonorBZeroHigh48Seven.local_third48))

private theorem actual_fourth_pair
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (hs : ∀ i : Time, Valid i.val (s i))
    (j : Epoch) (hB : B j=0) (hP48 : (p (at80 j 48)).hi=1)
    (hQ48 : (q (at80 j 48)).hi=1) :
    s (at80 j 46)=(⟨0,1,0⟩ : Port) ∧
      s (at80 j 47)=(⟨1,1,0⟩ : Port) := by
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
  obtain ⟨r48,y49⟩ := bZeroCapThird48 _ _ third48
    (hfourth (at80 j 48)).1.2.1 (hfourth (at80 j 48)).1.2.2.1 lower49
  rw [y49] at third49
  have r49 := bZeroSevenOddNine _ _ third49 (hfourth (at80 j 49)).1.2.1
  have fourth47 := seamLinkAt _ _ _ hfourth j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have fourth48 := seamLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase47] at fourth47
  simp only [phase48,r48] at fourth48
  obtain ⟨r47,z47,z48,s47⟩ :=
    bZeroSevenContact _ _ _ _ _ _ r47cases fourth47 fourth48
      (hs (at80 j 47)).2.1 (hs (at80 j 48)).2.1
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
      (hs (at80 j 46)).2.1 fourth46
  exact ⟨s46,s47⟩

/-- Four actual Links and the remaining SAME finite tail already exclude
the high second-target48 alternatives of the B0/high-first-target48 arm. -/
theorem b_zero_high48_high_second48_no_terminal_cap
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (j : Epoch) (hB : B j=0) (hP48 : (p (at80 j 48)).hi=1)
    (hQ48 : (q (at80 j 48)).hi=1)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs s (fun i => portFamily i.val (E i)) := by
  intro htail
  have hs : ∀ i : Time, Valid i.val (s i) :=
    fun i => (joined_rows_physical E cs s htail i).1
  obtain ⟨s46,s47⟩ := actual_fourth_pair B p q r s x y z
    hfirst hsecond hthird hfourth hs j hB hP48 hQ48
  have hj := j.isLt
  have phase46 : (at80 j (46 : Fin 80)).val%4=2 := by
    dsimp only [at80]
    omega
  have next46 : tick (at80 j (46 : Fin 80))=at80 j (47 : Fin 80) := by
    apply Fin.ext
    dsimp only [tick,at80]
    omega
  have pair : GrowingZeroPair s (at80 j 46) :=
    ⟨s46,by simpa only [next46] using s47⟩
  exact growing_zero_pair_no_terminal_cap E cs s (at80 j 46)
    phase46 pair htail

#print axioms b_zero_high48_high_second48_no_terminal_cap
end Rec0Rotation.CompactDonorBZeroHigh48Terminal
