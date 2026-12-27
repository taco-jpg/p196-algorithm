import P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift
import P196.UniformSixRelaxationProbe.Query22C0LaterBoundaryCore

/-! Explicit-Boundary composition of the existing C0 classifications.
The same arrays retain five input-correlated profiles. The zero input uses
the existing full ZeroPairEleventh profile; no scalar or recurrence is
reproved here. The middle-pair depth-eleven correlations are retained.
No surviving alternative is asserted realizable. -/
namespace UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
open Query22C0MiddlePairContinuation
open Query22C0MiddlePairEleventhLift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The five necessary input pairs under the explicit additional Boundary. -/
def FiveInputCases (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=2 ∧ L 9 10=0) ∨
  (A 9 10=4 ∧ L 9 10=0) ∨
  (A 9 10=6 ∧ L 9 10=1) ∨
  (A 9 10=7 ∧ L 9 10=1) ∨
  (A 9 10=8 ∧ L 9 10=1)

/-- Inputs remain correlated with their complete original output profiles.
The middle two cases also retain their exact earlier depth-eleven lifts.
Both EightProfile arms and the free L(14,9) in ThreeProfile remain present. -/
def FiveInputProfile (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=2 ∧ L 9 10=0 ∧ SixProfile A L ∧ TwoLiftProfile A L) ∨
  (A 9 10=4 ∧ L 9 10=0 ∧ EightProfile A L ∧ FourLiftCases A L) ∨
  (A 9 10=6 ∧ L 9 10=1 ∧ SixProfile A L) ∨
  (A 9 10=7 ∧ L 9 10=1 ∧ ThreeProfile A L) ∨
  (A 9 10=8 ∧ L 9 10=1 ∧ EightProfile A L)

/-- The compact input projection forgets no surviving input case. -/
theorem five_input_cases {A L : Nat → Nat → Nat}
    (p : FiveInputProfile A L) : FiveInputCases A L := by
  rcases p with h | h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩)))

/-- Compose the existing same-array C0 APIs. The additional Boundary is
explicit and is used only through the existing zero and middle lift APIs.
The later exclusions use the valid shifted12 profiles on these arrays. -/
theorem c0_five_input_profile_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (restriction : Query22RightCarryZeroSeamRestriction.Profile A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (boundary : Query22NinthDepthBoundaryProfile.RowFourNinth
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)) :
    FiveInputProfile A L := by
  have partition :
      (A 9 10=0 ∧ L 9 10=1) ∨ MiddlePairCases A L ∨ HighPairCases A L := by
    rcases restriction.2.2.2.2 with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  rcases partition with zero | middle_selected | high_selected
  · have zero_profile :=
      Query22C0ZeroPairEleventhProfile.c0_zero_pair_eleventh_profile_core
        r extra c0 restriction left zero.1 zero.2
    exact False.elim
      (Query22C0LaterBoundaryExclusion.nine_tenth_tail_excluded
        r left boundary zero_profile.fourteenth_ninth
        zero_profile.fourteenth_ninth_low zero_profile.fourteenth_tenth)
  · have middle := c0_middle_pair_continuation_core
      r c0 restriction left middle_selected
    have lifted := c0_middle_pair_eleventh_core r extra c0 middle
    rcases lifted with two | four
    · exact Or.inl two
    · exact Or.inr (Or.inl four)
  · have high := c0_high_pair_continuation_core
      r c0 restriction left high_selected
    rcases high with five | six | seven | eight
    · exact False.elim
        (Query22C0LaterBoundaryExclusion.five_profile_excluded
          r left boundary five.2.2)
    · exact Or.inr (Or.inr (Or.inl six))
    · have retained : ThreeProfile A L :=
        Query22C0LaterBoundaryExclusion.seven_profile_second
          r left boundary seven.2.2
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨seven.1,seven.2.1,retained⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr eight)))

/-- Current and shifted12 observations supply the profiles on the same
arrays. The additional Boundary remains a public premise; no shift24
observation or temporal periodicity is assumed. -/
theorem observed_c0_five_input_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0) :
    FiveInputProfile A L := by
  have c0 := Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
    r values inlets zero
  have restriction :=
    Query22RightCarryZeroSeamRestriction.observed_right_carry_zero_seam_restriction
      r values inlets zero
  have left := Query22LeftBoundaryRigidity.left_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted.base values.2 inlets.2
  have boundary := (Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted values.2 inlets.2).1
  exact c0_five_input_profile_core r extra c0 restriction left boundary

#print axioms UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile.five_input_cases
#print axioms UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile.c0_five_input_profile_core
#print axioms UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile.observed_c0_five_input_profile
end UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile
