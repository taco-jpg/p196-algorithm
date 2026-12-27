import P196.UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile
import P196.UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement

/-! Thin composition of the two disjoint later Ninth suppliers.
The complete original C0 survivor profile remains intact. NineTail
inputs retain their full mode/profile intersection; the Seven input
retains the independently authored full SelectedSeven profile and
SevenLater intersection. No arithmetic, recurrence or case classification
is reproved here. This module is for a later cohort only. -/
namespace UniformSixRelaxationProbe.Query22C0CompleteSurvivorNinthProfile
open Query22ThirdObservedLapTenthRules Query22C0NineTailSurvivorProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def CompleteSurvivorProfile (A L H : Nat → Nat → Nat) : Prop :=
  C0SurvivorProfile A L H ∧
  (AttachedNineTailProfile A L H ∨
    (Query22C0SevenEleventhRefinement.SelectedSevenEleventhProfile A L ∧
      Query22C0SevenLaterNinthRefinement.SevenLaterIntersection A L H))

/-- Every retained input keeps its full original profile and a full valid
shifted12 Ninth intersection. Boundary remains explicit; no realization,
whole-C0 contradiction or full shifted24 observation is asserted. -/
theorem observed_c0_complete_survivor_ninth_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0) :
    CompleteSurvivorProfile A L H := by
  have original := observed_c0_survivor_ninth_profile r extra values inlets zero
  have retained := original
  rcases original.2 with nine | seven
  · exact ⟨retained,Or.inl nine⟩
  · have later :=
      Query22C0SevenLaterNinthRefinement.observed_c0_seven_later_ninth_refinement
        r extra values inlets zero seven.1 seven.2.1
    exact ⟨retained,Or.inr later⟩

#print axioms UniformSixRelaxationProbe.Query22C0CompleteSurvivorNinthProfile.observed_c0_complete_survivor_ninth_profile
end UniformSixRelaxationProbe.Query22C0CompleteSurvivorNinthProfile
