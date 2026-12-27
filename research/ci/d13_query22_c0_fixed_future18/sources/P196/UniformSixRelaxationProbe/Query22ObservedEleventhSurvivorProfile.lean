import P196.UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded
import P196.UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection

/-! Integrate the existing zero-carry theorem with the complete survivor
profile, then transport it to the actual normalized physical arrays.
All original observed-value and inlet assumptions remain explicit.
No new recurrence, scalar classification or realization is asserted. -/
namespace UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0SurvivorSeamIntersection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def ObservedProfile (A L H : Nat → Nat → Nat) : Prop :=
  L 9 9=0 ∧ SurvivorSeamProfile A L H

/-- The existing observed hypotheses imply the surviving carry and the
complete profile; a separate zero-carry premise is unnecessary. -/
theorem observed_eleventh_survivor_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) : ObservedProfile A L H := by
  have zero := Query22PositiveRightCarryExcluded.observed_right_carry_zero
    r values inlets extra
  exact ⟨zero, observed_c0_survivor_seam_profile r extra values inlets zero⟩

abbrev NormalizedObservedProfile
    (E : Nat → MWEdge) (rotation t c : Nat) : Prop :=
  ObservedProfile
    (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
    (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
    (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d)))

/-- The actual field laws supply both Rules and Boundary under the
explicit twelve-column margin, on precisely the observed arrays. -/
theorem fields_eleventh_survivor_profile {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t c : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+12≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))) :
    NormalizedObservedProfile E rotation t c := by
  have margin : ∀ u, t≤u → u≤t+35 → origin u+11≤c := by
    intro u hu hv
    have bound := ho u hu hv
    omega
  have r := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E h rotation t c ht hc heven margin
  have extra := Query22ShiftedTenthBoundary.fields_eleventh_boundary
    E h rotation t c ht hc heven ho
  exact observed_eleventh_survivor_profile r extra values inlets

/-- The same necessary profile holds for an actual First228 window
when its original normalized Values and Inlets are supplied.
This is a conditional window theorem, not a First228 existence claim. -/
theorem first228_eleventh_survivor_profile
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+12≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation
        (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation
        (Fields.inlet (edge228 Q) (t+i) (c-d)))) :
    NormalizedObservedProfile (edge228 Q) rotation t c := by
  exact fields_eleventh_survivor_profile (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+35)) rotation t c
    (Nat.le_refl _) hc heven ho values inlets

#print axioms UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile.observed_eleventh_survivor_profile
#print axioms UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile.fields_eleventh_survivor_profile
#print axioms UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile.first228_eleventh_survivor_profile
end UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile
