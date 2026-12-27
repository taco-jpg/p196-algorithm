import P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection

/-! Retained-profile refinement of the actual low later mode on the SAME
NineTail arrays. The existing LowModeLayer and tail step imply the stronger
row14 lower bound when L(18,7)=1. Existing coefficient and seam alternatives
are only filtered by that bound; no recurrence or scalar classification is
reproved. All original profiles and full seam correlations remain attached.
The surviving alternatives are necessary only, not realization claims. -/
namespace UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0LowModeNextLayer Query22C0NineTailModeIntersection
open Query22C0SurvivorSeamIntersection Query22C0OneOneSeamProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- Only the M=12 alternative is removed from the existing four tuples.
Every port of each remaining correlated tuple is unchanged. -/
def LowOneOneCorrelations (A L H : Nat → Nat → Nat) : Prop :=
  CorrelatedTuple A L H 16 9 0 9 5 ∨
  CorrelatedTuple A L H 14 14 1 9 5 ∨
  CorrelatedTuple A L H 15 15 1 11 7

private theorem actual_low_layer {A L H : Nat → Nat → Nat}
    (profile : BothModeNinthProfile A L H) (zero : L 12 10=0) :
    LowModeLayer A L H := by
  rcases profile.layers with low | high
  · exact low
  · exact False.elim ((by decide : (0 : Nat)≠1) (zero.symm.trans high.inlet12))

private theorem doubled_seven (s e m : Nat)
    (lower : 7≤s) (step : m=2*s+e) : 14≤m := by
  omega

private theorem one_zero_above_thirteen (m : Nat)
    (lower : 14≤m) (choices : m=12 ∨ m=13 ∨ m=17) : m=17 := by
  rcases choices with twelve | thirteen | seventeen
  · omega
  · omega
  · exact seventeen

private theorem one_one_above_thirteen {A L H : Nat → Nat → Nat}
    (lower : 14≤A 14 11) (correlated : OneOneCorrelations A L H) :
    LowOneOneCorrelations A L H := by
  rcases correlated with twelve | sixteen | fourteen | fifteen
  · have coefficient : A 14 11=12 := twelve.1
    omega
  · exact Or.inl sixteen
  · exact Or.inr (Or.inl fourteen)
  · exact Or.inr (Or.inr fifteen)

/-- Preserve the complete supplied NineTail attachment, full shifted seam,
and complete low-mode layer, together with both explicit actual mode bits. -/
structure NineTailLowOneProfile (A L H : Nat → Nat → Nat) : Prop where
  original : NineTailSeamAttachment A L H
  seam : ShiftedBoundarySeam A L H
  layer : LowModeLayer A L H
  inlet12 : L 12 10=0
  first_bit : L 18 7=1
  coefficient12 : A 12 11=7
  lower13 : 7≤A 13 11
  lower14 : 14≤A 14 11
  one_zero : L 18 8=0 → A 14 11=17
  one_one : L 18 8=1 → LowOneOneCorrelations A L H

/-- Reuse the retained layer and exact existing seam projections. No new
Rules, observation, Boundary, periodicity or realizability assumption is
needed beyond the already supplied profiles and the two actual bits. -/
theorem nine_tail_low_one_profile {A L H : Nat → Nat → Nat}
    (original : NineTailSeamAttachment A L H)
    (full : ShiftedBoundarySeam A L H)
    (zero : L 12 10=0) (one : L 18 7=1) :
    NineTailLowOneProfile A L H := by
  have layer := actual_low_layer original.original.later zero
  have coefficient12 : A 12 11=7 := by
    simpa only [one] using layer.coefficient12
  have lower13 : 7≤A 13 11 := by
    simpa only [one] using layer.lower13
  have lower14 : 14≤A 14 11 :=
    doubled_seven (A 13 11) (L 13 11) (A 14 11) lower13
      original.original.later.intersection.ports.step13
  exact {
    original := original
    seam := full
    layer := layer
    inlet12 := zero
    first_bit := one
    coefficient12 := coefficient12
    lower13 := lower13
    lower14 := lower14
    one_zero := fun second => one_zero_above_thirteen (A 14 11) lower14
      (original.one_zero_coefficient one second)
    one_one := fun second => one_one_above_thirteen lower14
      (nine_tail_one_one_correlations
        original.original.later.intersection full one second) }

/-- The whole earlier one-one profile, including the original survivor,
all seam branches and the conditional q-not16 result, remains available.
The new refinement applies only under the explicit actual low/one bits. -/
structure RetainedLowModeProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedOneOneProfile A L H
  low_one : L 12 10=0 → L 18 7=1 → NineTailLowOneProfile A L H

theorem retained_low_mode_profile {A L H : Nat → Nat → Nat}
    (original : RetainedOneOneProfile A L H) :
    RetainedLowModeProfile A L H := by
  refine { original := original, low_one := ?_ }
  intro zero one
  rcases original.original.branches with nine | seven
  · exact nine_tail_low_one_profile nine original.original.seam zero one
  · have first_zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
    exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans first_zero))

/-- The complete existing observed profile, including its derived C0 bit,
is retained. The low-mode conclusion stays conditional on its actual bits. -/
theorem observed_low_mode_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedLowModeProfile A L H := by
  obtain ⟨observed,original⟩ := observed_one_one_profile r extra values inlets
  exact ⟨observed,retained_low_mode_profile original⟩

#print axioms UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement.nine_tail_low_one_profile
#print axioms UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement.retained_low_mode_profile
#print axioms UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement.observed_low_mode_profile
end UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement
