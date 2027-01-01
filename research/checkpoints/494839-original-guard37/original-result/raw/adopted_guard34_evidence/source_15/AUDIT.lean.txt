import P196.CarrySwitchOriginalActualProfileControls

/-! Complete imported public-type checks for the finite-Control attachment.
The source remains uncompiled until a separate authorized original run. -/
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalGlobalRank
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
open N152CarrySeparation.CarrySwitchOriginalActualProfileControls

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example (B : Nat) : List Control :=
  N152CarrySeparation.CarrySwitchOriginalActualProfileControls.actualProfileControls B

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    c.1 ∈ actualProfileControls B :=
  N152CarrySeparation.CarrySwitchOriginalActualProfileControls.actual_profile_control_mem
    q L B threshold ha hLow c hc

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∃ controls : List Control,
      ∀ c : Candidate, ActualProfile q L threshold c → c.1 ∈ controls :=
  N152CarrySeparation.CarrySwitchOriginalActualProfileControls.actual_profiles_finite_controls
    q L B threshold ha hLow

#print axioms N152CarrySeparation.CarrySwitchOriginalActualProfileControls.actual_profile_control_mem
#print axioms N152CarrySeparation.CarrySwitchOriginalActualProfileControls.actual_profiles_finite_controls
