import P196.CarrySwitchOriginalPeriodicFamily

namespace N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.ImportedPublicTypes

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchMaximalCatalogue
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchOriginalGlobalRank
open N152CarrySeparation.CarrySwitchGlobalRankTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false

example : Type :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.Control

example : Type :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.Candidate

example (q : Nat → Nat) (L threshold : Nat) (c : Candidate) : Prop :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.ActualProfile q L threshold c

example (c : Candidate) : Nat :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c

example (q : Nat → Nat) (L threshold : Nat) (c : Candidate) : Prop :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.GreatestActual q L threshold c

example (q : Nat → Nat) (L threshold : Nat)
    (a b : Candidate) : Prop :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.ActualEdge q L threshold a b

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a)
    (target : Candidate) (hTarget : GreatestActual q L threshold target) : ∃ source : Candidate,
      GreatestActual q L threshold source ∧
      ActualEdge q L threshold source target :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.greatest_actual_predecessor q L B threshold ha hLow hRank target hTarget

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) : ∃ n, ∃ points : Fin n → Candidate,
      (∀ i j, points i = points j → i = j) ∧
      ∀ c, (∃ i, points i = c) ↔ GreatestActual q L threshold c :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.greatest_actual_family q L B threshold ha hLow

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (F : Candidate → Candidate)
    (hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a) : ∃ n, ∃ points : Fin n → Candidate,
      0 < n ∧
      (∀ i j, points i = points j → i = j) ∧
      (∀ c, (∃ i, points i = c) ↔ GreatestActual q L threshold c) ∧
      (∀ i, 0 < rank (points i)) ∧
      (∀ i, ∃ j, F (points i) = points j) ∧
      (∀ i j, F (points i) = F (points j) → i = j) ∧
      (∀ i, ActualEdge q L threshold (points i) (F (points i))) ∧
      (∀ i, ∃ p, 0 < p ∧ p ≤ n ∧
        P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate
          F p (points i) = points i) :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.original_periodic_profile_family q L B threshold ha hLow F hPhysical hRank

#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.greatest_actual_predecessor
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.greatest_actual_family
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.original_periodic_profile_family

end
end N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.ImportedPublicTypes
