import P196.CarrySwitchOriginalActualTailAlternative

namespace N152CarrySeparation.CarrySwitchOriginalActualTailAlternativeImportedPublicTypes

open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchGlobalRank (infiniteRank)
open N152CarrySeparation.CarrySwitchMaximalRuns (ActualControl actualLengths)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
  (Candidate ActualProfile ActualEdge)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (CommonWindow)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalContactRank (candidateRank)
open N152CarrySeparation.CarrySwitchOriginalContactStableRank
  (actual_profile_stable_rank)
open N152CarrySeparation.CarrySwitchOriginalActualProfileControls
  (actualProfileControls actual_profile_control_mem)
open N152CarrySeparation.CarrySwitchOriginalFiniteRenewal
  (actual_stable_orbit_repetition_or_strict_extension)
open N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth
  (actual_profile_common_windows actual_profile_period_growth)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth (profileGrowthCount)
open N152CarrySeparation.CarrySwitchPhysicalEvolution (halfWidth low)
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage
  (iterate iterate_add)

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    ∃ s : Nat, ∃ d : Candidate,
      d = iterate profileSuccessor s c ∧
      0 < candidateRank d ∧
      (∀ j : Nat,
        ActualProfile q L threshold (iterate profileSuccessor j d) ∧
        ActualEdge q L threshold (iterate profileSuccessor j d)
          (profileSuccessor (iterate profileSuccessor j d)) ∧
        candidateRank (iterate profileSuccessor j d) = candidateRank d) ∧
      (∀ S T K : Nat, ∃ n : Nat,
        T ≤ n ∧ CommonWindow q L threshold profileSuccessor d S K n) ∧
      ((∃ a p G : Nat,
        0 < p ∧
        (∀ j : Nat, iterate profileSuccessor (a+p+j) d =
          iterate profileSuccessor (a+j) d) ∧
        G = profileGrowthCount (iterate profileSuccessor a d) p ∧
        0 < G ∧ G % 2 = 0 ∧ 2*G ≤ p ∧ p ≤ 4*G ∧ 4 ≤ p) ∨
      ∃ j : Nat,
        ∃ u : Fin (iterate profileSuccessor j d).1.1.length → Option Nat,
          MaximalProfile
            (ActualControl q L threshold
              (iterate profileSuccessor j d).1.1
              (iterate profileSuccessor j d).1.2)
            (actualLengths q L (iterate profileSuccessor j d).1.1.length) u ∧
          Extends (iterate profileSuccessor j d).2 u ∧
          ¬ Extends u (iterate profileSuccessor j d).2 ∧
          candidateRank d <
            infiniteRank (iterate profileSuccessor j d).1.1.length u) :=
  N152CarrySeparation.CarrySwitchOriginalActualTailAlternative.original_actual_stable_tail_alternative
    q L B threshold ha hLow c hc

#print axioms N152CarrySeparation.CarrySwitchOriginalActualTailAlternative.original_actual_stable_tail_alternative

end N152CarrySeparation.CarrySwitchOriginalActualTailAlternativeImportedPublicTypes
