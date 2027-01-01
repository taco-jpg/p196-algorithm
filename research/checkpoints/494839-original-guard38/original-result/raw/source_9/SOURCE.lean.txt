import P196.CarrySwitchOriginalLeastRankTail
import P196.CarrySwitchOriginalPhysicalPeriodicity

/-! The original bounded low-switch hypothesis supplies an actual Candidate
through the accepted finite periodic-profile family. Applying the existing
least-rank alternative then retains its entire actual tail / strict-extension
conclusion. The strict maximal-mask extension remains unresolved.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard36. -/
namespace N152CarrySeparation.CarrySwitchOriginalBoundedLowAlternative

open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchGlobalRank (infiniteRank)
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile ActualEdge)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalContactRank (candidateRank profile_iterate_rank_le)
open N152CarrySeparation.CarrySwitchOriginalContactStableRank (actual_profile_forward_rank)
open N152CarrySeparation.CarrySwitchOriginalActualProfileControls
  (actualProfileControls actual_profile_control_mem)
open N152CarrySeparation.CarrySwitchOriginalFiniteRenewal
  (actual_stable_orbit_repetition_or_strict_extension)
open N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth (actual_profile_period_growth)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth (profileGrowthCount)
open N152CarrySeparation.CarrySwitchStockCycleReturns (cycleStockShift actualStock)
open N152CarrySeparation.CarrySwitchOriginalActualContactDescent
  (least_rank_actual_cycle_nondepleting)
open N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail (actual_nondepleting_tail)
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate iterate_add)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem bounded_low_actual_tail_or_strict_extension
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∃ d : Candidate,
      ActualProfile q L threshold d ∧
      (∀ e : Candidate, ActualProfile q L threshold e →
        candidateRank d ≤ candidateRank e) ∧
      0 < candidateRank d ∧
      ((∃ a p G : Nat,
        0 < p ∧
        (∀ j : Nat, iterate profileSuccessor (a+p+j) d =
          iterate profileSuccessor (a+j) d) ∧
        G = profileGrowthCount (iterate profileSuccessor a d) p ∧
        (0 < G ∧ G % 2 = 0 ∧ 2*G ≤ p ∧ p ≤ 4*G ∧ 4 ≤ p) ∧
        (∀ i : Nat,
          0 ≤ cycleStockShift (iterate profileSuccessor a d) p i) ∧
        ∀ T : Nat, ∃ n : Nat, T ≤ n ∧
          (∀ k : Nat,
            Realizes q L threshold (iterate profileSuccessor a d)
              (2*p+3) (n+p*k)) ∧
          (∀ j : Nat,
            FoldedDecimal.Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
            Reduced (actualRuns q L (n+j)) ∧
            expand (actualRuns q L (n+j)) =
              halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
            Realizes q L threshold
              (iterate profileSuccessor j (iterate profileSuccessor a d)) 3 (n+j)) ∧
          (∀ j : Nat,
            rows q L (n+(j+1)) =
              FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
            fullWidth q L (n+(j+1)) =
              FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
          (∀ s k i : Nat,
            actualStock q L (iterate profileSuccessor a d) n (s+p*k) i =
              actualStock q L (iterate profileSuccessor a d) n s i +
                (k : Int)*cycleStockShift (iterate profileSuccessor a d) p i)) ∨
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
              infiniteRank (iterate profileSuccessor j d).1.1.length u) := by
  obtain ⟨n,points,hn,_,hFamily,_⟩ :=
    N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity.original_periodic_profile_family
      q L B threshold ha hLow
  let i : Fin n := ⟨0,hn⟩
  have hActual : ActualProfile q L threshold (points i) :=
    ((hFamily (points i)).mp ⟨i,rfl⟩).1
  exact N152CarrySeparation.CarrySwitchOriginalLeastRankTail.least_actual_rank_tail_or_strict_extension
    q L B threshold ha hLow (points i) hActual

#print axioms bounded_low_actual_tail_or_strict_extension

end N152CarrySeparation.CarrySwitchOriginalBoundedLowAlternative
