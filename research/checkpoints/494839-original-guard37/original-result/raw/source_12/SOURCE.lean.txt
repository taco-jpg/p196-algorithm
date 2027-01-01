import P196.CarrySwitchOriginalContactStableRank
import P196.CarrySwitchOriginalActualProfileControls
import P196.CarrySwitchOriginalFiniteRenewal
import P196.CarrySwitchOriginalActualCycleGrowth

/-!
A fixed positive stable-rank profile tail under original admissibility and
eventual low-switch hypotheses. Full dependent Candidates and original
actual edges are retained. Each finite common window may have its own
actual starting time; no single infinite actual row tail is asserted.

The periodic alternative has positive even original growth. The strict
actual maximal-mask alternative does not retain finite tag values or a
selected ContactWindow. All extraction, renewal and growth theorems are
reused by direct application. SOURCE_ONLY_NOT_COMPILED; outside Guard33.
-/
namespace N152CarrySeparation.CarrySwitchOriginalActualTailAlternative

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
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A stable actual profile tail either repeats fully with quantified original
growth, or has a strict actual maximal-mask extension above its stable rank.
The shared actual tail and window conditions refer to d, not to the extended
mask; that mask has its separately asserted cofinal actual profile. -/
theorem original_actual_stable_tail_alternative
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
            infiniteRank (iterate profileSuccessor j d).1.1.length u) := by
  obtain ⟨s,hPositive,hTail⟩ :=
    actual_profile_stable_rank q L threshold ha c hc
  let d : Candidate := iterate profileSuccessor s c
  have hTail' : ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j d) ∧
      ActualEdge q L threshold (iterate profileSuccessor j d)
        (profileSuccessor (iterate profileSuccessor j d)) ∧
      candidateRank (iterate profileSuccessor j d) = candidateRank d := by
    intro j
    simpa only [d,iterate_add] using hTail j
  have hWindows : ∀ S T K : Nat, ∃ n : Nat,
      T ≤ n ∧ CommonWindow q L threshold profileSuccessor d S K n := by
    intro S T K
    exact actual_profile_common_windows q L threshold ha d
      (hTail' 0).1 S T K
  have hControls : ∀ j : Nat,
      (iterate profileSuccessor j d).1 ∈ actualProfileControls B := by
    intro j
    exact actual_profile_control_mem q L B threshold ha hLow
      (iterate profileSuccessor j d) (hTail' j).1
  have hStable : ∀ j : Nat,
      infiniteRank (iterate profileSuccessor j d).1.1.length
        (iterate profileSuccessor j d).2 =
      infiniteRank d.1.1.length d.2 := by
    intro j
    exact (hTail' j).2.2
  refine ⟨s,d,rfl,hPositive,hTail',hWindows,?_⟩
  rcases actual_stable_orbit_repetition_or_strict_extension
      q L threshold (actualProfileControls B) d
      (fun j => (hTail' j).1) hControls hStable with hRepeat | hExtend
  · obtain ⟨a,p,hp,hPeriodic⟩ := hRepeat
    have hRepeatAtZero :
        iterate profileSuccessor (a+p) d = iterate profileSuccessor a d := by
      simpa only [Nat.add_zero] using hPeriodic 0
    have hReturn :
        iterate profileSuccessor p (iterate profileSuccessor a d) =
          iterate profileSuccessor a d :=
      (iterate_add profileSuccessor a p d).symm.trans hRepeatAtZero
    refine Or.inl ⟨a,p,profileGrowthCount (iterate profileSuccessor a d) p,
      hp,hPeriodic,rfl,?_⟩
    exact actual_profile_period_growth q L threshold ha
      (iterate profileSuccessor a d) (hTail' a).1 p hp hReturn
  · exact Or.inr hExtend

#print axioms original_actual_stable_tail_alternative

end N152CarrySeparation.CarrySwitchOriginalActualTailAlternative
