import P196.CarrySwitchOriginalActualContactDescent
import P196.CarrySwitchOriginalActualTailAlternative
import P196.CarrySwitchOriginalActualNondepletingTail

/-! A least-rank actual profile exists. Its whole orbit has that same rank.
The existing finite-control alternative then yields either a nondepleting
actual infinite tail with exact affine stocks, or a strict actual maximal-mask
extension. The latter retains no finite-cap or SAME-contact assertion.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard36. -/
namespace N152CarrySeparation.CarrySwitchOriginalLeastRankTail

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

/-- The bounded Nat induction of attained_rank_minimum, retaining actual
Candidate witnesses across the whole actual family instead of one orbit. -/
private theorem actual_rank_minimum
    (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    ∃ d : Candidate, ActualProfile q L threshold d ∧
      ∀ e : Candidate, ActualProfile q L threshold e →
        candidateRank d ≤ candidateRank e := by
  classical
  have hBounded : ∀ N : Nat,
      (∃ d : Candidate, ActualProfile q L threshold d ∧ candidateRank d ≤ N) →
      ∃ d : Candidate, ActualProfile q L threshold d ∧
        ∀ e : Candidate, ActualProfile q L threshold e →
          candidateRank d ≤ candidateRank e := by
    intro N
    induction N with
    | zero =>
        intro h
        obtain ⟨d,hd,hRank⟩ := h
        refine ⟨d,hd,?_⟩
        intro e he
        omega
    | succ N ih =>
        intro h
        by_cases hSmall : ∃ d : Candidate,
            ActualProfile q L threshold d ∧ candidateRank d ≤ N
        · exact ih hSmall
        · obtain ⟨d,hd,hRank⟩ := h
          refine ⟨d,hd,?_⟩
          intro e he
          have hHigh : ¬ candidateRank e ≤ N := by
            intro hLowRank
            exact hSmall ⟨e,he,hLowRank⟩
          omega
  exact hBounded (candidateRank c) ⟨c,hc,Nat.le_refl _⟩

theorem least_actual_rank_tail_or_strict_extension
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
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
  obtain ⟨d,hd,hLeast⟩ := actual_rank_minimum q L threshold c hc
  have hForward := actual_profile_forward_rank q L threshold ha d hd
  have hStable : ∀ j : Nat,
      candidateRank (iterate profileSuccessor j d) = candidateRank d := by
    intro j
    have hLower := hLeast (iterate profileSuccessor j d) (hForward j).1
    have hUpper := profile_iterate_rank_le d j
    omega
  have hControls : ∀ j : Nat,
      (iterate profileSuccessor j d).1 ∈ actualProfileControls B := by
    intro j
    exact actual_profile_control_mem q L B threshold ha hLow
      (iterate profileSuccessor j d) (hForward j).1
  refine ⟨d,hd,hLeast,(hForward 0).2.2,?_⟩
  rcases actual_stable_orbit_repetition_or_strict_extension
      q L threshold (actualProfileControls B) d
      (fun j => (hForward j).1) hControls hStable with hRepeat | hExtend
  · obtain ⟨a,p,hp,hPeriodic⟩ := hRepeat
    have hRepeatAtZero :
        iterate profileSuccessor (a+p) d = iterate profileSuccessor a d := by
      simpa only [Nat.add_zero] using hPeriodic 0
    have hReturn :
        iterate profileSuccessor p (iterate profileSuccessor a d) =
          iterate profileSuccessor a d :=
      (iterate_add profileSuccessor a p d).symm.trans hRepeatAtZero
    have hLeastAtPhase : ∀ e : Candidate, ActualProfile q L threshold e →
        candidateRank (iterate profileSuccessor a d) ≤ candidateRank e := by
      intro e he
      rw [hStable a]
      exact hLeast e he
    have hNonnegative := least_rank_actual_cycle_nondepleting
      q L threshold ha (iterate profileSuccessor a d) (hForward a).1
      hLeastAtPhase p hp hReturn
    refine Or.inl ⟨a,p,profileGrowthCount (iterate profileSuccessor a d) p,
      hp,hPeriodic,rfl,?_,hNonnegative,?_⟩
    · exact actual_profile_period_growth q L threshold ha
        (iterate profileSuccessor a d) (hForward a).1 p hp hReturn
    · exact actual_nondepleting_tail q L threshold ha
        (iterate profileSuccessor a d) (hForward a).1 p hp hReturn hNonnegative
  · exact Or.inr hExtend

#print axioms least_actual_rank_tail_or_strict_extension

end N152CarrySeparation.CarrySwitchOriginalLeastRankTail
