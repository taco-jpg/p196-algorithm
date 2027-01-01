import P196.CarrySwitchOriginalPeriodicRunBounds

open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes CommonWindow)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (cycleStockShift profile_cycle_phase)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth
  (profileGrowthCount common_window_period_drift profile_growth_count_period_mul)
open N152CarrySeparation.CarrySwitchOriginalSuppliedPeriodicTail
  (supplied_nondepleting_tail)
open N152CarrySeparation.CarrySwitchOriginalSingleStockCertificate
  (supplied_nondepleting_period_growth)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


example :
    ∀ (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n),
    ∀ j : Nat,
      runCount (halfWord (rows q L (n+j)) (fullWidth q L (n+j))) =
        (iterate profileSuccessor (j%p) c).1.1.length :=
  @N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.supplied_nondepleting_run_count

example :
    ∀ (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n),
    ∃ B : Nat, ∀ j : Nat,
      runCount (halfWord (rows q L (n+j)) (fullWidth q L (n+j))) ≤ B :=
  @N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.supplied_nondepleting_run_count_bounded

example :
    ∀ (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n),
    ∀ M : Nat, ∃ k : Nat, ∃ r ∈ actualRuns q L (n+p*k), M < r.2 :=
  @N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.supplied_nondepleting_unbounded_run_lengths

example :
    ∀ (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n M : Nat)
    (hBound : ∀ j : Nat, ∀ r ∈ actualRuns q L (n+j), r.2 ≤ M),
    ¬ Realizes q L threshold c (2*p+3) n :=
  @N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.no_supplied_nondepleting_period_of_bounded_runs

#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.supplied_nondepleting_run_count
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.supplied_nondepleting_run_count_bounded
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.supplied_nondepleting_unbounded_run_lengths
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds.no_supplied_nondepleting_period_of_bounded_runs
