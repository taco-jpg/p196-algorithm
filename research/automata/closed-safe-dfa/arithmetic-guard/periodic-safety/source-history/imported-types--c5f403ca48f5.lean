import P196.CarrySwitchOriginalPeriodicSafety

open PaperThreeRun (Run Reduced expand)
open N152CarrySeparation.CarrySwitchPhysicalSeeds
  (coefficientWord halfWord centerWord physical_carry_tracks)
open N152CarrySeparation.CarrySwitchPhysicalEvolution
  (rows fullWidth original_row_bounds)
open N152CarrySeparation.CarrySwitchMaximalRuns
  (actualRuns reducedRuns_spec)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
  (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity
  (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (cycleStockShift profile_cycle_phase)
open N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail
  (actual_supplied_nondepleting_tail actual_nondepleting_tail)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

open N152CarrySeparation.CarrySwitchOriginalPeriodicSafety

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example (c : Candidate) :
    badControl c =
      ((∀ a ∈ c.1.1 ++ c.1.2, a ≤ 9) ∨
       (∀ a ∈ c.1.1 ++ c.1.2, a = 0 ∨ a = 11)) := rfl

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (K n : Nat)
    (h : Realizes q L threshold c K n) :
    FoldedDecimal.BadWord (fullWidth q L n) (rows q L n) ↔
      badControl c :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.realizes_bad_iff q L threshold ha c K n h

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    ∀ j : Nat,
      FoldedDecimal.BadWord (fullWidth q L (n+j)) (rows q L (n+j)) ↔
      FoldedDecimal.BadWord (fullWidth q L (n+j%p)) (rows q L (n+j%p)) :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.actual_cycle_bad_periodic q L threshold ha c hc p hp hReturn hNonnegative n hStart

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    (∀ j : Nat,
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+j)) (rows q L (n+j))) ↔
    (∀ r : Nat, r < p →
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+r)) (rows q L (n+r))) :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.actual_cycle_safe_iff_finite q L threshold ha c hc p hp hReturn hNonnegative n hStart

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (hFinite : ∀ r : Nat, r < p →
      ¬ badControl (iterate profileSuccessor r c)) :
    ∀ T : Nat, ∃ n : Nat, T ≤ n ∧
      Realizes q L threshold c (2*p+3) n ∧
      ∀ j : Nat,
        ¬ FoldedDecimal.BadWord (fullWidth q L (n+j)) (rows q L (n+j)) :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.actual_cycle_finite_control_safe_tail q L threshold ha c hc p hp hReturn hNonnegative hFinite

example
    (seed : Nat) (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical seed d L)
    (hColumns : ∀ i, i < L → DecimalDigits.columnSum d L i = q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hPrefix : ∀ j : Nat, j ≤ n →
      ¬ Lychrel196.Palindrome (Lychrel196.orbit seed j))
    (hFinite : ∀ r : Nat, r < p →
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+r)) (rows q L (n+r))) :
    Lychrel196.IsLychrel seed :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.original_periodic_tail_isLychrel seed d q L threshold hCanonical hColumns ha c hc p hp hReturn hNonnegative n hStart hPrefix hFinite

example
    (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical 196 d L)
    (hColumns : ∀ i, i < L → DecimalDigits.columnSum d L i = q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hPrefix : ∀ j : Nat, j ≤ n →
      ¬ Lychrel196.Palindrome (Lychrel196.orbit 196 j))
    (hFinite : ∀ r : Nat, r < p →
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+r)) (rows q L (n+r))) :
    Lychrel196.Decimal196Conjecture :=
  N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.decimal196_of_periodic_tail d q L threshold hCanonical hColumns ha c hc p hp hReturn hNonnegative n hStart hPrefix hFinite

#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.realizes_bad_iff
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.actual_cycle_bad_periodic
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.actual_cycle_safe_iff_finite
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.actual_cycle_finite_control_safe_tail
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.original_periodic_tail_isLychrel
#print axioms N152CarrySeparation.CarrySwitchOriginalPeriodicSafety.decimal196_of_periodic_tail
