import P196.CarrySwitchOriginalFinitePeriodCertificate

open N152CarrySeparation.CarrySwitchPhysicalEvolution
  (rows fullWidth)
open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns)
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
  (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity
  (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage (stockLengths)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (actualStock cycleStockShift)
open N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail
  (actual_supplied_window_stock_phases actual_supplied_nondepleting_tail)
open N152CarrySeparation.CarrySwitchOriginalContactForward
  (supplied_reserve_forward_window)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    (∀ i : Nat,
      i<(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).length →
      actualStock q L c n 0 i≤actualStock q L c n p i) ↔
    (∀ i : Nat, 0≤cycleStockShift c p i) :=
  N152CarrySeparation.CarrySwitchOriginalFinitePeriodCertificate.actual_period_dominance_iff_nonnegative q L threshold ha c hc p hp hReturn n hStart

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hDominates : ∀ i : Nat,
      i<(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).length →
      actualStock q L c n 0 i≤actualStock q L c n p i) :
    (∀ i : Nat, 0≤cycleStockShift c p i) ∧
    (∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k)) ∧
    (∀ j : Nat,
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) ∧
    (∀ s k i : Nat,
      actualStock q L c n (s+p*k) i =
        actualStock q L c n s i+(k : Int)*cycleStockShift c p i) :=
  N152CarrySeparation.CarrySwitchOriginalFinitePeriodCertificate.actual_dominating_period_nondepleting_tail q L threshold ha c hc p hp hReturn n hStart hDominates

#print axioms N152CarrySeparation.CarrySwitchOriginalFinitePeriodCertificate.actual_period_dominance_iff_nonnegative
#print axioms N152CarrySeparation.CarrySwitchOriginalFinitePeriodCertificate.actual_dominating_period_nondepleting_tail
