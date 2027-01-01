import P196.CarrySwitchOriginal196PeriodParity

open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage (stockLengths)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (actualStock cycleStockShift profile_cycle_phase)
open N152CarrySeparation.CarrySwitchOriginalSuppliedPeriodicTail
  (supplied_nondepleting_tail)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
open DecimalMass (wordSum digitSum)
open P196.Direct196Overflow.Population (phase orbit_mass_phase)

set_option autoImplicit false
set_option Elab.async false

example :
  ∀
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n),
    wordSum (rows q L n) (fullWidth q L n)+
      wordSum (rows q L (n+p*2)) (fullWidth q L (n+p*2))=
        2*wordSum (rows q L (n+p)) (fullWidth q L (n+p)) :=
  N152CarrySeparation.CarrySwitchOriginal196PeriodParity.supplied_periodic_mass_midpoint

example :
  ∀
    (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical 196 d L)
    (hColumns : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n),
    p%2=0 :=
  N152CarrySeparation.CarrySwitchOriginal196PeriodParity.decimal196_supplied_period_even

#print axioms N152CarrySeparation.CarrySwitchOriginal196PeriodParity.supplied_periodic_mass_midpoint
#print axioms N152CarrySeparation.CarrySwitchOriginal196PeriodParity.decimal196_supplied_period_even
