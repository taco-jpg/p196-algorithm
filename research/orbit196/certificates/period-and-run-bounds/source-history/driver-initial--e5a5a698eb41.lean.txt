import P196.CarrySwitchOriginalSaturatedPeriodBound

/-! Complete imported public types. These examples are source-only;
no local compiler, native_decide, or historical source replay is used. -/
namespace N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBoundImportedPublicTypes

open FoldedDecimal OverflowCarryNormalization
open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchPhysicalWindows
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow
  (Realizes CommonWindow realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth
open N152CarrySeparation.CarrySwitchStockCycleReturns (cycleStockShift)
open N152CarrySeparation.CarrySwitchOriginalSuppliedPeriodicTail
  (supplied_nondepleting_tail)
open N152CarrySeparation.CarrySwitchOriginalSingleStockCertificate
  (supplied_nondepleting_period_growth)
open N152CarrySeparation.CarrySwitchOriginal196PeriodParity
  (decimal196_supplied_period_even)
open N152CarrySeparation.CarrySwitchGlobalRank
  (infiniteRank infiniteRank_positive_iff)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
open P196.Agent4.WholeWord (prefix3 actual_saturated_prefix_return)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBound

example : ∀
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hSaturated : 2*profileGrowthCount c p=p),
    p%8=0 :=
  supplied_saturated_period_divisible_eight

example : ∀
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n),
    p≠4 :=
  supplied_nondepleting_period_ne_four

example : ∀
    (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical 196 d L)
    (hColumns : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n),
    6≤p :=
  decimal196_supplied_period_at_least_six

#print axioms N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBound.supplied_saturated_period_divisible_eight
#print axioms N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBound.supplied_nondepleting_period_ne_four
#print axioms N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBound.decimal196_supplied_period_at_least_six

end N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBoundImportedPublicTypes
