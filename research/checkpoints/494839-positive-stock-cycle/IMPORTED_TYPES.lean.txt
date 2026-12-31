import P196.CarrySwitchPositiveStockCycle

namespace P196.CarrySwitchPositiveStockCycleImportedAudit

open PaperThreeRun
open N152CarrySeparation.CarrySwitchProfileFragments (rank)
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns)
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate GreatestActual)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (CommonWindow)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage (stockLengths)
open N152CarrySeparation.CarrySwitchOriginalStockMass
open N152CarrySeparation.CarrySwitchStockCycleReturns
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example :
  (∀ (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c),
  ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p i) :=
  @N152CarrySeparation.CarrySwitchPositiveStockCycle.profile_cycle_has_positive_stock_shift

example :
  (∀ (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c),
  ∃ p, 0<p ∧ iterate profileSuccessor p c=c ∧
      ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
        0<cycleStockShift c p i ∧
        ∀ t T H, ∃ n, T≤n ∧
          CommonWindow q L threshold profileSuccessor c t H n ∧
          (∀ j, j<t →
            rows q L (n+(j+1)) =
              FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
            fullWidth q L (n+(j+1)) =
              FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
          (∀ s k, s+p*k≤t →
            iterate profileSuccessor (s+p*k) c = iterate profileSuccessor s c ∧
            actualStock q L c n (s+p*k) i =
              actualStock q L c n s i+(k : Int)*cycleStockShift c p i ∧
            (0<k → actualStock q L c n s i <
              actualStock q L c n (s+p*k) i))) :=
  @N152CarrySeparation.CarrySwitchPositiveStockCycle.original_fixed_growing_stock_windows

#print axioms N152CarrySeparation.CarrySwitchPositiveStockCycle.profile_cycle_has_positive_stock_shift
#print axioms N152CarrySeparation.CarrySwitchPositiveStockCycle.original_fixed_growing_stock_windows

end P196.CarrySwitchPositiveStockCycleImportedAudit
