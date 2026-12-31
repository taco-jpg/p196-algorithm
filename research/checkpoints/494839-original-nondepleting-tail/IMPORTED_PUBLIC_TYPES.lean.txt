import P196.CarrySwitchOriginalNondepletingTail

namespace N152CarrySeparation.CarrySwitchOriginalNondepletingTail.ImportedPublicTypes
open PaperThreeRun
open Agent107.FoldedTransducer (inputCenter)
open MovingCorridorFlux (prefixSum)
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate GreatestActual)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
noncomputable section

example (H : Nat) (ps : List MarkedRun)
    (rs : List Run) (h : Fits 1 ps rs)
    (hStocks : ∀ i, i<(stockLengths ps rs).length →
      H≤(stockLengths ps rs).getD i 0) : Fits H ps rs :=
  @N152CarrySeparation.CarrySwitchOriginalNondepletingTail.fits_upgrade_reserve H ps rs h hStocks

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (K n : Nat) (hK : 0<K)
    (hReal : Realizes q L threshold c (K+2) n) :
    Realizes q L threshold (profileSuccessor c) K (n+1) :=
  @N152CarrySeparation.CarrySwitchOriginalNondepletingTail.original_realizes_step_with_reserve q L threshold ha c K n hK hReal

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hReturn : iterate profileSuccessor p c=c)
    (n t : Nat)
    (hWindow : ∀ j, j≤t →
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) :
    ∀ s k, s+p*k≤t →
      iterate profileSuccessor (s+p*k) c=iterate profileSuccessor s c ∧
      ∀ i : Nat, actualStock q L c n (s+p*k) i =
        actualStock q L c n s i+(k : Int)*cycleStockShift c p i :=
  @N152CarrySeparation.CarrySwitchOriginalNondepletingTail.supplied_window_stock_phases q L B threshold ha hLow c hc p hReturn n t hWindow

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    Realizes q L threshold c (2*p+3) (n+p) :=
  @N152CarrySeparation.CarrySwitchOriginalNondepletingTail.supplied_period_restores_reserve q L B threshold ha hLow c hc p hReturn hNonnegative n hStart

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    (∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k)) ∧
    (∀ j : Nat,
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) ∧
    (∀ s k i : Nat,
      actualStock q L c n (s+p*k) i =
        actualStock q L c n s i+(k : Int)*cycleStockShift c p i) :=
  @N152CarrySeparation.CarrySwitchOriginalNondepletingTail.original_supplied_nondepleting_tail q L B threshold ha hLow c hc p hp hReturn hNonnegative n hStart

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i) :
    ∀ T : Nat, ∃ n : Nat, T≤n ∧
      (∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k)) ∧
      (∀ j : Nat,
        FoldedDecimal.Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
        Reduced (actualRuns q L (n+j)) ∧
        expand (actualRuns q L (n+j))=
          halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) ∧
      (∀ j : Nat,
        rows q L (n+(j+1))=
          FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        fullWidth q L (n+(j+1))=
          FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
      (∀ s k i : Nat,
        actualStock q L c n (s+p*k) i =
          actualStock q L c n s i+(k : Int)*cycleStockShift c p i) :=
  @N152CarrySeparation.CarrySwitchOriginalNondepletingTail.original_nondepleting_tail q L B threshold ha hLow c hc p hp hReturn hNonnegative

#print axioms N152CarrySeparation.CarrySwitchOriginalNondepletingTail.fits_upgrade_reserve
#print axioms N152CarrySeparation.CarrySwitchOriginalNondepletingTail.original_realizes_step_with_reserve
#print axioms N152CarrySeparation.CarrySwitchOriginalNondepletingTail.supplied_window_stock_phases
#print axioms N152CarrySeparation.CarrySwitchOriginalNondepletingTail.supplied_period_restores_reserve
#print axioms N152CarrySeparation.CarrySwitchOriginalNondepletingTail.original_supplied_nondepleting_tail
#print axioms N152CarrySeparation.CarrySwitchOriginalNondepletingTail.original_nondepleting_tail

end
end N152CarrySeparation.CarrySwitchOriginalNondepletingTail.ImportedPublicTypes
