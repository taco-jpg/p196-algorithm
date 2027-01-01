import P196.CarrySwitchOriginalActualStockCycle

namespace N152CarrySeparation.CarrySwitchOriginalActualStockCycleImportedPublicTypes

open PaperThreeRun
open Agent107.FoldedTransducer (inputCenter)
open MovingCorridorFlux (prefixSum)
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchRunControl
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchOriginalBoundary
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes CommonWindow realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth (profileGrowthCount)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchOriginalStockMass
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalContactRank
open N152CarrySeparation.CarrySwitchOriginalContactStableRank (actual_profile_forward_rank)
open N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (hRanks : candidateRank (profileSuccessor c)=candidateRank c) (n : Nat)
    (hReal : Realizes q L threshold c 3 n) :
    centerWord (rows q L (n+1)) (fullWidth q L (n+1)) =
        (profileSuccessor c).1.2 ∧
    Fits 1 (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
      (actualRuns q L (n+1)) ∧
    ∀ i : Nat,
      Int.ofNat ((stockLengths
        (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
        (actualRuns q L (n+1))).getD i 0) =
      Int.ofNat ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).getD i 0) +
      signedStockShift (markedPattern c.1.1 c.2) c.1.2.head? i :=
  @N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_rank_preserving_stock_step q L threshold ha c hc hRanks n hReal

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (t T H : Nat) :
    ∃ n, T≤n ∧
      CommonWindow q L threshold profileSuccessor c t H n ∧
      ∀ s k, s+p*k≤t →
        iterate profileSuccessor (s+p*k) c = iterate profileSuccessor s c ∧
        ∀ i : Nat,
          actualStock q L c n (s+p*k) i =
            actualStock q L c n s i+(k : Int)*cycleStockShift c p i :=
  @N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_cycle_stock_phases q L threshold ha c hc p hp hReturn t T H

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c) :
    ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p i :=
  @N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_cycle_has_positive_stock_shift q L threshold ha c hc p hp hReturn

example (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c) :
    ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p i ∧
      ∀ t T H, ∃ n, T≤n ∧
        CommonWindow q L threshold profileSuccessor c t H n ∧
        ∀ s k, s+p*k≤t →
          iterate profileSuccessor (s+p*k) c = iterate profileSuccessor s c ∧
          actualStock q L c n (s+p*k) i =
            actualStock q L c n s i+(k : Int)*cycleStockShift c p i ∧
          (0<k → actualStock q L c n s i <
            actualStock q L c n (s+p*k) i) :=
  @N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_fixed_growing_stock_windows q L threshold ha c hc p hp hReturn

#print axioms N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_rank_preserving_stock_step
#print axioms N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_cycle_stock_phases
#print axioms N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_cycle_has_positive_stock_shift
#print axioms N152CarrySeparation.CarrySwitchOriginalActualStockCycle.actual_fixed_growing_stock_windows

end N152CarrySeparation.CarrySwitchOriginalActualStockCycleImportedPublicTypes
