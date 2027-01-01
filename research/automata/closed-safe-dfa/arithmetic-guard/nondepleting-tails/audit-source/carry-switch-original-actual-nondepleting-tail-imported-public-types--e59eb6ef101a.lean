import P196.CarrySwitchOriginalActualNondepletingTail

namespace N152CarrySeparation.CarrySwitchOriginalActualNondepletingTailImportedPublicTypes

open PaperThreeRun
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
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes CommonWindow realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalNondepletingTail
  (fits_upgrade_reserve original_realizes_step_with_reserve)
open N152CarrySeparation.CarrySwitchOriginalContactRank
  (candidateRank periodic_phase_rank)
open N152CarrySeparation.CarrySwitchOriginalContactStableRank
  (actual_profile_forward_rank)
open N152CarrySeparation.CarrySwitchOriginalActualStockCycle
  (actual_rank_preserving_stock_step actual_cycle_stock_phases)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (n t : Nat)
    (hWindow : ∀ j, j≤t →
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) :
    ∀ s k, s+p*k≤t →
      iterate profileSuccessor (s+p*k) c=iterate profileSuccessor s c ∧
      ∀ i : Nat, actualStock q L c n (s+p*k) i =
        actualStock q L c n s i+(k : Int)*cycleStockShift c p i :=
  @N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_supplied_window_stock_phases q L threshold ha c hc p hp hReturn n t hWindow

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    Realizes q L threshold c (2*p+3) (n+p) :=
  @N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_supplied_period_restores_reserve q L threshold ha c hc p hp hReturn hNonnegative n hStart

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    (∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k)) ∧
    (∀ j : Nat,
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) ∧
    (∀ s k i : Nat,
      actualStock q L c n (s+p*k) i =
        actualStock q L c n s i+(k : Int)*cycleStockShift c p i) :=
  @N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_supplied_nondepleting_tail q L threshold ha c hc p hp hReturn hNonnegative n hStart

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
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
  @N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_nondepleting_tail q L threshold ha c hc p hp hReturn hNonnegative

#print axioms N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_supplied_window_stock_phases
#print axioms N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_supplied_period_restores_reserve
#print axioms N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_supplied_nondepleting_tail
#print axioms N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail.actual_nondepleting_tail

end N152CarrySeparation.CarrySwitchOriginalActualNondepletingTailImportedPublicTypes
