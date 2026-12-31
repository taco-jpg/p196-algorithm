import P196.Actual196C2BOneGrowingHighReturnOriginalSuccessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneGrowingHighReturnActualFrame
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L V R W v : Nat) (p c s : Nat → Nat)
    (old : FirstPHighReturnActualHistory t L V v p c)
    (hsuccessor : ∀ tau, t+5=tau+7 →
      OriginalFifthActualSuccessorHistory tau R W s) :
    FirstPHighReturnOriginalSuccessorHistory t L V R W v p c s := by
  exact Actual196C2BOneGrowingHighReturnOriginalSuccessor.refine_first_p_high_return_original_successor t L V R W v p c s old hsuccessor

#check @Actual196C2BOneGrowingHighReturnOriginalSuccessor.refine_first_p_high_return_original_successor
#print axioms Actual196C2BOneGrowingHighReturnOriginalSuccessor.refine_first_p_high_return_original_successor

example
    (t L V R W v : Nat) (p c s : Nat → Nat)
    (h : FirstPHighReturnOriginalSuccessorHistory t L V R W v p c s) :
    FirstPHighReturnActualHistory t L V v p c := by
  exact Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_preserves t L V R W v p c s h

#check @Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_preserves
#print axioms Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_preserves

example
    (t L V R W v : Nat) (p c s : Nat → Nat)
    (h : FirstPHighReturnOriginalSuccessorHistory t L V R W v p c s) :
    ∃ e a U N, 2≤t ∧ t-2<t ∧ (t-2)+7=t+5 ∧
      FirstGrowingActualFrame (t-2) U N L V v e a p c ∧
      FirstGrowingActualEighthHistory (t-2) U N L V v e a p c ∧
      OriginalFifthActualSuccessorHistory (t-2) R W s := by
  exact Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_witnesses t L V R W v p c s h

#check @Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_witnesses
#print axioms Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_witnesses

#check @Actual196C2BOneGrowingHighReturnOriginalSuccessor.refine_first_p_high_return_original_successor
#check @Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_preserves
#check @Actual196C2BOneGrowingHighReturnOriginalSuccessor.first_p_high_return_original_successor_witnesses
