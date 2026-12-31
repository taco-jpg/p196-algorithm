import P196.Actual196C2BOneGrowingHighReturnActualFrame
import P196.Actual196C2BOneJZeroPositiveEarlierActual

/-! Attach the original SAME S successor to the retained actual E/A/P/C
witnesses. The time identity comes only from the existing age bound.
This composition supplies no earlier palindrome or FirstHit premise. -/
namespace Actual196C2BOneGrowingHighReturnOriginalSuccessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneGrowingHighReturnActualFrame
open Actual196C2BOneJZeroPositiveEarlierActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstPHighReturnOriginalSuccessorHistory
    (t L V R W v : Nat) (p c s : Nat → Nat) : Prop :=
  FirstPHighReturnActualHistory t L V v p c ∧
  ∃ e a U N, 2≤t ∧ t-2<t ∧ (t-2)+7=t+5 ∧
    FirstGrowingActualFrame (t-2) U N L V v e a p c ∧
    FirstGrowingActualEighthHistory (t-2) U N L V v e a p c ∧
    OriginalFifthActualSuccessorHistory (t-2) R W s

theorem refine_first_p_high_return_original_successor
    (t L V R W v : Nat) (p c s : Nat → Nat)
    (old : FirstPHighReturnActualHistory t L V v p c)
    (hsuccessor : ∀ tau, t+5=tau+7 →
      OriginalFifthActualSuccessorHistory tau R W s) :
    FirstPHighReturnOriginalSuccessorHistory t L V R W v p c s := by
  obtain ⟨e,a,U,N,ht,hframe,heighth⟩ := old.2
  have hage : t-2<t := by omega
  have htime : (t-2)+7=t+5 := by omega
  exact ⟨old,e,a,U,N,ht,hage,htime,hframe,heighth,
    hsuccessor (t-2) htime.symm⟩

theorem first_p_high_return_original_successor_preserves
    (t L V R W v : Nat) (p c s : Nat → Nat)
    (h : FirstPHighReturnOriginalSuccessorHistory t L V R W v p c s) :
    FirstPHighReturnActualHistory t L V v p c := h.1

theorem first_p_high_return_original_successor_witnesses
    (t L V R W v : Nat) (p c s : Nat → Nat)
    (h : FirstPHighReturnOriginalSuccessorHistory t L V R W v p c s) :
    ∃ e a U N, 2≤t ∧ t-2<t ∧ (t-2)+7=t+5 ∧
      FirstGrowingActualFrame (t-2) U N L V v e a p c ∧
      FirstGrowingActualEighthHistory (t-2) U N L V v e a p c ∧
      OriginalFifthActualSuccessorHistory (t-2) R W s := h.2

#print axioms refine_first_p_high_return_original_successor
#print axioms first_p_high_return_original_successor_preserves
#print axioms first_p_high_return_original_successor_witnesses

end Actual196C2BOneGrowingHighReturnOriginalSuccessor
