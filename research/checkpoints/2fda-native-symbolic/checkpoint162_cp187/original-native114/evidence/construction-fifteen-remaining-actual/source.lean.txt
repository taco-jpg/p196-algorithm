import P196.Actual196FirstGrowingFifteenRemainingCoupling
import P196.Actual196C2BOneJZeroPositiveEarlierActual

/-!
Consume the shared actual terminal-case boundary on the SAME I15 words.
The original fifth-successor history is an explicit retained input.
No entrance or existence for that input is asserted here.
-/
namespace Actual196FirstGrowingFifteenRemainingActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenRemainingCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem fifteen_remaining_actual_selected_impossible
    (t L N M V K W v : Nat) (e a p c s I H G F : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (restriction : FirstGrowingEighthRestriction L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hi15 : I 6=15)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hselected : columnSum e L 6=4 ∨
      (columnSum e L 6=3 ∧ I 7=14)) : False := by
  have hne : columnSum e L 6≠2 := by
    intro htwo
    rcases hselected with hfour | ⟨hthree,_hi14⟩
    · have hbad : 4=2 := hfour.symm.trans htwo
      cases hbad
    · have hbad : 3=2 := hthree.symm.trans htwo
      cases hbad
  have remaining := refine_fifteen_remaining_frame L N M V v I H G F
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    restriction hi15 hne
  have terminal := refine_fifteen_remaining_terminal_frame L N M V v I H G F
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) remaining
  have hc := fifteen_remaining_selected_terminal_cases L N M V v I H G F
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    terminal hselected
  exact terminal_cases_actual_fifth_successor_impossible
    t L N M V K W v e a p c s actual original
    remaining.sixth.original_v_zero hc

theorem fifteen_remaining_actual_cases
    (t L N M V K W v : Nat) (e a p c s I H G F : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (remaining : FifteenRemainingFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (original : OriginalFifthActualSuccessorHistory t K W s) :
    columnSum e L 6=3 ∧ (I 7=10 ∨ I 7=11) := by
  rcases remaining.remaining_cases with ⟨he3,hcases⟩ | ⟨he4,_hcases⟩
  · rcases hcases with hi10 | hi11 | hi14
    · exact ⟨he3,Or.inl hi10⟩
    · exact ⟨he3,Or.inr hi11⟩
    · exact False.elim (fifteen_remaining_actual_selected_impossible
        t L N M V K W v e a p c s I H G F actual remaining.previous
        remaining.sixth.original_fifteen original (Or.inr ⟨he3,hi14⟩))
  · exact False.elim (fifteen_remaining_actual_selected_impossible
      t L N M V K W v e a p c s I H G F actual remaining.previous
      remaining.sixth.original_fifteen original (Or.inl he4))

#print axioms fifteen_remaining_actual_selected_impossible
#print axioms fifteen_remaining_actual_cases

end Actual196FirstGrowingFifteenRemainingActual
