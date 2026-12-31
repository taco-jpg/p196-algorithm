import P196.Actual196FirstGrowingFifteenRemainingActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V K W v : Nat) (e a p c s I H G F : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_restriction : FirstGrowingEighthRestriction L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (_hi15 : I 6=15)
    (_original : OriginalFifthActualSuccessorHistory t K W s)
    (_hselected : columnSum e L 6=4 ∨
      (columnSum e L 6=3 ∧ I 7=14)), False :=
  @Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_selected_impossible

#check @Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_selected_impossible
#print axioms Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_selected_impossible

example : ∀ (t L N M V K W v : Nat) (e a p c s I H G F : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_remaining : FifteenRemainingFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (_original : OriginalFifthActualSuccessorHistory t K W s), columnSum e L 6=3 ∧ (I 7=10 ∨ I 7=11) :=
  @Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_cases

#check @Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_cases
#print axioms Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_cases


#check @Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_selected_impossible
#check @Actual196FirstGrowingFifteenRemainingActual.fifteen_remaining_actual_cases
