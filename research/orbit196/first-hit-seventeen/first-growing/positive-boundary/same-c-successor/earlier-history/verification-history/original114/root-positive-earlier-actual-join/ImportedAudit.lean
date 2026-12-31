import P196.Actual196C2BOneJZeroPositiveEarlierActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveEarlierActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_original : OriginalFifthActualSuccessorHistory t K W s)
    (_hv : v=0)
    (_hc : (columnSum c V 6=9 ∧
        (columnSum c V 7=10 ∨ columnSum c V 7=11)) ∨
      columnSum c V 6=10), False :=
  @Actual196C2BOneJZeroPositiveEarlierActual.terminal_cases_actual_fifth_successor_impossible

#check @Actual196C2BOneJZeroPositiveEarlierActual.terminal_cases_actual_fifth_successor_impossible
#print axioms Actual196C2BOneJZeroPositiveEarlierActual.terminal_cases_actual_fifth_successor_impossible

example : ∀ (t L N M V K W v : Nat)
    (e a p c s I H G F : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_positive : FirstGrowingPositivePortFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (_original : OriginalFifthActualSuccessorHistory t K W s), False :=
  @Actual196C2BOneJZeroPositiveEarlierActual.first_growing_positive_actual_fifth_successor_impossible

#check @Actual196C2BOneJZeroPositiveEarlierActual.first_growing_positive_actual_fifth_successor_impossible
#print axioms Actual196C2BOneJZeroPositiveEarlierActual.first_growing_positive_actual_fifth_successor_impossible

#check @Actual196C2BOneJZeroPositiveEarlierActual.terminal_cases_actual_fifth_successor_impossible
#check @Actual196C2BOneJZeroPositiveEarlierActual.first_growing_positive_actual_fifth_successor_impossible
