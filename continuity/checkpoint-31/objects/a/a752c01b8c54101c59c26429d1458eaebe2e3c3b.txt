import P196.Actual196C2BOneJZeroPositiveActualBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroPositiveActualBoundary

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V K W v : Nat)
    (e a p c s I H G F : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_positive : FirstGrowingPositivePortFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (_original : OriginalActualSuccessorHistory t K W s),
  False :=
  Actual196C2BOneJZeroPositiveActualBoundary.first_growing_positive_actual_successor_impossible

#check Actual196C2BOneJZeroPositiveActualBoundary.first_growing_positive_actual_successor_impossible
#print axioms Actual196C2BOneJZeroPositiveActualBoundary.first_growing_positive_actual_successor_impossible
