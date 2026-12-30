import P196.Actual196C2BOneJZeroFirstGrowingEighthReduced

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingLowEighth
open Actual196C2BOneJZeroFirstGrowingEighthReduced

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingActualEighthHistory t L N M V v e a p c),
  FirstGrowingActualEighthReducedHistory t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingEighthReduced.refine_first_growing_actual_eighth_reduced

#check Actual196C2BOneJZeroFirstGrowingEighthReduced.refine_first_growing_actual_eighth_reduced
#print axioms Actual196C2BOneJZeroFirstGrowingEighthReduced.refine_first_growing_actual_eighth_reduced

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingActualEighthReducedHistory t L N M V v e a p c),
  FirstGrowingActualEighthHistory t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingEighthReduced.first_growing_actual_eighth_reduced_preserves_history

#check Actual196C2BOneJZeroFirstGrowingEighthReduced.first_growing_actual_eighth_reduced_preserves_history
#print axioms Actual196C2BOneJZeroFirstGrowingEighthReduced.first_growing_actual_eighth_reduced_preserves_history

