import P196.Actual196C2BOneJZeroFirstGrowingEighthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_input : FirstGrowingActualFrame t L N M V v e a p c),
  FirstGrowingActualEighthHistory t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingEighthActual.refine_first_growing_actual_eighth_history

#check Actual196C2BOneJZeroFirstGrowingEighthActual.refine_first_growing_actual_eighth_history
#print axioms Actual196C2BOneJZeroFirstGrowingEighthActual.refine_first_growing_actual_eighth_history

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingActualEighthHistory t L N M V v e a p c),
  FirstGrowingActualFrame t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingEighthActual.first_growing_actual_eighth_preserves_frame

#check Actual196C2BOneJZeroFirstGrowingEighthActual.first_growing_actual_eighth_preserves_frame
#print axioms Actual196C2BOneJZeroFirstGrowingEighthActual.first_growing_actual_eighth_preserves_frame

