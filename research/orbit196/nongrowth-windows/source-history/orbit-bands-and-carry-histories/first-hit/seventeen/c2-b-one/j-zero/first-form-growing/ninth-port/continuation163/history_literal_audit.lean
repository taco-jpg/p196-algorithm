import P196.Actual196C2BOneJZeroFirstGrowingNinePortHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196C2BOneJZeroFirstGrowingNinePort
open Actual196C2BOneJZeroFirstGrowingNinePortHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingActualEighthReducedHistory t L N M V v e a p c),
  FirstGrowingActualNinePortHistory t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingNinePortHistory.refine_first_growing_actual_nine_port_history

#check Actual196C2BOneJZeroFirstGrowingNinePortHistory.refine_first_growing_actual_nine_port_history
#print axioms Actual196C2BOneJZeroFirstGrowingNinePortHistory.refine_first_growing_actual_nine_port_history

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingActualNinePortHistory t L N M V v e a p c),
  FirstGrowingActualEighthReducedHistory t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingNinePortHistory.first_growing_actual_nine_port_preserves_history

#check Actual196C2BOneJZeroFirstGrowingNinePortHistory.first_growing_actual_nine_port_preserves_history
#print axioms Actual196C2BOneJZeroFirstGrowingNinePortHistory.first_growing_actual_nine_port_preserves_history

