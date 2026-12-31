import P196.Actual196FirstGrowingSeventeenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingSeventeenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

#check @Actual196FirstGrowingSeventeenObstruction.actual_seventeen_seventh_at_least_seventeen
#print axioms Actual196FirstGrowingSeventeenObstruction.actual_seventeen_seventh_at_least_seventeen

#check @Actual196FirstGrowingSeventeenObstruction.actual_first_growing_seventeen_impossible
#print axioms Actual196FirstGrowingSeventeenObstruction.actual_first_growing_seventeen_impossible

#check @Actual196FirstGrowingSeventeenObstruction.refine_first_growing_actual_no_seventeen
#print axioms Actual196FirstGrowingSeventeenObstruction.refine_first_growing_actual_no_seventeen

example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=17) :
    17≤columnSum i L 7 := by
  exact Actual196FirstGrowingSeventeenObstruction.actual_seventeen_seventh_at_least_seventeen t L i hL hi hp h6

example
    (t L N M V v : Nat) (i H G F E A P C : Nat → Nat)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h : FirstGrowingEighthFrame L N M V v
      (columnSum i L) H G F E A P C)
    (h6 : columnSum i L 6=17) : False := by
  exact Actual196FirstGrowingSeventeenObstruction.actual_first_growing_seventeen_impossible t L N M V v i H G F E A P C hi hp h h6

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingActualEighthHistory t L N M V v e a p c) :
    FirstGrowingActualNoSeventeenHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingSeventeenObstruction.refine_first_growing_actual_no_seventeen t L N M V v e a p c old

#check @Actual196FirstGrowingSeventeenObstruction.actual_seventeen_seventh_at_least_seventeen
#check @Actual196FirstGrowingSeventeenObstruction.actual_first_growing_seventeen_impossible
#check @Actual196FirstGrowingSeventeenObstruction.refine_first_growing_actual_no_seventeen
