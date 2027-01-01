import P196.Actual196FirstGrowingFifteenSelectedLowerSixth

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FirstGrowingFifteenSelectedLowerFifth
open Actual196FirstGrowingFifteenSelectedLowerSixth

#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_four_fifth_even_lower_sixth_actual
#print axioms Actual196FirstGrowingFifteenSelectedLowerSixth.refine_four_fifth_even_lower_sixth_actual
#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_selected_seventh_lower_sixth_ancestors
#print axioms Actual196FirstGrowingFifteenSelectedLowerSixth.refine_selected_seventh_lower_sixth_ancestors
#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_fifteen_selected_lower_sixth_actual
#print axioms Actual196FirstGrowingFifteenSelectedLowerSixth.refine_fifteen_selected_lower_sixth_actual
#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_first_growing_fifteen_selected_lower_sixth
#print axioms Actual196FirstGrowingFifteenSelectedLowerSixth.refine_first_growing_fifteen_selected_lower_sixth

example
    (t L b : Nat) (d : Nat → Nat)
    (old : FourFifthEvenLowerFifthActualHistory t L b d) :
    FourFifthEvenLowerSixthActualHistory t L b d :=
  Actual196FirstGrowingFifteenSelectedLowerSixth.refine_four_fifth_even_lower_sixth_actual
    t L b d old

example
    (t L n : Nat) (r : Nat → Nat)
    (old : SelectedSeventhLowerFifthActualAncestors t L n r) :
    SelectedSeventhLowerSixthActualAncestors t L n r :=
  Actual196FirstGrowingFifteenSelectedLowerSixth.refine_selected_seventh_lower_sixth_ancestors
    t L n r old

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (old : FifteenSelectedLowerFifthActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenSelectedLowerSixthActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s :=
  Actual196FirstGrowingFifteenSelectedLowerSixth.refine_fifteen_selected_lower_sixth_actual
    t tI L N M V K0 W0 v i h g f e a p c s old

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingFifteenSelectedLowerFifthHistory t L N M V v e a p c) :
    FirstGrowingFifteenSelectedLowerSixthHistory t L N M V v e a p c :=
  Actual196FirstGrowingFifteenSelectedLowerSixth.refine_first_growing_fifteen_selected_lower_sixth
    t L N M V v e a p c old

#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_four_fifth_even_lower_sixth_actual
#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_selected_seventh_lower_sixth_ancestors
#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_fifteen_selected_lower_sixth_actual
#check @Actual196FirstGrowingFifteenSelectedLowerSixth.refine_first_growing_fifteen_selected_lower_sixth
