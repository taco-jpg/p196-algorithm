import P196.Actual196FirstGrowingFifteenSelectedHighFourth

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FirstGrowingFifteenSelectedZeroSource
open Actual196FirstGrowingFifteenSelectedHighFourth

#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_lower_fifth_high_fourth_actual
#print axioms Actual196FirstGrowingFifteenSelectedHighFourth.refine_lower_fifth_high_fourth_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_four_fifth_even_high_fourth_actual
#print axioms Actual196FirstGrowingFifteenSelectedHighFourth.refine_four_fifth_even_high_fourth_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_selected_seventh_high_fourth_ancestors
#print axioms Actual196FirstGrowingFifteenSelectedHighFourth.refine_selected_seventh_high_fourth_ancestors
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_fifteen_selected_high_fourth_actual
#print axioms Actual196FirstGrowingFifteenSelectedHighFourth.refine_fifteen_selected_high_fourth_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_first_growing_fifteen_selected_high_fourth
#print axioms Actual196FirstGrowingFifteenSelectedHighFourth.refine_first_growing_fifteen_selected_high_fourth

example
    (t L b : Nat) (d : Nat → Nat)
    (old : LowerFifthZeroSourceActualHistory t L b d) :
    LowerFifthHighFourthActualHistory t L b d :=
  Actual196FirstGrowingFifteenSelectedHighFourth.refine_lower_fifth_high_fourth_actual
    t L b d old

example
    (t L b : Nat) (d : Nat → Nat)
    (old : FourFifthEvenZeroSourceActualHistory t L b d) :
    FourFifthEvenHighFourthActualHistory t L b d :=
  Actual196FirstGrowingFifteenSelectedHighFourth.refine_four_fifth_even_high_fourth_actual
    t L b d old

example
    (t L n : Nat) (r : Nat → Nat)
    (old : SelectedSeventhZeroSourceActualAncestors t L n r) :
    SelectedSeventhHighFourthActualAncestors t L n r :=
  Actual196FirstGrowingFifteenSelectedHighFourth.refine_selected_seventh_high_fourth_ancestors
    t L n r old

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (old : FifteenSelectedZeroSourceActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenSelectedHighFourthActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s :=
  Actual196FirstGrowingFifteenSelectedHighFourth.refine_fifteen_selected_high_fourth_actual
    t tI L N M V K0 W0 v i h g f e a p c s old

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingFifteenSelectedZeroSourceHistory t L N M V v e a p c) :
    FirstGrowingFifteenSelectedHighFourthHistory t L N M V v e a p c :=
  Actual196FirstGrowingFifteenSelectedHighFourth.refine_first_growing_fifteen_selected_high_fourth
    t L N M V v e a p c old

#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_lower_fifth_high_fourth_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_four_fifth_even_high_fourth_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_selected_seventh_high_fourth_ancestors
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_fifteen_selected_high_fourth_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourth.refine_first_growing_fifteen_selected_high_fourth
