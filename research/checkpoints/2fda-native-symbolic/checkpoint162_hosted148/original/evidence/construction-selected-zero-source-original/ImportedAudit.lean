import P196.Actual196FirstGrowingFifteenSelectedZeroSource

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196TwelveTwelveLowerFifthEqualSourceAncestry
open Actual196FirstGrowingFifteenSelectedEqualSource
open Actual196FirstGrowingFifteenSelectedZeroSource

#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_lower_fifth_zero_source_actual
#print axioms Actual196FirstGrowingFifteenSelectedZeroSource.refine_lower_fifth_zero_source_actual
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_four_fifth_even_zero_source_actual
#print axioms Actual196FirstGrowingFifteenSelectedZeroSource.refine_four_fifth_even_zero_source_actual
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_selected_seventh_zero_source_ancestors
#print axioms Actual196FirstGrowingFifteenSelectedZeroSource.refine_selected_seventh_zero_source_ancestors
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_fifteen_selected_zero_source_actual
#print axioms Actual196FirstGrowingFifteenSelectedZeroSource.refine_fifteen_selected_zero_source_actual
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_first_growing_fifteen_selected_zero_source
#print axioms Actual196FirstGrowingFifteenSelectedZeroSource.refine_first_growing_fifteen_selected_zero_source

example
    (t L b : Nat) (d : Nat → Nat)
    (old : LowerFifthEqualSourceActualHistory t L b d) :
    LowerFifthZeroSourceActualHistory t L b d :=
  Actual196FirstGrowingFifteenSelectedZeroSource.refine_lower_fifth_zero_source_actual
    t L b d old

example
    (t L b : Nat) (d : Nat → Nat)
    (old : FourFifthEvenEqualSourceActualHistory t L b d) :
    FourFifthEvenZeroSourceActualHistory t L b d :=
  Actual196FirstGrowingFifteenSelectedZeroSource.refine_four_fifth_even_zero_source_actual
    t L b d old

example
    (t L n : Nat) (r : Nat → Nat)
    (old : SelectedSeventhEqualSourceActualAncestors t L n r) :
    SelectedSeventhZeroSourceActualAncestors t L n r :=
  Actual196FirstGrowingFifteenSelectedZeroSource.refine_selected_seventh_zero_source_ancestors
    t L n r old

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (old : FifteenSelectedEqualSourceActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenSelectedZeroSourceActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s :=
  Actual196FirstGrowingFifteenSelectedZeroSource.refine_fifteen_selected_zero_source_actual
    t tI L N M V K0 W0 v i h g f e a p c s old

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingFifteenSelectedEqualSourceHistory t L N M V v e a p c) :
    FirstGrowingFifteenSelectedZeroSourceHistory t L N M V v e a p c :=
  Actual196FirstGrowingFifteenSelectedZeroSource.refine_first_growing_fifteen_selected_zero_source
    t L N M V v e a p c old

#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_lower_fifth_zero_source_actual
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_four_fifth_even_zero_source_actual
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_selected_seventh_zero_source_ancestors
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_fifteen_selected_zero_source_actual
#check @Actual196FirstGrowingFifteenSelectedZeroSource.refine_first_growing_fifteen_selected_zero_source
