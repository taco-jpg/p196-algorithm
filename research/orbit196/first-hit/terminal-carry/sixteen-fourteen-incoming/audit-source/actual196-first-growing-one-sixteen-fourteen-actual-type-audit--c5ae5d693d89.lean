import P196.Actual196FirstGrowingOneSixteenFourteenActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingOneSixteenFourteenActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L N M V K W v : Nat) (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hpI : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (input : FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=1) (hi6 : columnSum i L 6=16) (hi7 : columnSum i L 7=14) :
    False := by
  exact Actual196FirstGrowingOneSixteenFourteenActual.first_growing_one_sixteen_fourteen_actual_successor_impossible t L N M V K W v e a p c s f g h i actual original hi hpI input hv hi6 hi7

#check @Actual196FirstGrowingOneSixteenFourteenActual.first_growing_one_sixteen_fourteen_actual_successor_impossible
#print axioms Actual196FirstGrowingOneSixteenFourteenActual.first_growing_one_sixteen_fourteen_actual_successor_impossible

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingActualEighthHistory t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=1) :
    FirstGrowingOneSixteenFourteenExcludedHistory t L N M V K W v e a p c s := by
  exact Actual196FirstGrowingOneSixteenFourteenActual.refine_first_growing_one_sixteen_fourteen_excluded t L N M V K W v e a p c s old original hv

#check @Actual196FirstGrowingOneSixteenFourteenActual.refine_first_growing_one_sixteen_fourteen_excluded
#print axioms Actual196FirstGrowingOneSixteenFourteenActual.refine_first_growing_one_sixteen_fourteen_excluded


#check @Actual196FirstGrowingOneSixteenFourteenActual.first_growing_one_sixteen_fourteen_actual_successor_impossible
#check @Actual196FirstGrowingOneSixteenFourteenActual.refine_first_growing_one_sixteen_fourteen_excluded
