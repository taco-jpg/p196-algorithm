import P196.Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenFourteenActual
open Actual196FirstGrowingOneSixteenElevenActual
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveActual
open Actual196FirstGrowingOneSixteenTwelveThreeNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.first_growing_one_sixteen_twelve_three_fourteen_actual_impossible
example
    (t L N M V K W v : Nat) (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hpI : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (input : FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=1) (hi6 : columnSum i L 6=16)
    (hi7 : columnSum i L 7=12) (hi8 : columnSum i L 8=3)
    (hi9 : columnSum i L 9=14) : False :=
  Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.first_growing_one_sixteen_twelve_three_fourteen_actual_impossible t L N M V K W v e a p c s f g h i actual original hi hpI input hv hi6 hi7 hi8 hi9
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.first_growing_one_sixteen_twelve_three_fourteen_actual_impossible

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.refine_first_growing_one_sixteen_twelve_three_fourteen_excluded
example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveThreeNinthHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveThreeFourteenExcludedHistory
      t L N M V K W v e a p c s :=
  Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.refine_first_growing_one_sixteen_twelve_three_fourteen_excluded t L N M V K W v e a p c s old
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.refine_first_growing_one_sixteen_twelve_three_fourteen_excluded

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.first_growing_one_sixteen_twelve_three_fourteen_actual_impossible
#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.refine_first_growing_one_sixteen_twelve_three_fourteen_excluded
