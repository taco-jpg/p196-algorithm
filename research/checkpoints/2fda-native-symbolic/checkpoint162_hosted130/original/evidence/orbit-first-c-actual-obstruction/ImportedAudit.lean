import P196.Actual196TwoEightSevenTwoThreeElevenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthSurvivor
open Actual196TwoEightSevenTwoThreeElevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (x : Nat → Nat)
    (hL : 6≤L) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[2,8,7,2,3,11]) : False := by
  exact Actual196TwoEightSevenTwoThreeElevenObstruction.actual_two_eight_seven_two_three_eleven_impossible t L x hL hx hp

example
    (t L : Nat) (x : Nat → Nat)
    (old : FourSixteenFourteenZeroSixthEarlierHistory t L x) : False := by
  exact Actual196TwoEightSevenTwoThreeElevenObstruction.four_sixteen_fourteen_zero_sixth_history_impossible t L x old

#print Actual196TwoEightSevenTwoThreeElevenObstruction.actual_two_eight_seven_two_three_eleven_impossible
#print axioms Actual196TwoEightSevenTwoThreeElevenObstruction.actual_two_eight_seven_two_three_eleven_impossible
#check @Actual196TwoEightSevenTwoThreeElevenObstruction.actual_two_eight_seven_two_three_eleven_impossible
#print Actual196TwoEightSevenTwoThreeElevenObstruction.four_sixteen_fourteen_zero_sixth_history_impossible
#print axioms Actual196TwoEightSevenTwoThreeElevenObstruction.four_sixteen_fourteen_zero_sixth_history_impossible
#check @Actual196TwoEightSevenTwoThreeElevenObstruction.four_sixteen_fourteen_zero_sixth_history_impossible

#check @Actual196TwoEightSevenTwoThreeElevenObstruction.actual_two_eight_seven_two_three_eleven_impossible
#check @Actual196TwoEightSevenTwoThreeElevenObstruction.four_sixteen_fourteen_zero_sixth_history_impossible
