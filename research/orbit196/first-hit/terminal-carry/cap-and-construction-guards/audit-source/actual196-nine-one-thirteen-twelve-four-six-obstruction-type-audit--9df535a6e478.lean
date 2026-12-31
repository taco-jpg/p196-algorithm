import P196.Actual196NineOneThirteenTwelveFourSixObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,5,8,2]) : False := by
  exact Actual196NineOneThirteenTwelveFourSixObstruction.actual_two_five_eight_two_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [4,10,16,5,12,2]) : False := by
  exact Actual196NineOneThirteenTwelveFourSixObstruction.actual_four_ten_sixteen_five_twelve_two_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [9,1,13,12,4,6]) : False := by
  exact Actual196NineOneThirteenTwelveFourSixObstruction.actual_nine_one_thirteen_twelve_four_six_impossible t L d hL hd hp

#check @Actual196NineOneThirteenTwelveFourSixObstruction.actual_two_five_eight_two_impossible
#print axioms Actual196NineOneThirteenTwelveFourSixObstruction.actual_two_five_eight_two_impossible

#check @Actual196NineOneThirteenTwelveFourSixObstruction.actual_four_ten_sixteen_five_twelve_two_impossible
#print axioms Actual196NineOneThirteenTwelveFourSixObstruction.actual_four_ten_sixteen_five_twelve_two_impossible

#check @Actual196NineOneThirteenTwelveFourSixObstruction.actual_nine_one_thirteen_twelve_four_six_impossible
#print axioms Actual196NineOneThirteenTwelveFourSixObstruction.actual_nine_one_thirteen_twelve_four_six_impossible

#check @Actual196NineOneThirteenTwelveFourSixObstruction.actual_two_five_eight_two_impossible
#check @Actual196NineOneThirteenTwelveFourSixObstruction.actual_four_ten_sixteen_five_twelve_two_impossible
#check @Actual196NineOneThirteenTwelveFourSixObstruction.actual_nine_one_thirteen_twelve_four_six_impossible
