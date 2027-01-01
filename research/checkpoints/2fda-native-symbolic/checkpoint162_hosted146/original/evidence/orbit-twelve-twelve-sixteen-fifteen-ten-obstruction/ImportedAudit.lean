import P196.Actual196TwelveTwelveSixteenFifteenTenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TwelveTwelveSixteenFifteenTenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_six_six_three_eight_seven_sixth_bound
example
    (t L S : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,6,3,8,7,S]) :
    S≤12 :=
  Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_six_six_three_eight_seven_sixth_bound
    t L S d hL hd hp
#print axioms Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_six_six_three_eight_seven_sixth_bound

#check @Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_twelve_twelve_six_sixteen_fifteen_ten_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,6,16,15,10]) :
    False :=
  Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_twelve_twelve_six_sixteen_fifteen_ten_impossible
    t L d hL hd hp
#print axioms Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_twelve_twelve_six_sixteen_fifteen_ten_impossible

#check @Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_six_six_three_eight_seven_sixth_bound
#check @Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_twelve_twelve_six_sixteen_fifteen_ten_impossible
