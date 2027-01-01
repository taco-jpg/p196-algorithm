import P196.Actual196FifteenNineSixteenPositiveFourthObstruction

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FifteenNineSixteenPositiveFourthObstruction

#check @Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_nine_eighteen_impossible
#print axioms Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_nine_eighteen_impossible
#check @Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_fourteen_seventeen_large_fourth_impossible
#print axioms Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_fourteen_seventeen_large_fourth_impossible
#check @Actual196FifteenNineSixteenPositiveFourthObstruction.actual_fifteen_nine_sixteen_positive_fourth_impossible
#print axioms Actual196FifteenNineSixteenPositiveFourthObstruction.actual_fifteen_nine_sixteen_positive_fourth_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[7,9,18]) : False :=
  Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_nine_eighteen_impossible
    t L d hL hd hp

example
    (t L C : Nat) (d : Nat → Nat) (hL : 6≤L) (hC : 10≤C)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,14,17,C]) : False :=
  Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_fourteen_seventeen_large_fourth_impossible
    t L C d hL hC hd hp

example
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : 0<B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,9,16,B]) : False :=
  Actual196FifteenNineSixteenPositiveFourthObstruction.actual_fifteen_nine_sixteen_positive_fourth_impossible
    t L B d hL hB hd hp

#check @Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_nine_eighteen_impossible
#check @Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_fourteen_seventeen_large_fourth_impossible
#check @Actual196FifteenNineSixteenPositiveFourthObstruction.actual_fifteen_nine_sixteen_positive_fourth_impossible
