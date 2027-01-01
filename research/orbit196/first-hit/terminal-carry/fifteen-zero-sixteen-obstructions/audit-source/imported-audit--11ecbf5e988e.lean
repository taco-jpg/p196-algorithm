import P196.Actual196FifteenZeroSixteenLowReturnObstruction

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred

#check @Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_four_impossible
#print axioms Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_four_impossible
#check @Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_five_seven_impossible
#print axioms Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_five_seven_impossible

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,0,15,4]) : False :=
  Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_four_impossible
    t L d hL hd hp

example (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,0,15,5,7]) : False :=
  Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_five_seven_impossible
    t L d hL hd hp

#check @Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_four_impossible
#check @Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_five_seven_impossible
