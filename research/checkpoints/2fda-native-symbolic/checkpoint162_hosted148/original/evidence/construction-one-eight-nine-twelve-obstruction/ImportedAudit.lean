import P196.Actual196OneEightNineTwelveObstruction

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred

#check @Actual196OneEightNineTwelveObstruction.actual_one_eight_nine_twelve_impossible
#print axioms Actual196OneEightNineTwelveObstruction.actual_one_eight_nine_twelve_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,8,9,12]) : False :=
  Actual196OneEightNineTwelveObstruction.actual_one_eight_nine_twelve_impossible
    t L d hL hd hp

#check @Actual196OneEightNineTwelveObstruction.actual_one_eight_nine_twelve_impossible
