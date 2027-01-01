import P196.Actual196OneEightFourteenFourteenFifthBound

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred

#check @Actual196OneEightFourteenFourteenFifthBound.actual_one_eight_fourteen_fourteen_fifth_lower
#print axioms Actual196OneEightFourteenFourteenFifthBound.actual_one_eight_fourteen_fourteen_fifth_lower

example
    (t L F : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,8,14,14,F]) : 6≤F :=
  Actual196OneEightFourteenFourteenFifthBound.actual_one_eight_fourteen_fourteen_fifth_lower
    t L F d hL hd hp

#check @Actual196OneEightFourteenFourteenFifthBound.actual_one_eight_fourteen_fourteen_fifth_lower
