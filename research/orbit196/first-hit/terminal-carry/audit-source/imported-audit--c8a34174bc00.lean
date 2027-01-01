import P196.Actual196FifteenZeroSevenHighFourthSixthBound

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred

#check @Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_sixth_upper
#print axioms Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_sixth_upper
#check @Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_last_bit_zero
#print axioms Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_last_bit_zero

example
    (t L D : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,5,D]) : D≤12 :=
  Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_sixth_upper
    t L D d hL hd hp

example
    (t L b p : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,5,7+b+9*p]) : p=0 :=
  Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_last_bit_zero
    t L b p d hL hd hp

#check @Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_sixth_upper
#check @Actual196FifteenZeroSevenHighFourthSixthBound.actual_fifteen_zero_seven_high_fourth_last_bit_zero
