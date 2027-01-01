import P196.Actual196FifteenZeroSevenHighFourthUpperFifthAncestry

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry

#check @Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_sixteen_twelve_zero_seven_ancestry
#print axioms Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_sixteen_twelve_zero_seven_ancestry
#check @Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_fifteen_zero_seven_high_fourth_upper_fifth_ancestry
#print axioms Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_fifteen_zero_seven_high_fourth_upper_fifth_ancestry

example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,12,0,7]) :
    SixteenTwelveZeroSevenActualAncestors t L d :=
  Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_sixteen_twelve_zero_seven_ancestry
    t L d hL hd hp

example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthUpperFifthActualAncestry t L b p d :=
  Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_fifteen_zero_seven_high_fourth_upper_fifth_ancestry
    t L b p d hL hb hpbit hd hp

#check @Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_sixteen_twelve_zero_seven_ancestry
#check @Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_fifteen_zero_seven_high_fourth_upper_fifth_ancestry
