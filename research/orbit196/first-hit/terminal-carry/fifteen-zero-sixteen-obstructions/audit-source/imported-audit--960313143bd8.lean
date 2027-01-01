import P196.Actual196FifteenZeroSixteenSixNineObstruction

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
open Actual196TwelveTwelveLowerBitUpperFifthAncestry
open Actual196FifteenZeroSixteenLowReturnObstruction
open Actual196FifteenZeroSixteenSixNineObstruction

#check @Actual196FifteenZeroSixteenSixNineObstruction.actual_fifteen_zero_sixteen_six_nine_impossible
#print axioms Actual196FifteenZeroSixteenSixNineObstruction.actual_fifteen_zero_sixteen_six_nine_impossible
#check @Actual196FifteenZeroSixteenSixNineObstruction.upper_fifth_actual_incoming_impossible
#print axioms Actual196FifteenZeroSixteenSixNineObstruction.upper_fifth_actual_incoming_impossible
#check @Actual196FifteenZeroSixteenSixNineObstruction.actual_twelve_twelve_upper_fifth_impossible
#print axioms Actual196FifteenZeroSixteenSixNineObstruction.actual_twelve_twelve_upper_fifth_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,16,6,9]) : False :=
  Actual196FifteenZeroSixteenSixNineObstruction.actual_fifteen_zero_sixteen_six_nine_impossible
    t L d hL hd hp

example
    (t L b n : Nat) (d : Nat → Nat)
    (old : UpperFifthActualIncomingHistory t L b n d) : False :=
  Actual196FifteenZeroSixteenSixNineObstruction.upper_fifth_actual_incoming_impossible
    t L b n d old

example
    (t L b n : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hb : b<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,13,6+2*b+9*n]) :
    False :=
  Actual196FifteenZeroSixteenSixNineObstruction.actual_twelve_twelve_upper_fifth_impossible
    t L b n d hL hb hn hd hp

#check @Actual196FifteenZeroSixteenSixNineObstruction.actual_fifteen_zero_sixteen_six_nine_impossible
#check @Actual196FifteenZeroSixteenSixNineObstruction.upper_fifth_actual_incoming_impossible
#check @Actual196FifteenZeroSixteenSixNineObstruction.actual_twelve_twelve_upper_fifth_impossible
