import P196.Actual196TwelveTwelveLowerBitUpperFifthAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196ThreeLargeSecondObstruction
open Actual196TwelveTwelveLowerBitUpperFifthAncestry
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_fifteen_nine_sixteen_six_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,9,16,6]) : False := by
  exact @Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_fifteen_nine_sixteen_six_impossible t L d hL hd hp
#print axioms Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_fifteen_nine_sixteen_six_impossible

#check @Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_lower_bit_upper_fifth_incoming
example
    (t L b n : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hb : b<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,13,6+2*b+9*n]) :
    UpperFifthActualIncomingHistory t L b n d := by
  exact @Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_lower_bit_upper_fifth_incoming t L b n d hL hb hn hd hp
#print axioms Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_lower_bit_upper_fifth_incoming

#check @Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_fifteen_nine_sixteen_six_impossible
#check @Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_lower_bit_upper_fifth_incoming
