import P196.Actual196TwelveTwelveSixteenZeroSeventh

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveTwelveSixteenZeroSeventh.actual_twelve_twelve_six_sixteen_twelve_six_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,6,0]) : False := by
  exact @Actual196TwelveTwelveSixteenZeroSeventh.actual_twelve_twelve_six_sixteen_twelve_six_zero_impossible t L d hL hd hp
#print axioms Actual196TwelveTwelveSixteenZeroSeventh.actual_twelve_twelve_six_sixteen_twelve_six_zero_impossible

#check @Actual196TwelveTwelveSixteenZeroSeventh.actual_twelve_twelve_six_sixteen_twelve_six_zero_impossible
