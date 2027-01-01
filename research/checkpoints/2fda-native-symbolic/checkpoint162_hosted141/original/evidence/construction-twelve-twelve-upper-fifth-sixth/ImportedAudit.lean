import P196.Actual196TwelveTwelveUpperFifthSixthObstruction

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

#check @Actual196TwelveTwelveUpperFifthSixthObstruction.actual_twelve_twelve_upper_fifth_sixth_impossible
example
    (t L D : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hD : 6≤D) (hne : D≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,6,16,13,D]) : False := by
  exact @Actual196TwelveTwelveUpperFifthSixthObstruction.actual_twelve_twelve_upper_fifth_sixth_impossible t L D d hL hD hne hd hp
#print axioms Actual196TwelveTwelveUpperFifthSixthObstruction.actual_twelve_twelve_upper_fifth_sixth_impossible

#check @Actual196TwelveTwelveUpperFifthSixthObstruction.actual_twelve_twelve_upper_fifth_sixth_impossible
