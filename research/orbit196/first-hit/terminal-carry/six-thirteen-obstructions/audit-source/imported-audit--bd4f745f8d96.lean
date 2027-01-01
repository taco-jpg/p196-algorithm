import P196.Actual196SixThirteenFourEvenLowerBitIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveThreeLowFifthObstruction
open Actual196TwelveTwelveUpperFifthSixthObstruction
open Actual196SixThirteenFourEvenLowerBitIncoming
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenFourEvenLowerBitIncoming.actual_six_thirteen_four_even_lower_bit_incoming
example
    (t L b : Nat) (d : Nat → Nat) (hL : 9≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,13,9,7,4,2+4*b]) :
    FourFifthEvenLowerBitActualHistory t L b d := by
  exact @Actual196SixThirteenFourEvenLowerBitIncoming.actual_six_thirteen_four_even_lower_bit_incoming t L b d hL hb hd hp
#print axioms Actual196SixThirteenFourEvenLowerBitIncoming.actual_six_thirteen_four_even_lower_bit_incoming

#check @Actual196SixThirteenFourEvenLowerBitIncoming.actual_six_thirteen_four_even_lower_bit_incoming
