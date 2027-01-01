import P196.Actual196FirstFamilyZeroSixthUpperHead

open Actual196SixThirteenFirstFamilyZeroSixth
open Actual196FirstFamilyZeroSixthThirdRestriction
open Actual196TwelveTwelveUpperFifthThirdOneAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveTwelveSixteenZeroSeventh

open Actual196FirstFamilyZeroSixthUpperHead
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstFamilyZeroSixthUpperHead.actual_fifteen_zero_twelve_five_ten_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,12,5,10]) : False := by
  exact @Actual196FirstFamilyZeroSixthUpperHead.actual_fifteen_zero_twelve_five_ten_impossible t L d hL hd hp
#print axioms Actual196FirstFamilyZeroSixthUpperHead.actual_fifteen_zero_twelve_five_ten_impossible

#check @Actual196FirstFamilyZeroSixthUpperHead.refine_zero_sixth_upper_head
example
    (t L T : Nat) (d : Nat → Nat)
    (old : UpperThirdZeroSixthHistory t L T d) :
    UpperHeadZeroSixthHistory t L T d := by
  exact @Actual196FirstFamilyZeroSixthUpperHead.refine_zero_sixth_upper_head t L T d old
#print axioms Actual196FirstFamilyZeroSixthUpperHead.refine_zero_sixth_upper_head

#check @Actual196FirstFamilyZeroSixthUpperHead.actual_fifteen_zero_twelve_five_ten_impossible
#check @Actual196FirstFamilyZeroSixthUpperHead.refine_zero_sixth_upper_head
