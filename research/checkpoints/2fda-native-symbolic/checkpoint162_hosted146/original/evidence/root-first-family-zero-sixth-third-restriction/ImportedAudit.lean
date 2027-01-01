import P196.Actual196FirstFamilyZeroSixthThirdRestriction

open Actual196SixThirteenFirstFamilyZeroSixth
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

open Actual196FirstFamilyZeroSixthThirdRestriction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_three_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[15,0,3]) : False := by
  exact @Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_three_impossible t L d hL hd hp
#print axioms Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_three_impossible

#check @Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_twelve_fourteen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,0,12,14]) : False := by
  exact @Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_twelve_fourteen_impossible t L d hL hd hp
#print axioms Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_twelve_fourteen_impossible

#check @Actual196FirstFamilyZeroSixthThirdRestriction.refine_zero_sixth_upper_third
example
    (t L T : Nat) (d : Nat → Nat)
    (old : ZeroSixthGrowingHistory t L T d) :
    UpperThirdZeroSixthHistory t L T d := by
  exact @Actual196FirstFamilyZeroSixthThirdRestriction.refine_zero_sixth_upper_third t L T d old
#print axioms Actual196FirstFamilyZeroSixthThirdRestriction.refine_zero_sixth_upper_third

#check @Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_three_impossible
#check @Actual196FirstFamilyZeroSixthThirdRestriction.actual_fifteen_zero_twelve_fourteen_impossible
#check @Actual196FirstFamilyZeroSixthThirdRestriction.refine_zero_sixth_upper_third
