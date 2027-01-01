import P196.Actual196HighFourthUpperFifthTailRestriction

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
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound

open Actual196HighFourthUpperFifthTailRestriction

#check @Actual196HighFourthUpperFifthTailRestriction.refine_five_fourteen_upper_fifth_tail
#print axioms Actual196HighFourthUpperFifthTailRestriction.refine_five_fourteen_upper_fifth_tail
#check @Actual196HighFourthUpperFifthTailRestriction.refine_sixteen_twelve_high_sixth_ancestors
#print axioms Actual196HighFourthUpperFifthTailRestriction.refine_sixteen_twelve_high_sixth_ancestors
#check @Actual196HighFourthUpperFifthTailRestriction.refine_high_fourth_upper_fifth_tail
#print axioms Actual196HighFourthUpperFifthTailRestriction.refine_high_fourth_upper_fifth_tail
#check @Actual196HighFourthUpperFifthTailRestriction.actual_fifteen_zero_seven_high_fourth_upper_fifth_tail
#print axioms Actual196HighFourthUpperFifthTailRestriction.actual_fifteen_zero_seven_high_fourth_upper_fifth_tail

example
    (t L : Nat) (d : Nat → Nat)
    (old : FiveFourteenIncomingHistory t L d)
    (hL : 6≤L) (hA : 13≤columnSum d L 4)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    FiveFourteenUpperFifthTailIncomingHistory t L d :=
  Actual196HighFourthUpperFifthTailRestriction.refine_five_fourteen_upper_fifth_tail
    t L d old hL hA hp

example
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveZeroSevenActualAncestors t L d)
    (hH : 13≤H)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H]) :
    SixteenTwelveHighSixthActualAncestors t L H d :=
  Actual196HighFourthUpperFifthTailRestriction.refine_sixteen_twelve_high_sixth_ancestors
    t L H d old hH hp

example
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthActualAncestry t L b p d) :
    HighFourthUpperFifthTailHistory t L b p d :=
  Actual196HighFourthUpperFifthTailRestriction.refine_high_fourth_upper_fifth_tail
    t L b p d old

example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthUpperFifthTailHistory t L b p d :=
  Actual196HighFourthUpperFifthTailRestriction.actual_fifteen_zero_seven_high_fourth_upper_fifth_tail
    t L b p d hL hb hpbit hd hp

#check @Actual196HighFourthUpperFifthTailRestriction.refine_five_fourteen_upper_fifth_tail
#check @Actual196HighFourthUpperFifthTailRestriction.refine_sixteen_twelve_high_sixth_ancestors
#check @Actual196HighFourthUpperFifthTailRestriction.refine_high_fourth_upper_fifth_tail
#check @Actual196HighFourthUpperFifthTailRestriction.actual_fifteen_zero_seven_high_fourth_upper_fifth_tail
