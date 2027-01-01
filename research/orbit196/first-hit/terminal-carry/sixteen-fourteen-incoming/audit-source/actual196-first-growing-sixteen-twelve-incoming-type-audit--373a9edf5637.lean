import P196.Actual196FirstGrowingSixteenTwelveIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196FirstGrowingSixteenTwelveIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12) :
    columnSum i L 8≤12 := by
  exact Actual196FirstGrowingSixteenTwelveIncoming.actual_sixteen_twelve_eighth_at_most_twelve t L i hL hi hp h6 h7

#check @Actual196FirstGrowingSixteenTwelveIncoming.actual_sixteen_twelve_eighth_at_most_twelve
#print axioms Actual196FirstGrowingSixteenTwelveIncoming.actual_sixteen_twelve_eighth_at_most_twelve

#check @Actual196FirstGrowingSixteenTwelveIncoming.actual_sixteen_twelve_eighth_at_most_twelve
