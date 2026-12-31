import P196.Actual196FirstGrowingOneSixteenElevenActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenFourteenActual
open Actual196FirstGrowingOneSixteenElevenCoupling
open Actual196FirstGrowingSixteenElevenIncoming
open Actual196FirstGrowingOneSixteenElevenActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L N M V K W v : Nat) (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hpI : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (input : FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=1) (hi6 : columnSum i L 6=16) (hi7 : columnSum i L 7=11) :
    False := by
  exact Actual196FirstGrowingOneSixteenElevenActual.first_growing_one_sixteen_eleven_actual_successor_impossible t L N M V K W v e a p c s f g h i actual original hi hpI input hv hi6 hi7

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenFourteenExcludedHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenElevenExcludedHistory t L N M V K W v e a p c s := by
  exact Actual196FirstGrowingOneSixteenElevenActual.refine_first_growing_one_sixteen_eleven_excluded t L N M V K W v e a p c s old

#check @Actual196FirstGrowingOneSixteenElevenActual.first_growing_one_sixteen_eleven_actual_successor_impossible
#print axioms Actual196FirstGrowingOneSixteenElevenActual.first_growing_one_sixteen_eleven_actual_successor_impossible

#check @Actual196FirstGrowingOneSixteenElevenActual.refine_first_growing_one_sixteen_eleven_excluded
#print axioms Actual196FirstGrowingOneSixteenElevenActual.refine_first_growing_one_sixteen_eleven_excluded

#check @Actual196FirstGrowingOneSixteenElevenActual.first_growing_one_sixteen_eleven_actual_successor_impossible
#check @Actual196FirstGrowingOneSixteenElevenActual.refine_first_growing_one_sixteen_eleven_excluded
