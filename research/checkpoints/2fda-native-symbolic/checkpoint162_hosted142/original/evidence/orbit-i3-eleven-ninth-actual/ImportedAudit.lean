import P196.Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingSixteenFourteenIncoming
open Actual196FirstGrowingOneSixteenTwelveThreeNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthCoupling
open Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.all true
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
    (hv : v=1) (hi6 : columnSum i L 6=16)
    (hi7 : columnSum i L 7=12) (hi8 : columnSum i L 8=3)
    (hi9 : columnSum i L 9=11) :
    FirstGrowingActualFrame t L N M V v e a p c ∧
    OriginalFifthActualSuccessorHistory t K W s ∧
    FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
    DecimalDigits.carry (columnSum f L) (L-9)=1 ∧
    columnSum f L 8=13 ∧ columnSum e L 8=7 ∧
    2≤columnSum i L 10 :=
  Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.first_growing_one_sixteen_twelve_three_eleven_actual_ports
    t L N M V K W v e a p c s f g h i actual original hi hpI input hv hi6 hi7 hi8 hi9

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveThreeFourteenExcludedHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveThreeElevenNinthHistory
      t L N M V K W v e a p c s :=
  Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.refine_first_growing_one_sixteen_twelve_three_eleven_ninth
    t L N M V K W v e a p c s old

#print Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.first_growing_one_sixteen_twelve_three_eleven_actual_ports
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.first_growing_one_sixteen_twelve_three_eleven_actual_ports
#print Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.refine_first_growing_one_sixteen_twelve_three_eleven_ninth
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.refine_first_growing_one_sixteen_twelve_three_eleven_ninth

#check @Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.first_growing_one_sixteen_twelve_three_eleven_actual_ports
#check @Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.refine_first_growing_one_sixteen_twelve_three_eleven_ninth
