import P196.Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingSixteenFourteenIncoming
open Actual196FirstGrowingOneSixteenTwelveThreeNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling
open Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.first_growing_one_sixteen_twelve_three_actual_tenth_guards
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
    (hi9upper : columnSum i L 9≤13) :
    FirstGrowingActualFrame t L N M V v e a p c ∧
    OriginalFifthActualSuccessorHistory t K W s ∧
    FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    12≤L ∧ 2≤columnSum i L 10 ∧ columnSum i L 10≤columnSum i L 9 ∧
    (DecimalDigits.carry (columnSum i L) (L-10)=0 ∨
      DecimalDigits.carry (columnSum h L) (L-10)=0) ∧
    (DecimalDigits.carry (columnSum i L) (L-10)=0 →
      DecimalDigits.carry (columnSum h L) (L-10)=0 →
      DecimalDigits.carry (columnSum g L) (L-10)=1) :=
  Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.first_growing_one_sixteen_twelve_three_actual_tenth_guards t L N M V K W v e a p c s f g h i actual original hi hpI input hv hi6 hi7 hi8 hi9upper
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.first_growing_one_sixteen_twelve_three_actual_tenth_guards

#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.refine_first_growing_one_sixteen_twelve_three_high_ninth
example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveThreeElevenNinthHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveThreeHighNinthHistory
      t L N M V K W v e a p c s :=
  Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.refine_first_growing_one_sixteen_twelve_three_high_ninth t L N M V K W v e a p c s old
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.refine_first_growing_one_sixteen_twelve_three_high_ninth

#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.first_growing_one_sixteen_twelve_three_actual_tenth_guards
#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.refine_first_growing_one_sixteen_twelve_three_high_ninth
