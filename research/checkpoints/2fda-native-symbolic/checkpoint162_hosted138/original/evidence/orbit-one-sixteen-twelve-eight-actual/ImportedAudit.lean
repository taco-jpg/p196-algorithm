import P196.Actual196FirstGrowingOneSixteenTwelveEightActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenFourteenActual
open Actual196FirstGrowingOneSixteenElevenActual
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveActual
open Actual196FirstGrowingOneSixteenTwelveEightCoupling
open Actual196FirstGrowingOneSixteenTwelveEightActual
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveEightActual.first_growing_one_sixteen_twelve_eight_actual_successor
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
    (hi7 : columnSum i L 7=12) (hi8 : columnSum i L 8=8) :
    FirstGrowingActualFrame t L N M V v e a p c ∧
    OriginalFifthActualSuccessorHistory t K W s ∧
    FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    columnSum h L 8=18 ∧ columnSum g L 8=16 ∧ columnSum f L 8=13 ∧
    columnSum e L 8=7 ∧ columnSum a N 8=11 ∧ columnSum p M 8=6 ∧
    columnSum c V 8=9 ∧
    DecimalDigits.carry (columnSum i L) (L-9)=1 ∧
    DecimalDigits.carry (columnSum h L) (L-9)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
    DecimalDigits.carry (columnSum f L) (L-9)=1 ∧
    DecimalDigits.carry (columnSum c V) (V-9)=1 ∧
    columnSum s W 5=7 ∧ columnSum s W 6=4 ∧ columnSum s W 7=1 ∧
    columnSum s W 8≤1 :=
  Actual196FirstGrowingOneSixteenTwelveEightActual.first_growing_one_sixteen_twelve_eight_actual_successor t L N M V K W v e a p c s f g h i actual original hi hpI input hv hi6 hi7 hi8
#print axioms Actual196FirstGrowingOneSixteenTwelveEightActual.first_growing_one_sixteen_twelve_eight_actual_successor

#check @Actual196FirstGrowingOneSixteenTwelveEightActual.refine_first_growing_one_sixteen_twelve_eight
example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveRefinedHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveEightHistory t L N M V K W v e a p c s :=
  Actual196FirstGrowingOneSixteenTwelveEightActual.refine_first_growing_one_sixteen_twelve_eight t L N M V K W v e a p c s old
#print axioms Actual196FirstGrowingOneSixteenTwelveEightActual.refine_first_growing_one_sixteen_twelve_eight

#check @Actual196FirstGrowingOneSixteenTwelveEightActual.first_growing_one_sixteen_twelve_eight_actual_successor
#check @Actual196FirstGrowingOneSixteenTwelveEightActual.refine_first_growing_one_sixteen_twelve_eight
