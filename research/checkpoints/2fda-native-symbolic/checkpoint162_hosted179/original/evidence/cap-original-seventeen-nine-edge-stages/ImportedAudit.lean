import Lean
import P196.CapActualOriginalSeventeenNineEdgeStages

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitNineRunLengthBound CapActualFirstHitNineRunWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196C2BOneJZeroPositiveBoundaryCoupling Actual196C2BOneSameCOriginalSuccessor
open CapActualFirstHitNineRunTopExitObstruction

open CapActualFirstHitNineRunFortyExitObstruction

open CapActualFirstHitNineRunThirtyEightExitObstruction

open CapActualFirstHitNineRunThirtyFourExitObstruction

open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open CapActualFirstHitNineRunTwentyFourContactObstruction


open CapActualFirstHitNineRunTwentyFourExitObstruction
open Actual196OneGrowthFirstHitPreimage

open CapActualFirstHitNineRunTwentyTwoContactMode

open CapActualFirstHitNineRunTwentyTwoContactObstruction


open CapActualFirstHitNineRunTwentyTwoG12Exclusion

open CapActualFirstHitNineRunTwentyTwoEightContactRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling

open CapActualFirstHitNineRunTwentyTwoEightNextRestriction

open CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion

open CapActualFirstHitNineRunTwentyTwoEightWeightPruning

open CapActualFirstHitNineRunTwentyTwoEightZeroExclusion

open CapActualFirstHitNineRunTwentyTwoEightThreeExclusion

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 18≤j → j≤21 → q j=18)
    (hcase : (q 22=12 ∧ 6≤q 23 ∧ q 23≤7) ∨
      (q 22=13 ∧ q 23=8)) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 21=16 ∧
    ((5≤(iterPairs q L 3).2 22 ∧ (iterPairs q L 3).2 22≤6) ∨
      (iterPairs q L 3).2 22=14) :=
  CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge
    q L ha hL hhead hblock hcase

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 17≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22lo : 12≤q 22) (h22hi : q 22≤13) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 20=18 :=
  CapActualOriginalSeventeenNineEdgeStages.sixteen_twelve_three_step_edge
    q L ha hL hhead hblock h21 h22lo h22hi

#check @CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge
#check @CapActualOriginalSeventeenNineEdgeStages.sixteen_twelve_three_step_edge
#print axioms CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge
#print axioms CapActualOriginalSeventeenNineEdgeStages.sixteen_twelve_three_step_edge

#check @CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge
#check @CapActualOriginalSeventeenNineEdgeStages.sixteen_twelve_three_step_edge
