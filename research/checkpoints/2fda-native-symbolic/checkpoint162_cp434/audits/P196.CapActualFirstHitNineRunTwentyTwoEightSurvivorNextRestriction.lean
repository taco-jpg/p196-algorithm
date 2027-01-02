import P196.CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction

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
open CapActualOriginalSeventeenNineNonhighBufferObstruction
open CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion
open CapActualFirstHitNineRunTwentyTwoEightSurvivorRows
open CapActualOriginalSeventeenSixteenHighBufferObstruction
open CapActualOriginalSeventeenSixteenNineBufferObstruction
open CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hinside : 24<L)
    (run : ∀ m, 16≤m → m<22 → columnSum e L m=9)
    (hE22 : columnSum e L 22=8)
    (hEback : carry (columnSum e L) (L-22)=0)
    (hE23 : columnSum e L 23=1 ∨ columnSum e L 23=9 ∨ columnSum e L 23=10)
    (hbad : columnSum e L 24=18 ∨
      (columnSum e L 23=9 ∧ (columnSum e L 24=11 ∨ columnSum e L 24=17))) : False :=
  CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_eight_survivor_next_impossible
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hinside run hE22 hEback hE23 hbad

example
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    OriginalNineRunTwentyTwoEightSurvivorNextHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s :=
  CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_nine_run_twenty_two_eight_survivor_next
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13

#check @CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_eight_survivor_next_impossible
#check @CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_nine_run_twenty_two_eight_survivor_next

#print axioms CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_eight_survivor_next_impossible
#print axioms CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_nine_run_twenty_two_eight_survivor_next
