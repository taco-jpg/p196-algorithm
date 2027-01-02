import P196.Actual196OriginalTwentyThreeSixteenElevenBufferObstruction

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



set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 26<V)
    (h10 : columnSum c V 10=0)
    (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<23 → columnSum c V j=18)
    (h23 : columnSum c V 23=16) (h24 : columnSum c V 24=11) : False := by
  exact Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_sixteen_eleven_buffer_impossible
    tau W F t V W0 g final c s segment0 same htime hV h10 h11 hblock h23 h24

#check @Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_sixteen_eleven_buffer_impossible
#print axioms Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_sixteen_eleven_buffer_impossible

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
    (run : ∀ m, 16≤m → m<23 → columnSum e L m=9)
    (hEback : carry (columnSum e L) (L-23)=0)
    (hE23 : columnSum e L 23=7) (hE24 : columnSum e L 24=17) : False := by
  exact Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_seven_seventeen_buffer_impossible
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hinside run hEback hE23 hE24

#check @Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_seven_seventeen_buffer_impossible
#print axioms Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_seven_seventeen_buffer_impossible


#check @Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_sixteen_eleven_buffer_impossible
#check @Actual196OriginalTwentyThreeSixteenElevenBufferObstruction.original_twenty_three_seven_seventeen_buffer_impossible
