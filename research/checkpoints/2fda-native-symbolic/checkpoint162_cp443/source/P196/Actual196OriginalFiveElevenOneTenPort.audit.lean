import P196.Actual196OriginalFiveElevenOneTenPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196OneGrowthFirstHitNine
open Actual196OneGrowthFirstHitWord

open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitNineRunLengthBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


example
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : Actual196C2BOneJZeroFirstGrowingEighthActual.FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=7) (he17 : columnSum e L 17=9)
    (he18 : columnSum e L 18=9) (he19 : columnSum e L 19=9)
    (he20 : columnSum e L 20=9) (hi21 : columnSum i L 21=5)
    (he21 : columnSum e L 21=9) (he22three : columnSum e L 22=3)
    (he23sixteen : columnSum e L 23=16)
    (he24guard : columnSum e L 24=1 ∨ columnSum e L 24=10) :
    DecimalDigits.carry (columnSum p M) (M-25)=1 ∧
    columnSum c V 24=14 ∧ columnSum c V 25≤9 := by
  exact Actual196OriginalFiveElevenOneTenPort.original_five_eleven_one_ten_port
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17 he17 he18 he19 he20 hi21 he21 he22three he23sixteen he24guard

#print axioms Actual196OriginalFiveElevenOneTenPort.original_five_eleven_one_ten_port
