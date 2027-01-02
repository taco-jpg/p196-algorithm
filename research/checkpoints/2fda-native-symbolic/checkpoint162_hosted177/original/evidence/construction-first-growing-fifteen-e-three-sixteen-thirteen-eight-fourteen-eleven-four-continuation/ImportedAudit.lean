import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation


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
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k≤22 ∧ k+1<L ∧
      (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0)
      ∧ (columnSum i L k=14 → k≤22)
      ∧ (columnSum i L k=14 → k=20 ∨ k=22)
      ∧ (columnSum i L k=14 → k=20)
      ∧ (k=22 →
        columnSum i L 22=10 ∧ columnSum h L 22=0 ∧ columnSum g L 22=1 ∧
        columnSum f L 22≤4 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
        columnSum i L 23≤4)
      ∧ (columnSum i L k=14 →
        9≤columnSum i L 21 ∧ columnSum i L 21≤11)
      ∧ (columnSum i L k=14 → columnSum i L 21=10 →
        columnSum i L 22=4 ∧
          (columnSum i L 23=9 ∨ columnSum i L 23=10))
      ∧ (columnSum i L k=14 → columnSum i L 21=10 →
        columnSum i L 23=9)
      ∧ (columnSum i L k=14 →
        columnSum i L 21=9 ∨ columnSum i L 21=11)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        columnSum i L 22=9 ∧ columnSum h L 22=0 ∧
        columnSum g L 22≤1 ∧ columnSum f L 22≤4 ∧
        3≤columnSum e L 22 ∧ columnSum e L 22≤9 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=1)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        9≤columnSum i L 23 ∧ columnSum i L 23≤14 ∧
        columnSum e L 22≤7)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        (columnSum i L 23=14 →
          DecimalDigits.carry (columnSum i L) (L-24)=0) ∧
        columnSum e L 22≤6)
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        columnSum i L 23=14 →
        columnSum e L 22=6 ∧ columnSum h L 23=9 ∧ columnSum g L 23=18 ∧
        (columnSum f L 23=16 ∨ columnSum f L 23=17) ∧
        12≤columnSum e L 23 ∧ columnSum e L 23≤15 ∧
        (columnSum i L 24≤4 ∨ columnSum i L 24=9))
      ∧ (columnSum i L k=14 → columnSum i L 21=11 →
        columnSum i L 23=14 → columnSum i L 24=4 →
        27<L ∧ columnSum i L 25=4 ∧
        DecimalDigits.carry (columnSum i L) (L-26)=1 ∧
        columnSum h L 24=9 ∧ columnSum g L 24=18 ∧
        columnSum f L 23=17 ∧ columnSum e L 23=15 ∧
        columnSum f L 24=18 ∧ columnSum e L 24=18 ∧
        columnSum h L 25=9 ∧ columnSum g L 25=18 ∧
        17≤columnSum f L 25 ∧ 15≤columnSum e L 25 ∧
        9≤columnSum i L 26 ∧ columnSum i L 26≤14) := by
  exact Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation.original_sixteen_thirteen_eight_fourteen_eleven_four_continuation
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation.original_sixteen_thirteen_eight_fourteen_eleven_four_continuation
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation.original_sixteen_thirteen_eight_fourteen_eleven_four_continuation

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenElevenFourContinuation.original_sixteen_thirteen_eight_fourteen_eleven_four_continuation
