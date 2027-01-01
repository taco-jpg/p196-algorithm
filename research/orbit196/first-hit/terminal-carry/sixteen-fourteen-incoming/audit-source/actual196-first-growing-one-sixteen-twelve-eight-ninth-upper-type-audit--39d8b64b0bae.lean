import P196.Actual196FirstGrowingOneSixteenTwelveEightNinthUpper

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveEightTwelveActual
open Actual196FirstGrowingOneSixteenTwelveEightNinthUpper

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (r q j i : Nat → Nat) (R K L M c d x y z v w n : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=16) (hi7 : i 7=12) (hi8 : i 8=8)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n) :
    i 9≤12 :=
  Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.twelve_eight_same_incoming_ninth_upper
    r q j i R K L M c d x y z v w n hq hj hi hM hKL hLM hqmode hjmode hQJ hJI hpJ hpI hi6 hi7 hi8 hhead

example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12)
    (h8 : columnSum i L 8=8) :
    columnSum i L 9≤12 :=
  Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.actual_sixteen_twelve_eight_ninth_upper
    t L i hL hi hp h6 h7 h8

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveEightTwelveExcludedHistory t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveEightSmallNinthHistory t L N M V K W v e a p c s :=
  Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.refine_first_growing_one_sixteen_twelve_eight_small_ninth
    t L N M V K W v e a p c s old

#print Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.twelve_eight_same_incoming_ninth_upper
#print axioms Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.twelve_eight_same_incoming_ninth_upper
#print Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.actual_sixteen_twelve_eight_ninth_upper
#print axioms Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.actual_sixteen_twelve_eight_ninth_upper
#print Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.refine_first_growing_one_sixteen_twelve_eight_small_ninth
#print axioms Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.refine_first_growing_one_sixteen_twelve_eight_small_ninth

#check @Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.twelve_eight_same_incoming_ninth_upper
#check @Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.actual_sixteen_twelve_eight_ninth_upper
#check @Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.refine_first_growing_one_sixteen_twelve_eight_small_ninth
