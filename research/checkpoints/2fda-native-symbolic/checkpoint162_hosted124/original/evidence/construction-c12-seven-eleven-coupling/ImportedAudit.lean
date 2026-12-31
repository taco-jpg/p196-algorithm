import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTenthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n) :
    FifteenEThreeTwelveSevenElevenFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling.fifteen_e_three_twelve_seven_eleven_frame R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling.fifteen_e_three_twelve_seven_eleven_frame
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling.fifteen_e_three_twelve_seven_eleven_frame

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling.fifteen_e_three_twelve_seven_eleven_frame
