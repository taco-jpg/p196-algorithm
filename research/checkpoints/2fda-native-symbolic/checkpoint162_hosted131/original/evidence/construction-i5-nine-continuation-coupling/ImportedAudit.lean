import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc9 : C 9=9) (hc11 : C 11=9) :
    FifteenEThreeTwelveFiveNineContinuationFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n :=
  @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling.fifteen_e_three_twelve_five_consecutive_nine R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hc9 hc11

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling.fifteen_e_three_twelve_five_consecutive_nine
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling.fifteen_e_three_twelve_five_consecutive_nine


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling.fifteen_e_three_twelve_five_consecutive_nine
