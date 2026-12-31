import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling.fifteen_e_three_twelve_five_upper_reverse_downstream
example : ∀ (R K S L N M V v : Nat)
    (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (_history : FifteenEThreeTwelveFiveEleventhFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n),
    FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  intro R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling.fifteen_e_three_twelve_five_upper_reverse_downstream
    R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling.fifteen_e_three_twelve_five_upper_reverse_downstream


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling.fifteen_e_three_twelve_five_upper_reverse_downstream
