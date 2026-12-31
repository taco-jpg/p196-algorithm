import P196.Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi9 : I 9=4) : False :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_four_impossible R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi9

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n) :
    I 9=5 ∨ I 9=7 :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_five_or_seven R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history

#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_four_impossible
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_four_impossible
#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_five_or_seven
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_five_or_seven

#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_four_impossible
#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling.fifteen_e_three_twelve_five_or_seven
