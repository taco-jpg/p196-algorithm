import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi9 : I 9=7) (her10 : DecimalDigits.carry E (L-10)=0) :
    FifteenEThreeTwelveSevenTenthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling.fifteen_e_three_twelve_seven_tenth_frame R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi9 her10

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling.fifteen_e_three_twelve_seven_tenth_frame
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling.fifteen_e_three_twelve_seven_tenth_frame

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling.fifteen_e_three_twelve_seven_tenth_frame
