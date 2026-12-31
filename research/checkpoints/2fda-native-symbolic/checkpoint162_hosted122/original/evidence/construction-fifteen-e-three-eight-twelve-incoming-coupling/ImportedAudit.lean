import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc8 : C 8=12) :
    FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling.fifteen_e_three_eight_twelve_incoming_frame R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n following hc8

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling.fifteen_e_three_eight_twelve_incoming_frame
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling.fifteen_e_three_eight_twelve_incoming_frame

#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling.fifteen_e_three_eight_twelve_incoming_frame
