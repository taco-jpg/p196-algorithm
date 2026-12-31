import P196.Actual196FirstGrowingFifteenEThreeEightFollowingCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightCoupling
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (ninth : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hI7 : I 7=11) (hI8 : I 8=8) (hc : C 8=9 ∨ C 8=12) :
    FifteenEThreeEightFollowingFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingCoupling.fifteen_e_three_eight_following_frame R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n ninth hI7 hI8 hc

#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingCoupling.fifteen_e_three_eight_following_frame
#check @Actual196FirstGrowingFifteenEThreeEightFollowingCoupling.fifteen_e_three_eight_following_frame

#check @Actual196FirstGrowingFifteenEThreeEightFollowingCoupling.fifteen_e_three_eight_following_frame
