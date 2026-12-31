import P196.Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightCoupling
open Actual196FirstGrowingFifteenEThreeEightSuccessor
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor

example
    (V W : Nat) (C B D T U : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D T U)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=9) (hc8 : C 8=9)
    (hc9lo : 9≤C 9) (hc9hi : C 9≤11) : C 9=9 := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.original_nine_nine_nine_following V W C B D T U history hwidth hc6 hc7 hc8 hc9lo hc9hi

example
    (R K S L N M V W v : Nat) (r q j I H G F E A P C B D T U : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (successors : OriginalJZeroSuccessorFrame V W C B D T U) :
    FifteenEThreeEightFollowingSuccessorFrame R K S L N M V W v
      r q j I H G F E A P C B D T U a b c d e f g h x y z v0 w n := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.fifteen_e_three_eight_following_successor_frame R K S L N M V W v r q j I H G F E A P C B D T U a b c d e f g h x y z v0 w n following successors

#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.original_nine_nine_nine_following
#check @Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.original_nine_nine_nine_following
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.fifteen_e_three_eight_following_successor_frame
#check @Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.fifteen_e_three_eight_following_successor_frame

#check @Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.original_nine_nine_nine_following
#check @Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor.fifteen_e_three_eight_following_successor_frame
