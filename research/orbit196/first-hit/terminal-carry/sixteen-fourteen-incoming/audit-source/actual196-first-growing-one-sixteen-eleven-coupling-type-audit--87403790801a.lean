import P196.Actual196FirstGrowingOneSixteenElevenCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenScalar
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenElevenScalar
open Actual196FirstGrowingOneSixteenElevenCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 9≤L) (hi6 : I 6=16) (hi7 : I 7=11) (hi8 : I 8≤11) :
    False := by
  exact Actual196FirstGrowingOneSixteenElevenCoupling.one_sixteen_eleven_full_successor_impossible L N M V W I H G F E A P C B D R S input original hL hi6 hi7 hi8

#check @Actual196FirstGrowingOneSixteenElevenCoupling.one_sixteen_eleven_full_successor_impossible
#print axioms Actual196FirstGrowingOneSixteenElevenCoupling.one_sixteen_eleven_full_successor_impossible

#check @Actual196FirstGrowingOneSixteenElevenCoupling.one_sixteen_eleven_full_successor_impossible
