import P196.Actual196FirstGrowingOneSixteenFourteenCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 9≤L) (hi6 : I 6=16) (hi7 : I 7=14) (hi8 : 5≤I 8) :
    False := by
  exact Actual196FirstGrowingOneSixteenFourteenCoupling.one_sixteen_fourteen_full_successor_impossible L N M V W I H G F E A P C B D R S input original hL hi6 hi7 hi8

#check @Actual196FirstGrowingOneSixteenFourteenCoupling.one_sixteen_fourteen_full_successor_impossible
#print axioms Actual196FirstGrowingOneSixteenFourteenCoupling.one_sixteen_fourteen_full_successor_impossible

#check @Actual196FirstGrowingOneSixteenFourteenCoupling.one_sixteen_fourteen_full_successor_impossible
