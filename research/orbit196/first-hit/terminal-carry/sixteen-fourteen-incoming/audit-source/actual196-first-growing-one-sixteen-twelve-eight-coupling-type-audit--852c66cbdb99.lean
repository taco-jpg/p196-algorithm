import P196.Actual196FirstGrowingOneSixteenTwelveEightCoupling
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveEightScalar
open Actual196FirstGrowingOneSixteenTwelveEightCoupling
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveEightCoupling.second_eighth_full_successor
example
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 9≤L) (hi6 : I 6=16) (hi7 : I 7=12) (hi8 : I 8=8) :
    FirstGrowingEighthFrame L N M V 1 I H G F E A P C ∧
    OneOriginalSuccessorFrame V W C B D R S ∧
    H 8=18 ∧ G 8=16 ∧ F 8=13 ∧ E 8=7 ∧ A 8=11 ∧ P 8=6 ∧
    C 8=9 ∧ B 8=9 ∧
    DecimalDigits.carry I (L-9)=1 ∧
    DecimalDigits.carry H (L-9)=0 ∧
    DecimalDigits.carry G (L-9)=0 ∧
    DecimalDigits.carry F (L-9)=1 ∧
    DecimalDigits.carry C (V-9)=1 ∧
    DecimalDigits.carry B (V-9)=1 ∧
    D 6=0 ∧ D 7=0 ∧ D 8=0 ∧
    R 5=12 ∧ R 6=1 ∧ R 7=0 ∧
    S 5=7 ∧ S 6=4 ∧ S 7=1 ∧
    S 8=DecimalDigits.carry D (V-9) ∧ S 8≤1 :=
  Actual196FirstGrowingOneSixteenTwelveEightCoupling.second_eighth_full_successor L N M V W I H G F E A P C B D R S input original hL hi6 hi7 hi8
#print axioms Actual196FirstGrowingOneSixteenTwelveEightCoupling.second_eighth_full_successor

#check @Actual196FirstGrowingOneSixteenTwelveEightCoupling.second_eighth_full_successor
