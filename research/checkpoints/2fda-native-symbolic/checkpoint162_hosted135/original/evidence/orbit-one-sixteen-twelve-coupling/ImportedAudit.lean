import P196.Actual196FirstGrowingOneSixteenTwelveCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenScalar
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 9≤L) (hi6 : I 6=16) (hi7 : I 7=12) (hi8 : I 8≤12) :
    TwelveSeventhCases (H 7) (G 7) (F 7) (E 7) (A 7) (P 7) (C 7) (B 7)
      (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
      (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
      (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
      (DecimalDigits.carry C (V-8)) (DecimalDigits.carry B (V-8)) ∧
    DecimalDigits.carry I (L-8)=0 ∧
    ((I 8=3 ∧ DecimalDigits.carry H (L-8)=0 ∧ F 7=4 ∧ E 7=9) ∨
     (I 8=8 ∧ DecimalDigits.carry H (L-8)=1 ∧ F 7=6 ∧ E 7=13)) := by
  exact Actual196FirstGrowingOneSixteenTwelveCoupling.one_sixteen_twelve_full_successor_cases L N M V W I H G F E A P C B D R S input original hL hi6 hi7 hi8

#check @Actual196FirstGrowingOneSixteenTwelveCoupling.one_sixteen_twelve_full_successor_cases
#print axioms Actual196FirstGrowingOneSixteenTwelveCoupling.one_sixteen_twelve_full_successor_cases

#check @Actual196FirstGrowingOneSixteenTwelveCoupling.one_sixteen_twelve_full_successor_cases
