import P196.Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar
open Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc8 : C 8=9)
    (hnext : F 9=1 ∧ E 9=4 ∧ A 9=14 ∧ P 9=11 ∧ C 9=9 ∧
      DecimalDigits.carry G (L-10)=0 ∧ DecimalDigits.carry F (L-10)=1) : False := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling.fifteen_e_three_eight_nine_impossible R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n following hc8 hnext

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling.fifteen_e_three_eight_nine_impossible
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling.fifteen_e_three_eight_nine_impossible

#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling.fifteen_e_three_eight_nine_impossible
