import P196.Actual196FirstGrowingFifteenEThreeEightCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightCoupling

example
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hp : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (hI7 : I 7=11) (hI8 : I 8=8) :
    FifteenEThreeEightFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h := by
  exact Actual196FirstGrowingFifteenEThreeEightCoupling.fifteen_e_three_eight_fields K S L N M V v q j I H G F E A P C a b c d e f g h hp hI7 hI8

#print axioms Actual196FirstGrowingFifteenEThreeEightCoupling.fifteen_e_three_eight_fields

#check @Actual196FirstGrowingFifteenEThreeEightCoupling.fifteen_e_three_eight_fields
