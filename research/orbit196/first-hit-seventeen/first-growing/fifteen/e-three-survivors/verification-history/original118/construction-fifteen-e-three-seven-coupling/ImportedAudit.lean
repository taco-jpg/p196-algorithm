import P196.Actual196FirstGrowingFifteenEThreeSevenCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeSevenScalar
open Actual196FirstGrowingFifteenEThreeSevenCoupling

example
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hp : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (hI7 : I 7=11) : I 8≠7 := by
  exact Actual196FirstGrowingFifteenEThreeSevenCoupling.fifteen_e_three_eleven_ninth_not_seven K S L N M V v q j I H G F E A P C a b c d e f g h hp hI7

#print axioms Actual196FirstGrowingFifteenEThreeSevenCoupling.fifteen_e_three_eleven_ninth_not_seven

#check @Actual196FirstGrowingFifteenEThreeSevenCoupling.fifteen_e_three_eleven_ninth_not_seven
