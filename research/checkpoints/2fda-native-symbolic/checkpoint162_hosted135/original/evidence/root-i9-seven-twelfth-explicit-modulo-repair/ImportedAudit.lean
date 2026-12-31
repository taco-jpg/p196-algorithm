import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.refine_fifteen_e_three_twelve_seven_twelfth
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenElevenFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n :=
  Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.refine_fifteen_e_three_twelve_seven_twelfth

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.fifteen_e_three_twelve_seven_twelfth_actual_fields
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 12=9 ∨ columnSum i L 12=10 ∨
      columnSum i L 12=12 ∨ columnSum i L 12=14) ∧
    7≤columnSum e L 12 ∧ columnSum e L 12≤9 ∧
    columnSum a N 12=columnSum e L 12+9 ∧
    columnSum p M 12=columnSum a N 12 ∧
    columnSum c V 12=columnSum p M 12 ∧
    16≤columnSum c V 12 ∧ columnSum c V 12≤18 :=
  Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.fifteen_e_three_twelve_seven_twelfth_actual_fields t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.fifteen_e_three_twelve_seven_twelfth_actual_fields

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.refine_fifteen_e_three_twelve_seven_twelfth
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth.fifteen_e_three_twelve_seven_twelfth_actual_fields
