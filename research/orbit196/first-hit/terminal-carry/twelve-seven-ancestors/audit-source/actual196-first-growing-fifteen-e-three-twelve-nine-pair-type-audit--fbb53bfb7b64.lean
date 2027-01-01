import P196.Actual196FirstGrowingFifteenEThreeTwelveNinePair
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveNinePair

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveNinePair.refine_fifteen_e_three_twelve_nine_pair
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=9) :
    FifteenEThreeTwelveNinePairFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n :=
  Actual196FirstGrowingFifteenEThreeTwelveNinePair.refine_fifteen_e_three_twelve_nine_pair R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveNinePair.refine_fifteen_e_three_twelve_nine_pair

#check @Actual196FirstGrowingFifteenEThreeTwelveNinePair.fifteen_e_three_twelve_nine_pair_actual_fields
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=9) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 13=9 ∧ columnSum h L 13=9 ∧
    columnSum g L 13=9 ∧ columnSum f L 13=9 ∧
    columnSum e L 13=9 ∧ columnSum a N 13=18 ∧
    columnSum p M 13=18 ∧ columnSum c V 13=18 :=
  Actual196FirstGrowingFifteenEThreeTwelveNinePair.fifteen_e_three_twelve_nine_pair_actual_fields t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveNinePair.fifteen_e_three_twelve_nine_pair_actual_fields


#check @Actual196FirstGrowingFifteenEThreeTwelveNinePair.refine_fifteen_e_three_twelve_nine_pair
#check @Actual196FirstGrowingFifteenEThreeTwelveNinePair.fifteen_e_three_twelve_nine_pair_actual_fields
