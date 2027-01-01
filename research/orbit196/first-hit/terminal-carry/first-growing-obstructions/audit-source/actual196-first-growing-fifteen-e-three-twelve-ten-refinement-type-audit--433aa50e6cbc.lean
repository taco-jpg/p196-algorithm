import P196.Actual196FirstGrowingFifteenEThreeTwelveTenRefinement
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveTenRefinement
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.refine_ten_arm
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=10) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    j 12=11 ∧ H 12=0 ∧ G 12=1 ∧
    ((I 13=1 ∧ F 12=3 ∧ E 12=8) ∨ (I 13=2 ∧ F 12=4 ∧ E 12=9)) :=
  Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.refine_ten_arm R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.refine_ten_arm

#check @Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.actual_ten_arm_fields
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum h L 12=0 ∧ columnSum g L 12=1 ∧
    ((columnSum i L 13=1 ∧ columnSum f L 12=3 ∧ columnSum e L 12=8) ∨
     (columnSum i L 13=2 ∧ columnSum f L 12=4 ∧ columnSum e L 12=9)) :=
  Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.actual_ten_arm_fields t tI L N M V K0 W0 v
    i h g f e a p c s history hi7 hi8 hi9 hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.actual_ten_arm_fields

#check @Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.refine_ten_arm
#check @Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.actual_ten_arm_fields
