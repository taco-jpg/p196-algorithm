import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.refine_fourteen_arm
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    ((j 12=6 ∧ (q 12=1 ∨ q 12=10)) ∨
      (j 12=15 ∧ q 12=9 ∧ DecimalDigits.carry q (K-11)=0 ∧
        DecimalDigits.carry q (K-13)=1)) ∧
    H 12=9 ∧ G 12=9 ∧ F 12=9 ∧ E 12=9 ∧
    A 12=18 ∧ P 12=18 ∧ C 12=18 ∧
    ((I 13=9 ∧ H 13=0 ∧ G 13=1 ∧
      ((F 13=3 ∧ (E 13=7 ∨ E 13=8)) ∨ (F 13=4 ∧ E 13=9))) ∨
    (I 13=10 ∧ H 13=1 ∧ G 13=4 ∧ F 13=9 ∧ E 13=9) ∨
    (I 13=11 ∧ H 13=4 ∧ G 13=9 ∧ F 13=9 ∧ E 13=9) ∨
    (I 13=14 ∧ H 13=9 ∧ G 13=9 ∧ F 13=9 ∧ E 13=9)) :=
  Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.refine_fourteen_arm R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.refine_fourteen_arm

#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.actual_fourteen_arm_fields
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum h L 12=9 ∧ columnSum g L 12=9 ∧
    columnSum f L 12=9 ∧ columnSum e L 12=9 ∧
    columnSum a N 12=18 ∧ columnSum p M 12=18 ∧ columnSum c V 12=18 ∧
    ((columnSum i L 13=9 ∧ columnSum h L 13=0 ∧ columnSum g L 13=1 ∧
      ((columnSum f L 13=3 ∧ (columnSum e L 13=7 ∨ columnSum e L 13=8)) ∨ (columnSum f L 13=4 ∧ columnSum e L 13=9))) ∨
    (columnSum i L 13=10 ∧ columnSum h L 13=1 ∧ columnSum g L 13=4 ∧ columnSum f L 13=9 ∧ columnSum e L 13=9) ∨
    (columnSum i L 13=11 ∧ columnSum h L 13=4 ∧ columnSum g L 13=9 ∧ columnSum f L 13=9 ∧ columnSum e L 13=9) ∨
    (columnSum i L 13=14 ∧ columnSum h L 13=9 ∧ columnSum g L 13=9 ∧ columnSum f L 13=9 ∧ columnSum e L 13=9)) :=
  Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.actual_fourteen_arm_fields t tI L N M V K0 W0 v
    i h g f e a p c s history hi7 hi8 hi9 hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.actual_fourteen_arm_fields

#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.refine_fourteen_arm
#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.actual_fourteen_arm_fields
