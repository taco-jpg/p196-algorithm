import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.refine_fourteen_ten_next
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    j 13=4 ∧ (q 13=3 ∨ q 13=12 ∨ q 13=14) ∧ I 14=5 ∧ j 14=10 :=
  Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.refine_fourteen_ten_next R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12 hi13
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.refine_fourteen_ten_next

#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.actual_fourteen_ten_next
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧ columnSum i L 14=5 :=
  Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.actual_fourteen_ten_next t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.actual_fourteen_ten_next


#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.refine_fourteen_ten_next
#check @Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.actual_fourteen_ten_next
