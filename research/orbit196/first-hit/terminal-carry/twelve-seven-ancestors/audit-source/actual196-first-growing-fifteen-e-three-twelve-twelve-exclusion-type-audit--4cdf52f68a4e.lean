import P196.Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.twelve_arm_impossible
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=12) : False :=
  Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.twelve_arm_impossible R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.twelve_arm_impossible

#check @Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.actual_twelve_arm_impossible
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=12) : False :=
  Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.actual_twelve_arm_impossible t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12
#print axioms Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.actual_twelve_arm_impossible


#check @Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.twelve_arm_impossible
#check @Actual196FirstGrowingFifteenEThreeTwelveTwelveExclusion.actual_twelve_arm_impossible
