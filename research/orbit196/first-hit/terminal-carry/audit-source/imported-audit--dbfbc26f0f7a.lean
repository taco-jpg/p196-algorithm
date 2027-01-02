import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.sixteen_thirteen_four_impossible
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10)
    (hi16 : I 16=13) (hi17 : I 17=4) : False :=
  Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.sixteen_thirteen_four_impossible R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hi17

#print Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.sixteen_thirteen_four_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.sixteen_thirteen_four_impossible

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.actual_sixteen_thirteen_four_impossible
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10)
    (hi16 : columnSum i L 16=13) (hi17 : columnSum i L 17=4) : False :=
  Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.actual_sixteen_thirteen_four_impossible t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16 hi17

#print Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.actual_sixteen_thirteen_four_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.actual_sixteen_thirteen_four_impossible


#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.sixteen_thirteen_four_impossible
#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.actual_sixteen_thirteen_four_impossible
