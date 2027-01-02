import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion

namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.notation false

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10)
    (hi16 : I 16=13) (hi17 : I 17=9) (hi18 : I 18=6) : False := by
  exact @Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.sixteen_thirteen_nine_six_impossible R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hi17 hi18

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.sixteen_thirteen_nine_six_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.sixteen_thirteen_nine_six_impossible

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10)
    (hi16 : columnSum i L 16=13) (hi17 : columnSum i L 17=9) (hi18 : columnSum i L 18=6) : False := by
  exact @Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.actual_sixteen_thirteen_nine_six_impossible t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16 hi17 hi18

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.actual_sixteen_thirteen_nine_six_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.actual_sixteen_thirteen_nine_six_impossible

end Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.sixteen_thirteen_nine_six_impossible
#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenNineSixExclusion.actual_sixteen_thirteen_nine_six_impossible
