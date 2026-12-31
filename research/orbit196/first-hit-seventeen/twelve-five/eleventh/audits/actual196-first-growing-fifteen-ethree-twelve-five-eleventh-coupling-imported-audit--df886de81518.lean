import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling.fifteen_e_three_twelve_five_upper_reverse_eleventh
example : ∀ (R K S L N M V v : Nat)
    (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (_history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (_hcpos : 1≤C 9)
    (_hi5 : I 9=5)
    (_hir1 : DecimalDigits.carry I (L-10)=1),
    FifteenEThreeTwelveFiveEleventhFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  intro R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hcpos hi5 hir1
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling.fifteen_e_three_twelve_five_upper_reverse_eleventh
    R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hcpos hi5 hir1
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling.fifteen_e_three_twelve_five_upper_reverse_eleventh

#print Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling.FifteenEThreeTwelveFiveEleventhFrame

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling.fifteen_e_three_twelve_five_upper_reverse_eleventh
