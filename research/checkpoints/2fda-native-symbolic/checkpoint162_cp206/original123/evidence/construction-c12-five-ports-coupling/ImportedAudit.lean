import P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hcpos : 1≤C 9) (hi5 : I 9=5)
    (hir1 : DecimalDigits.carry I (L-10)=1)
    (hhr1 : DecimalDigits.carry H (L-10)=1) : False := by
  exact Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_double_reverse_impossible R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hcpos hi5 hir1 hhr1

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hcpos : 1≤C 9) :
    FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    (I 9=5 → DecimalDigits.carry I (L-10)=1 →
      DecimalDigits.carry H (L-10)=0) := by
  exact Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_reverse_restriction R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hcpos

#print Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_double_reverse_impossible
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_double_reverse_impossible
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_double_reverse_impossible
#print Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_reverse_restriction
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_reverse_restriction
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_reverse_restriction

#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_double_reverse_impossible
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling.fifteen_e_three_twelve_five_reverse_restriction
