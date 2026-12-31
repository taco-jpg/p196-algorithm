import P196.Actual196FirstGrowingFifteenEThreeTwelveNextPositive

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveNextPositive

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=9) (hc8 : C 8=12) :
    1≤C 9 :=
  @Actual196FirstGrowingFifteenEThreeTwelveNextPositive.original_nine_nine_twelve_next_positive V W C B D R S history hwidth hc6 hc7 hc8

#check @Actual196FirstGrowingFifteenEThreeTwelveNextPositive.original_nine_nine_twelve_next_positive
#print axioms Actual196FirstGrowingFifteenEThreeTwelveNextPositive.original_nine_nine_twelve_next_positive


#check @Actual196FirstGrowingFifteenEThreeTwelveNextPositive.original_nine_nine_twelve_next_positive
