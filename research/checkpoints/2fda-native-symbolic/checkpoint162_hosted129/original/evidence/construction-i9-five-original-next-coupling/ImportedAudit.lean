import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneOriginalTerminalNextColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling.five_original_successor_next
example : ∀ (V W : Nat)
    (C B D R S : Nat → Nat)
    (_history : OriginalJZeroSuccessorFrame V W C B D R S)
    (_hwidth : 10<V)
    (_hc6 : C 6=9)
    (_hc7 : C 7=9)
    (_hc8 : C 8=12)
    (_hs5 : S 5=7)
    (_hcases : (C 9=6 ∧ (C 10=11 ∨ C 10=12)) ∨
      (C 9=8 ∧ C 10=16) ∨ (C 9=9 ∧ C 10=9))
    (_hnine : C 9=9 →
      DecimalDigits.carry C (V-9)=0 ∧
      DecimalDigits.carry C (V-10)=0 ∧
      DecimalDigits.carry C (V-11)=0),
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 5=3 ∧ R 6=0 ∧ R 7=0 ∧ S 6=3 ∧ S 7=0 ∧
    FiveOriginalTailCases (C 9) (C 10) (R 8) (R 9) (S 8) (S 9) := by
  intro V W C B D R S history hwidth hc6 hc7 hc8 hs5 hcases hnine
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling.five_original_successor_next
    V W C B D R S history hwidth hc6 hc7 hc8 hs5 hcases hnine
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling.five_original_successor_next


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling.five_original_successor_next
