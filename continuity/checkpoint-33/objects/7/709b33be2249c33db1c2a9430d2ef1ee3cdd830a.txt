import P196.Actual196FirstGrowingFifteenEThreeEightSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneEarlierFifthSuccessorScalar
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightCoupling
open Actual196FirstGrowingFifteenEThreeEightSuccessor

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 8<V) (hc6 : C 6=9) (hc7 : C 7=9)
    (hc8lo : 9≤C 8) (hc8hi : C 8≤12) :
    C 8=9 ∨ (C 8=12 ∧ S 5=7) := by
  exact Actual196FirstGrowingFifteenEThreeEightSuccessor.original_nine_nine_eighth_cases V W C B D R S history hwidth hc6 hc7 hc8lo hc8hi

example
    (K J L N M V W v : Nat) (q j I H G F E A P C B D R S : Nat → Nat)
    (a b c d e f g h : Nat)
    (ports : FifteenEThreeEightFrame K J L N M V v q j I H G F E A P C
      a b c d e f g h)
    (successors : OriginalJZeroSuccessorFrame V W C B D R S) :
    FifteenEThreeEightFrame K J L N M V v q j I H G F E A P C a b c d e f g h ∧
      OriginalJZeroSuccessorFrame V W C B D R S ∧
      (C 8=9 ∨ (C 8=12 ∧ S 5=7)) := by
  exact Actual196FirstGrowingFifteenEThreeEightSuccessor.fifteen_e_three_eight_successor_cases K J L N M V W v q j I H G F E A P C B D R S a b c d e f g h ports successors

#print axioms Actual196FirstGrowingFifteenEThreeEightSuccessor.original_nine_nine_eighth_cases
#print axioms Actual196FirstGrowingFifteenEThreeEightSuccessor.fifteen_e_three_eight_successor_cases

#check @Actual196FirstGrowingFifteenEThreeEightSuccessor.original_nine_nine_eighth_cases
#check @Actual196FirstGrowingFifteenEThreeEightSuccessor.fifteen_e_three_eight_successor_cases
