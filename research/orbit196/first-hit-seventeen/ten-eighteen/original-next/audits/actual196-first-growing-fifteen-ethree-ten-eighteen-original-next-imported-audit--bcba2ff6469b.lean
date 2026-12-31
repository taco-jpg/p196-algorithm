import P196.Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEighteenDownstream
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 8<V) (hc6 : C 6=9) (hc7 : C 7=15)
    (hc8 : C 8=10) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 7=6 ∧ S 6=5 ∧ S 7=7 := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fifteen_ten_next V W C B D R S history hwidth hc6 hc7 hc8 hs5

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=14)
    (hc8 : C 8=17) (hc9 : C 9=2) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 7=1 ∧ R 8=3 ∧ S 6=5 ∧ S 7=2 ∧ S 8=4 := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fourteen_seventeen_two_next V W C B D R S history hwidth hc6 hc7 hc8 hc9 hs5

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum s W0 6=5 ∧
    ((columnSum c V 7=15 ∧ columnSum c V 8=10 ∧
      6≤columnSum c V 9 ∧ columnSum c V 9≤10 ∧ columnSum s W0 7=7) ∨
     (columnSum c V 7=14 ∧ columnSum c V 8=17 ∧ columnSum c V 9=2 ∧
      columnSum s W0 7=2 ∧ columnSum s W0 8=4)) := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.actual_ten_eighteen_original_next t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9

#check @Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fifteen_ten_next
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fifteen_ten_next
#check @Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fourteen_seventeen_two_next
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fourteen_seventeen_two_next
#check @Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.actual_ten_eighteen_original_next
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.actual_ten_eighteen_original_next

#check @Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fifteen_ten_next
#check @Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.original_fourteen_seventeen_two_next
#check @Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext.actual_ten_eighteen_original_next
