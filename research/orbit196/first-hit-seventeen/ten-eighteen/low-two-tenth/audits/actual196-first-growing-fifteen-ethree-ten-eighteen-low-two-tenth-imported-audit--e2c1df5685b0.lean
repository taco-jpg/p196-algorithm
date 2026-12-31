import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero
open Actual196FirstGrowingFifteenEThreeTenEighteenTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
open Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.original_fourteen_seventeen_large_tenth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.original_fourteen_seventeen_large_tenth
example : ∀ (V W : Nat)
    (C B D R S : Nat → Nat)
    (_history : OriginalJZeroSuccessorFrame V W C B D R S)
    (_hwidth : 10<V)
    (_hc6 : C 6=9)
    (_hc7 : C 7=14)
    (_hc8 : C 8=17)
    (_hc9 : C 9=2)
    (_hc10lo : 10≤C 10)
    (_hc10hi : C 10≤12)
    (_hs5 : S 5=8),
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 8=3 ∧ (R 9=7 ∨ R 9=8) ∧ (S 9=10 ∨ S 9=11) := by
  intro V W C B D R S history hwidth hc6 hc7 hc8 hc9 hc10lo hc10hi hs5
  exact Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.original_fourteen_seventeen_large_tenth V W C B D R S history hwidth hc6 hc7 hc8 hc9 hc10lo hc10hi hs5

#check Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_terminal
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_terminal
example : ∀ (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (_history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (_hi7 : columnSum i L 7=10)
    (_hs5 : columnSum s W0 5=8)
    (_hi9 : columnSum i L 9=18)
    (_hc7 : columnSum c V 7=14)
    (_hi10 : columnSum i L 10=2),
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    7≤columnSum e L 10 ∧ columnSum e L 10≤9 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    10≤columnSum c V 10 ∧ columnSum c V 10≤12 := by
  intro t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10
  exact Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_terminal t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10

#check Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_original_ninth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_original_ninth
example : ∀ (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (_history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (_hi7 : columnSum i L 7=10)
    (_hs5 : columnSum s W0 5=8)
    (_hi9 : columnSum i L 9=18)
    (_hc7 : columnSum c V 7=14)
    (_hi10 : columnSum i L 10=2),
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    7≤columnSum e L 10 ∧ columnSum e L 10≤9 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    10≤columnSum c V 10 ∧ columnSum c V 10≤12 ∧
    (columnSum s W0 9=10 ∨ columnSum s W0 9=11) := by
  intro t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10
  exact Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_original_ninth t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.original_fourteen_seventeen_large_tenth
#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_terminal
#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth.actual_ten_eighteen_low_two_tenth_original_ninth
