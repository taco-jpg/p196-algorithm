import P196.Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenTenAncestor
open Actual196FirstGrowingFifteenEThreeTenTenSeventeenExcluded
open Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.zero_zero_seventeen_terminal_columns
example : ∀ (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat) (a b c d e f g h x y z v0 w n : Nat),
    (FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n) →
    (11≤R) →
    (I 7=10) →
    (I 9=17) →
    (TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9))) →
    (TenTenAncestorCases c d (I 9) r q R K) →
    (j 8=8) →
    (c=0) →
    (d=0) →
    (q 9=17) →
    (DecimalDigits.carry G (L-8)=1) →
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    ((q 10=0 ∧ j 10=8 ∧ I 10=17) ∨
     (q 10=1 ∧ j 10=9 ∧ I 10=18) ∨
     (q 10=9 ∧ j 10=7 ∧ I 10=16)) ∧
    H 9=16 ∧ G 9=13 ∧ (6≤F 9 ∧ F 9≤7) ∧
      (13≤E 9 ∧ E 9≤16) ∧ C 6=9 ∧ C 7=14 ∧ C 8=8 :=
  Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.zero_zero_seventeen_terminal_columns
#print axioms Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.zero_zero_seventeen_terminal_columns

#check @Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_ten_selected_actual
example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    (FifteenTenTenZeroBackActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) →
    (columnSum i L 7=10) →
    (columnSum s W0 5=8) →
    FifteenTenTenZeroBackActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenSelectedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_ten_selected_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_ten_selected_actual

#check @Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_terminal_eight_selected_actual
example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    (FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) →
    (columnSum i L 7=10) →
    (columnSum s W0 5=8) →
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenSelectedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_terminal_eight_selected_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_terminal_eight_selected_actual

#print Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.FifteenTenTenSelectedActualHistory

#check @Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.zero_zero_seventeen_terminal_columns
#check @Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_ten_selected_actual
#check @Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.refine_ten_terminal_eight_selected_actual
