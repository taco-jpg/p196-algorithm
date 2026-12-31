import P196.Actual196FirstGrowingFifteenEThreeSeventeenExcluded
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
open Actual196FirstGrowingFifteenEThreeSeventeenExcluded

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeSeventeenExcluded.incoming_seventeen_terminal_columns
example : ∀ (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat) (a b c d e f g h x y z v0 w n : Nat),
    (FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n) →
    (11≤R) →
    (I 7=10) →
    (I 9=17) →
    (TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9))) →
    (DecimalDigits.carry G (L-8)=1) →
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    16≤I 10 ∧ H 9=16 ∧ G 9=13 ∧ (6≤F 9 ∧ F 9≤7) ∧
      (13≤E 9 ∧ E 9≤16) ∧ C 6=9 ∧ C 7=14 ∧ C 8=8 :=
  Actual196FirstGrowingFifteenEThreeSeventeenExcluded.incoming_seventeen_terminal_columns
#print axioms Actual196FirstGrowingFifteenEThreeSeventeenExcluded.incoming_seventeen_terminal_columns

#check @Actual196FirstGrowingFifteenEThreeSeventeenExcluded.actual_original_seventeen_impossible
example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    (FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) →
    (columnSum i L 7=10) →
    (columnSum s W0 5=8) →
    (columnSum i L 9=17) →
    False :=
  Actual196FirstGrowingFifteenEThreeSeventeenExcluded.actual_original_seventeen_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSeventeenExcluded.actual_original_seventeen_impossible

#check @Actual196FirstGrowingFifteenEThreeSeventeenExcluded.refine_original_without_seventeen
example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    (FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) →
    (columnSum i L 7=10) →
    (columnSum s W0 5=8) →
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenSelectedActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 9≠17 :=
  Actual196FirstGrowingFifteenEThreeSeventeenExcluded.refine_original_without_seventeen
#print axioms Actual196FirstGrowingFifteenEThreeSeventeenExcluded.refine_original_without_seventeen


#check @Actual196FirstGrowingFifteenEThreeSeventeenExcluded.incoming_seventeen_terminal_columns
#check @Actual196FirstGrowingFifteenEThreeSeventeenExcluded.actual_original_seventeen_impossible
#check @Actual196FirstGrowingFifteenEThreeSeventeenExcluded.refine_original_without_seventeen
