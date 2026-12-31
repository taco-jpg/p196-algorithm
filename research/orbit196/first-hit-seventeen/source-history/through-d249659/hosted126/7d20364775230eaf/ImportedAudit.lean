import P196.Actual196FirstGrowingFifteenEThreeTenOneAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming

open Actual196FirstGrowingFifteenEThreeTenOneAncestor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hR : 10≤R) (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hq8 : q 8=1) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    TenOneAncestorCases c d (q 9) (j 9) (DecimalDigits.carry q (K-9)) := by
  exact Actual196FirstGrowingFifteenEThreeTenOneAncestor.ten_one_ancestor_word R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hR hi7 incoming hq8

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) :
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenTenOneAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_one_ancestor_actual t tI L N M V K0 W0 v i h g f e a p c s history hi7

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenTenOneAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_terminal_eight_one_ancestor_actual t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5

#print Actual196FirstGrowingFifteenEThreeTenOneAncestor.ten_one_ancestor_word
#print axioms Actual196FirstGrowingFifteenEThreeTenOneAncestor.ten_one_ancestor_word
#check @Actual196FirstGrowingFifteenEThreeTenOneAncestor.ten_one_ancestor_word
#print Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_one_ancestor_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_one_ancestor_actual
#check @Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_one_ancestor_actual
#print Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_terminal_eight_one_ancestor_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_terminal_eight_one_ancestor_actual
#check @Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_terminal_eight_one_ancestor_actual

#check @Actual196FirstGrowingFifteenEThreeTenOneAncestor.ten_one_ancestor_word
#check @Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_one_ancestor_actual
#check @Actual196FirstGrowingFifteenEThreeTenOneAncestor.refine_ten_terminal_eight_one_ancestor_actual
