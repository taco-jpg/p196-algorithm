import P196.Actual196FirstGrowingFifteenEThreeTenTenAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenTenAncestor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    ∀ (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
      (a b c d e f g h x y z v0 w n : Nat),
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n →
    11≤R → I 7=10 →
    TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)) →
    j 8=8 → q 8≠1 →
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    TenTenAncestorCases c d (I 9) r q R K :=
  @Actual196FirstGrowingFifteenEThreeTenTenAncestor.ten_ten_ancestor_word

#check @Actual196FirstGrowingFifteenEThreeTenTenAncestor.ten_ten_ancestor_word
#print axioms Actual196FirstGrowingFifteenEThreeTenTenAncestor.ten_ten_ancestor_word

example :
    ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s →
    columnSum i L 7=10 →
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_ten_ancestor_actual

#check @Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_ten_ancestor_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_ten_ancestor_actual

example :
    ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s →
    columnSum i L 7=10 → columnSum s W0 5=8 →
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_terminal_eight_ten_ancestor_actual

#check @Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_terminal_eight_ten_ancestor_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_terminal_eight_ten_ancestor_actual

#print Actual196FirstGrowingFifteenEThreeTenTenAncestor.TenTenAncestorCases
#print Actual196FirstGrowingFifteenEThreeTenTenAncestor.FifteenTenTenAncestorActualHistory

#check @Actual196FirstGrowingFifteenEThreeTenTenAncestor.ten_ten_ancestor_word
#check @Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_ten_ancestor_actual
#check @Actual196FirstGrowingFifteenEThreeTenTenAncestor.refine_ten_terminal_eight_ten_ancestor_actual
