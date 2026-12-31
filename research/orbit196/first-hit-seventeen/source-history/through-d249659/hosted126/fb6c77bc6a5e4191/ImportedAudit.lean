import P196.Actual196FirstGrowingFifteenEThreeTenEighteenBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    ∀ (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
      (a b c d e f g h x y z v0 w n : Nat),
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n →
    I 7=10 →
    TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)) →
    I 9=18 →
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    j 8=8 ∧ j 9=9 ∧ DecimalDigits.carry j 10=0 ∧
    DecimalDigits.carry j (S-10)=1 ∧
    DecimalDigits.carry I (L-10)=0 ∧ I 10≤9 ∧ H 9=17 ∧
    G 9=14+DecimalDigits.carry H (L-10) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.ten_eighteen_boundary_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.ten_eighteen_boundary_word
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.ten_eighteen_boundary_word

example :
    ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s →
    columnSum i L 7=10 →
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    (columnSum i L 9=18 →
      DecimalDigits.carry (columnSum i L) (L-10)=0 ∧
      columnSum i L 10≤9 ∧ columnSum h L 9=17 ∧
      columnSum g L 9=14+DecimalDigits.carry (columnSum h L) (L-10)) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_eighteen_boundary_actual
#check @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_eighteen_boundary_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_eighteen_boundary_actual

example :
    ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat),
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s →
    columnSum i L 7=10 → columnSum s W0 5=8 →
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    (columnSum i L 9=18 →
      DecimalDigits.carry (columnSum i L) (L-10)=0 ∧
      columnSum i L 10≤9 ∧ columnSum h L 9=17 ∧
      columnSum g L 9=14+DecimalDigits.carry (columnSum h L) (L-10)) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_terminal_eight_eighteen_boundary_actual
#check @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_terminal_eight_eighteen_boundary_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_terminal_eight_eighteen_boundary_actual

#check @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.ten_eighteen_boundary_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_eighteen_boundary_actual
#check @Actual196FirstGrowingFifteenEThreeTenEighteenBoundary.refine_ten_terminal_eight_eighteen_boundary_actual
