import P196.Actual196FirstGrowingFifteenEThreeTenEighteenDownstream

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

open Actual196FirstGrowingFifteenEThreeTenEighteenDownstream

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hi9 : I 9=18) (hg8 : G 8=9)
    (hgr9 : DecimalDigits.carry G (L-9)=1)
    (nonzero : DecimalDigits.carry H (L-10)=1 ∨
      DecimalDigits.carry G (L-10)=1) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    ((C 7=15 ∧ C 8=10 ∧ 6≤C 9 ∧ C 9≤10) ∨
     (C 7=14 ∧ C 8=8) ∨
     (C 7=14 ∧ C 8=17 ∧ C 9=2)) := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.ten_eighteen_downstream_word R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi7 incoming hi9 hg8 hgr9 nonzero

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    ((columnSum c V 7=15 ∧ columnSum c V 8=10 ∧
      6≤columnSum c V 9 ∧ columnSum c V 9≤10) ∨
     (columnSum c V 7=14 ∧ columnSum c V 8=17 ∧ columnSum c V 9=2)) := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.actual_ten_terminal_eight_eighteen_downstream t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9

#check @Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.ten_eighteen_downstream_word
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.ten_eighteen_downstream_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.actual_ten_terminal_eight_eighteen_downstream
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.actual_ten_terminal_eight_eighteen_downstream

#check @Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.ten_eighteen_downstream_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.actual_ten_terminal_eight_eighteen_downstream
