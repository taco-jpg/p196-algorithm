import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero
open Actual196FirstGrowingFifteenEThreeTenEighteenTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
open Actual196C2BOneHighSeventhTerminalEight

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.ten_eighteen_low_successor_tenth_word
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.ten_eighteen_low_successor_tenth_word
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
      DecimalDigits.carry G (L-10)=1)
    (hpositive : 1≤I 10) (hc7 : C 7=14) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    DecimalDigits.carry H (L-10)=0 ∧
    DecimalDigits.carry G (L-10)=1 ∧
    F 9=9 ∧ DecimalDigits.carry F (L-10)=0 ∧
    (I 10=1 ∨ I 10=2 ∨ I 10=4 ∨ I 10=9) := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.ten_eighteen_low_successor_tenth_word
    R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi7 incoming hi9 hg8 hgr9 nonzero hpositive hc7

#check Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_low_successor_tenth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_low_successor_tenth
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum h L) (L-10)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-10)=1 ∧
    columnSum f L 9=9 ∧ DecimalDigits.carry (columnSum f L) (L-10)=0 ∧
    (columnSum i L 10=1 ∨ columnSum i L 10=2 ∨
      columnSum i L 10=4 ∨ columnSum i L 10=9) := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_low_successor_tenth
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7

#check Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_original_next_tenth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_original_next_tenth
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
      columnSum s W0 7=2 ∧ columnSum s W0 8=4 ∧
      DecimalDigits.carry (columnSum h L) (L-10)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-10)=1 ∧
      columnSum f L 9=9 ∧ DecimalDigits.carry (columnSum f L) (L-10)=0 ∧
      (columnSum i L 10=1 ∨ columnSum i L 10=2 ∨
        columnSum i L 10=4 ∨ columnSum i L 10=9))) := by
  exact Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_original_next_tenth
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.ten_eighteen_low_successor_tenth_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_low_successor_tenth
#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth.actual_ten_eighteen_original_next_tenth
