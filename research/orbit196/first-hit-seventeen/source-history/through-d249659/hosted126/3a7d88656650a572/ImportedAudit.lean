import P196.Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196C2BOneHighSeventhTerminalEight

open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.width 120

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
    (hhr10 : DecimalDigits.carry H (L-10)=0)
    (hgr10 : DecimalDigits.carry G (L-10)=0) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧ C 7=14 ∧ C 8=8 :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.ten_eighteen_double_zero_word R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi7 incoming hi9 hg8 hgr9 hhr10 hgr10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.ten_eighteen_double_zero_word
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.ten_eighteen_double_zero_word

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18)
    (hhr10 : DecimalDigits.carry (columnSum h L) (L-10)=0)
    (hgr10 : DecimalDigits.carry (columnSum g L) (L-10)=0) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧ columnSum c V 7=14 ∧ columnSum c V 8=8 :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hhr10 hgr10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18)
    (hhr10 : DecimalDigits.carry (columnSum h L) (L-10)=0)
    (hgr10 : DecimalDigits.carry (columnSum g L) (L-10)=0) : False :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero_impossible t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hhr10 hgr10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero_impossible
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero_impossible

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 9=18 →
      DecimalDigits.carry (columnSum h L) (L-10)=1 ∨
      DecimalDigits.carry (columnSum g L) (L-10)=1) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_reverse_restriction t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5

#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_reverse_restriction
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_reverse_restriction


#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.ten_eighteen_double_zero_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero
#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_double_zero_impossible
#check @Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero.actual_ten_terminal_eight_eighteen_reverse_restriction
