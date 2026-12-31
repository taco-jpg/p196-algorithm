import P196.Actual196FirstGrowingFifteenEThreeTenEighteenTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

open Actual196FirstGrowingFifteenEThreeTenEighteenTenth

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
    (hi9 : I 9=18) (hi10 : I 10=0) :
    DecimalDigits.carry H (L-10)=0 ∧ DecimalDigits.carry G (L-10)=0 :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.ten_eighteen_zero_tenth_ports R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi7 incoming hi9 hi10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.ten_eighteen_zero_tenth_ports
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenTenth.ten_eighteen_zero_tenth_ports

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hi10 : columnSum i L 10=0) : False :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_zero_tenth_impossible t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hi10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_zero_tenth_impossible
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_zero_tenth_impossible

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 9=18 → 1≤columnSum i L 10 ∧ columnSum i L 10≤9) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_tenth_bounds t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5

#check @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_tenth_bounds
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_tenth_bounds


#check @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.ten_eighteen_zero_tenth_ports
#check @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_zero_tenth_impossible
#check @Actual196FirstGrowingFifteenEThreeTenEighteenTenth.actual_ten_terminal_eight_eighteen_tenth_bounds
