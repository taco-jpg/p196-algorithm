import P196.Actual196FirstGrowingFifteenEThreeTenEightIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightFollowing

open Actual196FirstGrowingFifteenEThreeTenEightIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    ∃ i9 q8 q9 j8 j9 qr8 qr9 qr10 jr9 jr10 : Nat,
    q8≤18 ∧ q9≤18 ∧ j9≤18 ∧
    qr8≤1 ∧ qr9≤1 ∧ qr10≤1 ∧ jr9≤1 ∧ jr10≤1 ∧
    (i9=14 ∨ i9=16 ∨ i9=17 ∨ i9=18) ∧ (j8=8 ∨ j8=17) ∧
    SevenColumn.carry q8 qr9=qr8 ∧ SevenColumn.carry q9 qr10=qr9 ∧
    SevenColumn.carry j9 jr10=jr9 ∧
    j8=SevenColumn.lowDigit q8 0+SevenColumn.lowDigit 7 qr8 ∧
    j9=SevenColumn.lowDigit q9 (SevenColumn.carry q8 0)+SevenColumn.lowDigit q8 qr9 ∧
    i9=SevenColumn.lowDigit j9 (SevenColumn.carry j8 1)+SevenColumn.lowDigit j8 jr9 ∧
    ¬ ((j8=8 ∧ (q8=1 ∨ q8=10) ∧ q9+1=j9+9*qr9 ∧
    ((i9=14 ∧ j9=6 ∧ jr9=0) ∨
     (i9=16 ∧ j9=8 ∧ jr9=0) ∨
     (i9=17 ∧ j9=9 ∧ jr9=0) ∨
     (i9=18 ∧ j9=9 ∧ jr9=1)) ∧
    (q8=1 → qr9=0)) ∨
  (j8=17 ∧ q8=9 ∧ qr8=1 ∧ qr9=1 ∧ jr9=0 ∧
    ((i9=14 ∧ j9=6 ∧ q9=16) ∨ (i9=16 ∧ j9=8 ∧ q9=18)))) :=
  @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_rejected_conjunct_counterexample

#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_rejected_conjunct_counterexample
#print axioms Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_rejected_conjunct_counterexample

example
    (i9 q8 q9 j8 j9 qr8 qr9 qr10 jr9 jr10 : Nat)
    (hq8 : q8≤18) (hq9 : q9≤18) (hj9 : j9≤18)
    (hqr8 : qr8≤1) (hqr9 : qr9≤1) (hqr10 : qr10≤1)
    (hjr9 : jr9≤1) (hjr10 : jr10≤1)
    (hi9 : i9=14 ∨ i9=16 ∨ i9=17 ∨ i9=18)
    (hj8 : j8=8 ∨ j8=17)
    (hQ8 : SevenColumn.carry q8 qr9=qr8)
    (hQ9 : SevenColumn.carry q9 qr10=qr9)
    (hJ9 : SevenColumn.carry j9 jr10=jr9)
    (hQJ8 : j8=SevenColumn.lowDigit q8 0+SevenColumn.lowDigit 7 qr8)
    (hQJ9 : j9=SevenColumn.lowDigit q9 (SevenColumn.carry q8 0)+
      SevenColumn.lowDigit q8 qr9)
    (hJI9 : i9=SevenColumn.lowDigit j9 (SevenColumn.carry j8 1)+
      SevenColumn.lowDigit j8 jr9) :
    TenEightIncomingCases i9 q8 q9 j8 j9 qr8 qr9 jr9 :=
  @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_scalar i9 q8 q9 j8 j9 qr8 qr9 qr10 jr9 jr10 hq8 hq9 hj9 hqr8 hqr9 hqr10 hjr9 hjr10 hi9 hj8 hQ8 hQ9 hJ9 hQJ8 hQJ9 hJI9

#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_scalar
#print axioms Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_scalar

example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10) (hi8 : I 8=11)
    (hi9 : I 9=14 ∨ I 9=16 ∨ I 9=17 ∨ I 9=18) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)) :=
  @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_word R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi7 hi8 hi9

#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_word
#print axioms Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_word

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTenEightIncoming.refine_ten_terminal_eight_incoming_actual t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5

#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.refine_ten_terminal_eight_incoming_actual
#print axioms Actual196FirstGrowingFifteenEThreeTenEightIncoming.refine_ten_terminal_eight_incoming_actual

#print Actual196FirstGrowingFifteenEThreeTenEightIncoming.TenEightIncomingCases
#print Actual196FirstGrowingFifteenEThreeTenEightIncoming.FifteenTenEightIncomingActualHistory

#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_rejected_conjunct_counterexample
#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_scalar
#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.ten_eight_incoming_word
#check @Actual196FirstGrowingFifteenEThreeTenEightIncoming.refine_ten_terminal_eight_incoming_actual
