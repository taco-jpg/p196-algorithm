import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar

open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (i j ir jr : Nat)
    (hj : j≤13) (hir : ir<2) (hjr : jr<2)
    (hIr : carry i ir=1)
    (hem : i=lowDigit j 1+lowDigit 10 (carry j jr)) :
    i=9 ∧ j=8 ∧ ir=1 ∧ carry j jr=0 :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_incoming i j ir jr hj hir hjr hIr hem

example
    (a p c ar pr : Nat) (har : ar<2) (hpr : pr<2)
    (hEA : a=lowDigit 9 0+lowDigit 9 0)
    (hAP : p=lowDigit a 1+lowDigit 18 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 10 (carry p pr)) :
    a=18 ∧ p=18 ∧ c=10 ∧ carry a ar=1 ∧ carry p pr=1 :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_terminal a p c ar pr har hpr hEA hAP hPC

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_incoming
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_incoming
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_terminal
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_terminal

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_incoming
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar.twelve_seven_eleven_terminal
