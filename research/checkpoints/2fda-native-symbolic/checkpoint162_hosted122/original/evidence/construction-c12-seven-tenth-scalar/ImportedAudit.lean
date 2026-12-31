import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar

open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (i h g f e ir hr gr fr er : Nat)
    (hi : 2≤i) (hir : ir<2) (hhr : hr<2)
    (hgr : gr<2) (hfr : fr<2) (her : er<2)
    (hIr : carry i ir=0) (hHr : carry h hr=0)
    (hGr : carry g gr=0) (hFr : carry f fr=0) (hEr : carry e er=0)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr) :
    ((i=2 ∧ ir=0 ∧ h=4) ∨ (i=4 ∧ ir=1 ∧ h=9)) ∧
      hr=0 ∧ g=9 ∧ gr=0 ∧ f=9 ∧ fr=0 ∧ e=9 ∧ er=0 :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_nongrowing i h g f e ir hr gr fr er hi hir hhr hgr hfr her hIr hHr hGr hFr hEr hIH hHG hGF hFE

example
    (i j r : Nat) (hi : i=2 ∨ i=4) (hj6 : 6≤j) (hj18 : j≤18)
    (hr : r<2)
    (hem : i=lowDigit j 1+lowDigit 12 (carry j r)) :
    (i=2 ∧ j=9 ∧ r=0 ∧ carry j r=0) ∨
      (i=4 ∧ j=10 ∧ carry j r=1) :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_incoming i j r hi hj6 hj18 hr hem

example
    (a p c ar pr : Nat) (har : ar<2) (hpr : pr<2)
    (hEA : a=lowDigit 9 0+lowDigit 9 0)
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 9 (carry p pr)) :
    a=18 ∧ p=10 ∧ c=0 ∧ carry a ar=1 ∧ carry p pr=1 :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_terminal a p c ar pr har hpr hEA hAP hPC

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_nongrowing
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_nongrowing
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_incoming
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_incoming
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_terminal
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_terminal

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_nongrowing
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_incoming
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar.twelve_seven_tenth_terminal
