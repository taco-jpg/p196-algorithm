import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar

example
    (p r : Nat) (hp : p<2) (hr : r<2) : carry (5+9*p) r=p := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_carry p r hp hr

example
    (p r x l j : Nat) (hp : p<2) (hr : r<2)
    (hem : j=lowDigit x l+lowDigit (5+9*p) r) : 4≤j := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_output_lower p r x l j hp hr hem

example
    (i j r : Nat) (hi4 : 4≤i) (hi7 : i≤7)
    (hj4 : 4≤j) (hj15 : j≤15) (hr : r<2)
    (hem : i=lowDigit j 1+lowDigit 13 (carry j r)) :
    j=i+5 ∧ carry j r=1 := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_middle_incoming i j r hi4 hi7 hj4 hj15 hr hem

example
    (i h g f ir hr gr fr : Nat)
    (hi4 : 4≤i) (hi7 : i≤7)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFr : carry f fr=0) : i=4 ∨ i=5 ∨ i=7 := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_ninth_target_cases i h g f ir hr gr fr hi4 hi7 hir hhr hgr hIH hHG hGF hFr

example
    (h g f e ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIH : h=lowDigit 7 0+lowDigit 7 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hGr : carry g gr=0) (hFr : carry f fr=0) :
    ir=0 ∧ h=14 ∧ hr=0 ∧ g=9 ∧ gr=0 ∧ f=9 ∧ fr=0 ∧ e=9 := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.seven_ninth_values h g f e ir hr gr fr hir hhr hgr hfr hIH hHG hGF hFE hGr hFr

example
    (p c r : Nat) (hrev : carry p r=1)
    (hem : c=lowDigit p 0+lowDigit 9 (carry p r)) : c≤9 := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_delayed_reverse_one_upper p c r hrev hem

example
    (a p c er ar pr : Nat) (her : er<2) (har : ar<2) (hpr : pr<2)
    (hEA : a=lowDigit 9 0+lowDigit 1 (carry 9 er))
    (hAP : p=lowDigit a 0+lowDigit 8 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 9 (carry p pr))
    (hPr : carry p pr=1) :
    a=10+er ∧ p=9+er ∧
      ((er=0 ∧ pr=1 ∧ c=9) ∨ (er=1 ∧ c=0)) := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_one_eight_nine_terminal_cases a p c er ar pr her har hpr hEA hAP hPC hPr

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_carry
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_carry

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_output_lower
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_output_lower

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_middle_incoming
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_middle_incoming

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_ninth_target_cases
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_ninth_target_cases

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.seven_ninth_values
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.seven_ninth_values

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_delayed_reverse_one_upper
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_delayed_reverse_one_upper

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_one_eight_nine_terminal_cases
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_one_eight_nine_terminal_cases

#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_carry
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.shifted_five_output_lower
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_middle_incoming
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.twelve_ninth_target_cases
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.seven_ninth_values
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_delayed_reverse_one_upper
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar.nine_one_eight_nine_terminal_cases
