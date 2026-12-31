import P196.Actual196FirstGrowingFifteenRemainingScalar

open SevenColumn
open Actual196FirstGrowingFifteenRemainingScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (h g f e a p c v ir hr gr fr er ar pr cr : Nat)
    (_he : e≤18) (_hp : p≤18) (_hv : v<2)
    (_hir : ir<2) (_hhr : hr<2) (_hgr : gr<2) (_hfr : fr<2)
    (_her : er<2) (_har : ar<2) (_hpr : pr<2) (_hcr : cr<2)
    (_hIH : h=lowDigit 15 1+lowDigit 15 ir)
    (_hHG : g=lowDigit h 1+lowDigit h hr)
    (_hGrev : carry g gr=v)
    (_hGF : f=lowDigit g 1+lowDigit g gr)
    (_hFrev : carry f fr+v=1)
    (_hFE : e=lowDigit f 0+lowDigit f fr)
    (_hEA : a=lowDigit e 1+lowDigit (16+v) (carry e er))
    (_hAP : p=lowDigit a 0+lowDigit (6+v) (carry a ar))
    (_hPC : c=lowDigit p 1+lowDigit (11+v) (carry p pr))
    (_hCrev : carry c cr=1), v=0 ∧ ir=1 ∧ hr=0 ∧ h=12 ∧ g=5 ∧ f=11+gr ∧
      e=2+2*gr+fr ∧
      ((e=2 ∧ gr=0 ∧ fr=0) ∨
       (e=3 ∧ gr=0 ∧ fr=1) ∨
       (e=4 ∧ gr=1 ∧ fr=0)) :=
  @Actual196FirstGrowingFifteenRemainingScalar.fifteen_sixth_same_emission_cases

#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_sixth_same_emission_cases
#print axioms Actual196FirstGrowingFifteenRemainingScalar.fifteen_sixth_same_emission_cases

example : ∀ (e i h g f x y ir hr gr fr : Nat)
    (_hilo : 9≤i) (_hihi : i≤14) (_hg18 : g≤18)
    (_hir : ir<2) (_hhr : hr<2) (_hgr : gr<2) (_hfr : fr<2)
    (_hIrev : carry i ir=1) (_hHrev : carry h hr=0)
    (_hGrev : carry g gr=x) (_hFrev : carry f fr=y)
    (_hIH : h=lowDigit i 1+lowDigit i ir)
    (_hHG : g=lowDigit h 1+lowDigit h hr)
    (_hGF : f=lowDigit g 0+lowDigit g gr)
    (_hc : (e=3 ∧ x=0 ∧ y=1) ∨ (e=4 ∧ x=1 ∧ y=0)), (e=3 ∧ (i=10 ∨ i=11 ∨ i=14)) ∨
    (e=4 ∧ (i=11 ∨ i=12 ∨ i=14)) :=
  @Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_eighth_cases

#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_eighth_cases
#print axioms Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_eighth_cases

example : ∀ (e a p c er ar pr : Nat) (_he : e=3 ∨ e=4)
    (_her : er<2) (_har : ar<2) (_hpr : pr<2)
    (_hEA : a=lowDigit e 1+lowDigit 16 (carry e er))
    (_hAP : p=lowDigit a 0+lowDigit 6 (carry a ar))
    (_hPC : c=lowDigit p 1+lowDigit 11 (carry p pr)), a=e+7 ∧ p=e+4 ∧ c=e+6 :=
  @Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_sixth_terminal_fields

#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_sixth_terminal_fields
#print axioms Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_sixth_terminal_fields

example : ∀ (h g f e a p c ir hr gr fr er ar pr : Nat)
    (_hir : ir<2) (_hhr : hr<2) (_hgr : gr<2) (_hfr : fr<2)
    (_her : er<2) (_har : ar<2) (_hpr : pr<2)
    (_hHrev : carry h hr=0) (_hGrev : carry g gr=0)
    (_hIH : h=lowDigit 14 1+lowDigit 14 ir)
    (_hHG : g=lowDigit h 1+lowDigit h hr)
    (_hGF : f=lowDigit g 0+lowDigit g gr)
    (_hFE : e=lowDigit f 1+lowDigit f fr)
    (_hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (_hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (_hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)), h=9 ∧ g=9 ∧ f=18 ∧ e=17+fr ∧ a=11+fr ∧ p=3+fr ∧ c=10+fr ∧
      (c=10 ∨ c=11) :=
  @Actual196FirstGrowingFifteenRemainingScalar.fifteen_e_three_fourteen_terminal_fields

#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_e_three_fourteen_terminal_fields
#print axioms Actual196FirstGrowingFifteenRemainingScalar.fifteen_e_three_fourteen_terminal_fields


#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_sixth_same_emission_cases
#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_eighth_cases
#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_remaining_sixth_terminal_fields
#check @Actual196FirstGrowingFifteenRemainingScalar.fifteen_e_three_fourteen_terminal_fields
