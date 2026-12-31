import P196.Actual196FirstGrowingOneSixteenTwelveEightScalar
open SevenColumn
open Actual196FirstGrowingOneSixteenTwelveEightScalar
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveEightScalar.second_eighth_values
example
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2) (heBound : e≤18)
    (hIH : h=lowDigit 8 1+lowDigit 8 ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFback : carry f fr=1)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 13 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 4 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 12 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    h=18 ∧ g=16 ∧ f=13 ∧ e=7 ∧ a=11 ∧ p=6 ∧ c=9 ∧ b=9 ∧
    ir=1 ∧ hr=0 ∧ gr=0 ∧ fr=1 ∧ cr=1 ∧ br=1 :=
  Actual196FirstGrowingOneSixteenTwelveEightScalar.second_eighth_values h g f e a p c b ir hr gr fr er ar pr cr br hir hhr hgr hfr her har hpr hcr hbr heBound hIH hHG hGF hFback hFE hEA hAP hPC hCback hCB hBback
#print axioms Actual196FirstGrowingOneSixteenTwelveEightScalar.second_eighth_values

#check @Actual196FirstGrowingOneSixteenTwelveEightScalar.second_eighth_values
