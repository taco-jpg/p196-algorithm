import P196.Actual196FirstGrowingOneSixteenTwelveScalar

open SevenColumn
open Actual196FirstGrowingOneSixteenTwelveScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2) (heBound : e≤18)
    (hIH : h=lowDigit 12 1+lowDigit 12 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFback : carry f fr=0)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 0 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 8 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 15 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    TwelveSeventhCases h g f e a p c b ir hr gr fr er ar cr br := by
  exact Actual196FirstGrowingOneSixteenTwelveScalar.twelve_seventh_values h g f e a p c b ir hr gr fr er ar pr cr br hir hhr hgr hfr her har hpr hcr hbr heBound hIH hHG hGF hFback hFE hEA hAP hPC hCback hCB hBback

example
    (i h ir hr : Nat) (hi : i≤12) (hir : ir<2) (hhr : hr<2)
    (hIback : carry i ir=1) (hHback : carry h hr=1)
    (hIH : h=lowDigit i 1+lowDigit i ir) : False := by
  exact Actual196FirstGrowingOneSixteenTwelveScalar.bounded_next_two_reverse_ones_impossible i h ir hr hi hir hhr hIback hHback hIH

example
    (i h g f e ir hr gr fr er : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2) (her : er<2)
    (hIback : carry i ir=0) (hHback : carry h hr=0)
    (hGback : carry g gr=1) (hFback : carry f fr=1)
    (hEback : carry e er=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr) :
    i=3 := by
  exact Actual196FirstGrowingOneSixteenTwelveScalar.first_seventh_case_eighth_three i h g f e ir hr gr fr er hir hhr hgr hfr her hIback hHback hGback hFback hEback hIH hHG hGF hFE

example
    (i h g f ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIback : carry i ir=0) (hHback : carry h hr=1)
    (hGback : carry g gr=1) (hFback : carry f fr=1)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr) :
    i=8 := by
  exact Actual196FirstGrowingOneSixteenTwelveScalar.second_seventh_case_eighth_eight i h g f ir hr gr fr hir hhr hgr hfr hIback hHback hGback hFback hIH hHG hGF

#check @Actual196FirstGrowingOneSixteenTwelveScalar.twelve_seventh_values
#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.twelve_seventh_values

#check @Actual196FirstGrowingOneSixteenTwelveScalar.bounded_next_two_reverse_ones_impossible
#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.bounded_next_two_reverse_ones_impossible

#check @Actual196FirstGrowingOneSixteenTwelveScalar.first_seventh_case_eighth_three
#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.first_seventh_case_eighth_three

#check @Actual196FirstGrowingOneSixteenTwelveScalar.second_seventh_case_eighth_eight
#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.second_seventh_case_eighth_eight

#check @Actual196FirstGrowingOneSixteenTwelveScalar.twelve_seventh_values
#check @Actual196FirstGrowingOneSixteenTwelveScalar.bounded_next_two_reverse_ones_impossible
#check @Actual196FirstGrowingOneSixteenTwelveScalar.first_seventh_case_eighth_three
#check @Actual196FirstGrowingOneSixteenTwelveScalar.second_seventh_case_eighth_eight
