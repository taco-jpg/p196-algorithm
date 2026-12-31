import P196.Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar

example
    (j r : Nat) (hj : j≤15) (hr : r<2)
    (hem : 9=lowDigit j 1+lowDigit 13 (carry j r)) :
    j=5 ∨ j=14 := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.nine_after_thirteen_source j r hj hr hem

example
    (j x l r i : Nat) (hj : j=5 ∨ j=14) (hr : r<2)
    (hem : i=lowDigit x l+lowDigit j r) : i≤15 := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.five_fourteen_following_upper j x l r i hj hr hem

example
    (i h g f e a p c ir hr gr fr er ar pr cr : Nat)
    (hi : i≤15)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hIr : carry i ir=1) (hHr : carry h hr=1)
    (hFr : carry f fr=1) (hCr : carry c cr=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 4 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 14 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 11 (carry p pr)) : False := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.fixed_ninth_state_next_impossible i h g f e a p c ir hr gr fr er ar pr cr hi hir hhr hgr hfr her har hpr hcr hIr hHr hFr hCr hIH hHG hGF hFE hEA hAP hPC

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.nine_after_thirteen_source
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.nine_after_thirteen_source

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.five_fourteen_following_upper
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.five_fourteen_following_upper

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.fixed_ninth_state_next_impossible
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.fixed_ninth_state_next_impossible

#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.nine_after_thirteen_source
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.five_fourteen_following_upper
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar.fixed_ninth_state_next_impossible
