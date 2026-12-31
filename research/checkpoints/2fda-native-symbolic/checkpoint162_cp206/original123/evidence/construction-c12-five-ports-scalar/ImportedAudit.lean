import P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar

open SevenColumn
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (h g f e gr fr : Nat) (hgr : gr<2)
    (hIH : h=lowDigit 5 0+lowDigit 5 1)
    (hHG : g=lowDigit h 1+lowDigit h 1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hFr : carry f fr=0) :
    h=11 ∧ g=4 ∧ gr=0 ∧ f=9 ∧ fr=0 ∧ e=9 := by
  exact Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_ninth_values h g f e gr fr hgr hIH hHG hGF hFE hFr

example
    (j i h g f e a p jr jn ir hr gr fr ar an pn : Nat)
    (hj : j≤15)
    (hjn : jn<2) (hir : ir<2) (hhr : hr<2)
    (hgr : gr<2) (hfr : fr<2) (han : an<2) (hpn : pn<2)
    (hJr : carry j jn=jr)
    (hJI : i=lowDigit j 1+lowDigit 10 jr)
    (hIr : carry i ir=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHr : carry h hr=1)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 9 0)
    (hAr : carry a an=ar)
    (hAP : p=lowDigit a 1+lowDigit 10 ar)
    (hPr : carry p pn=1) : False := by
  exact Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_tenth_impossible j i h g f e a p jr jn ir hr gr fr ar an pn hj hjn hir hhr hgr hfr han hpn hJr hJI hIr hIH hHr hHG hGF hFE hEA hAr hAP hPr

#print Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_ninth_values
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_ninth_values
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_ninth_values
#print Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_tenth_impossible
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_tenth_impossible
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_tenth_impossible

#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_ninth_values
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar.five_double_reverse_tenth_impossible
