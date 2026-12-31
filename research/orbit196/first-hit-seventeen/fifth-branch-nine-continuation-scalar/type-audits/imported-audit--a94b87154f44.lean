import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar

open SevenColumn
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (e9 a9 f10 e10 a10 gr fr fn er en ar9 ar : Nat)
    (hgr : gr<2) (hfr : fr<2) (hfn : fn<2)
    (hen : en<2) (har9 : ar9<2) (har : ar<2)
    (he9 : e9=15+2*gr+fr)
    (hA9 : a9=lowDigit e9 0+2)
    (hP9 : 9=lowDigit a9 0+lowDigit 8 ar9)
    (hF10 : f10=lowDigit 9 0+lowDigit 9 gr)
    (hFr : carry f10 fn=fr)
    (hE10 : e10=lowDigit f10 0+lowDigit f10 fn)
    (hEr : carry e10 en=er)
    (hA10 : a10=lowDigit e10 1+lowDigit e9 er)
    (hP10 : 9=lowDigit a10 (carry a9 0)+lowDigit a9 ar) :
    gr=1 ∧ fr=1 ∧ fn=1 ∧ e9=18 ∧ a9=10 ∧ f10=9 ∧ e10=9 ∧
    a10=8 ∧ er=0 ∧ en=0 ∧ ar9=1 ∧ ar=0 :=
  @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_base_values e9 a9 f10 e10 a10 gr fr fn er en ar9 ar hgr hfr hfn hen har9 har he9 hA9 hP9 hF10 hFr hE10 hEr hA10 hP10

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_base_values
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_base_values

example
    (i h g f e a p ir hr gr fr er ar an pn : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (han : an<2) (hpn : pn<2)
    (hIr : carry i ir=1) (hHr : carry h hr=0)
    (hGr : carry g gr=1) (hFr : carry f fr=1)
    (hEr : carry e er=0) (hAr : carry a an=ar)
    (hPr : carry p pn=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 1+9)
    (hAP : p=lowDigit a 0+lowDigit 8 ar)
    (hPC : lowDigit p 0=9) :
    i=13 ∧ h=7 ∧ g=15 ∧ f=10 ∧ e=0 ∧ a=10 ∧ p=9 ∧
    ir=1 ∧ hr=0 ∧ gr=0 ∧ fr=0 ∧ ar=1 ∧ pn=1 :=
  @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_eleventh_values i h g f e a p ir hr gr fr er ar an pn hir hhr hgr hfr her har han hpn hIr hHr hGr hFr hEr hAr hPr hIH hHG hGF hFE hEA hAP hPC

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_eleventh_values
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_eleventh_values

example
    (i h g f e ir hr gr fr eb : Nat)
    (hi15 : i≤15)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2) (heb : eb<2)
    (hIr : carry i ir=1) (hHr : carry h hr=0)
    (hGr : carry g gr=0) (hFr : carry f fr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hE : e=8+9*eb) :
    (i=9 ∧ ir=1 ∧ h=0 ∧ hr=1 ∧ g=1 ∧ gr=0 ∧ f=3 ∧ fr=1 ∧ e=8 ∧ eb=0) ∨
    (i=10 ∧ ir=0 ∧ h=1 ∧ hr=1 ∧ g=3 ∧ gr=1 ∧ f=8 ∧ fr=0 ∧ e=17 ∧ eb=1) :=
  @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_twelfth_values i h g f e ir hr gr fr eb hi15 hir hhr hgr hfr heb hIr hHr hGr hFr hIH hHG hGF hFE hE

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_twelfth_values
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_twelfth_values

example
    (a p ar an pn : Nat)
    (ha10 : a≤10) (har : ar<2) (han : an<2) (hpn : pn<2)
    (hAr : carry a an=ar) (hPr : carry p pn=1)
    (hAP : p=lowDigit a 1+lowDigit 10 ar) :
    a=8 ∧ p=9 ∧ ar=0 ∧ pn=1 :=
  @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_next_terminal_values a p ar an pn ha10 har han hpn hAr hPr hAP

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_next_terminal_values
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_next_terminal_values


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_base_values
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_eleventh_values
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_twelfth_values
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar.five_consecutive_nine_next_terminal_values
