import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_ninth_values
example : ∀ (f e gr fr : Nat)
    (_hgr : gr<2)
    (_hfr : fr<2)
    (_hGF : f=lowDigit 3 1+lowDigit 3 gr)
    (_hFE : e=lowDigit f 1+lowDigit f fr),
    f=7+gr ∧ e=15+2*gr+fr ∧ f≤8 ∧ 15≤e ∧ e≤18 := by
  intro f e gr fr hgr hfr hGF hFE
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_ninth_values
    f e gr fr hgr hfr hGF hFE
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_ninth_values

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_downstream_cases
example : ∀ (e9 a9 p9 c9 f10 e10 a10 p10 c10 gr fr fn er en ar9 ar an pr pn : Nat)
    (_hgr : gr<2)
    (_hfr : fr<2)
    (_hfn : fn<2)
    (_hen : en<2)
    (_har : ar<2)
    (_han : an<2)
    (_hpr : pr<2)
    (_hpn : pn<2)
    (_he9 : e9=15+2*gr+fr)
    (_hA9 : a9=lowDigit e9 0+lowDigit 1 1)
    (_hAr9 : carry a9 ar=ar9)
    (_hP9 : p9=lowDigit a9 0+lowDigit 8 ar9)
    (_hC9 : c9=lowDigit p9 0)
    (_hF10 : f10=lowDigit 9 0+lowDigit 9 gr)
    (_hFr : carry f10 fn=fr)
    (_hE10 : e10=lowDigit f10 0+lowDigit f10 fn)
    (_hEr : carry e10 en=er)
    (_hA10 : a10=lowDigit e10 1+lowDigit e9 er)
    (_hAr : carry a10 an=ar)
    (_hP10 : p10=lowDigit a10 (carry a9 0)+lowDigit a9 ar)
    (_hPr : carry p10 pn=pr)
    (_hPr9 : carry p9 pr=1)
    (_hC10 : c10=lowDigit p10 (carry p9 0)+lowDigit p9 pr),
    FiveUpperDownstreamCases c9 c10 p9 p10 pr := by
  intro e9 a9 p9 c9 f10 e10 a10 p10 c10 gr fr fn er en ar9 ar an pr pn hgr hfr hfn hen har han hpr hpn he9 hA9 hAr9 hP9 hC9 hF10 hFr hE10 hEr hA10 hAr hP10 hPr hPr9 hC10
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_downstream_cases
    e9 a9 p9 c9 f10 e10 a10 p10 c10 gr fr fn er en ar9 ar an pr pn hgr hfr hfn hen har han hpr hpn he9 hA9 hAr9 hP9 hC9 hF10 hFr hE10 hEr hA10 hAr hP10 hPr hPr9 hC10
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_downstream_cases


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_ninth_values
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.five_upper_reverse_downstream_cases
