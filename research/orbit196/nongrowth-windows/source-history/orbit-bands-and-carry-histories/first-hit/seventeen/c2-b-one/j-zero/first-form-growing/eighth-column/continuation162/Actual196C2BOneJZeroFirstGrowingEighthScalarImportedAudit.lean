import P196.Actual196C2BOneJZeroFirstGrowingEighthScalar

open SevenColumn
open Actual196C2BOneJZeroFirstGrowingEighthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (i6 _h6 g6 f6 e6 a6 p6 c6 i7 _h7 : Nat)
    (v ir7 _hr7 gr7 fr7 er7 ar7 pr7 cr7 ir8 _hr8 : Nat)
    (_hv : v<2)
    (_hi6lo : 15≤i6) (_hi6hi : i6≤17)
    (_he6 : e6≤18) (_ha6 : a6≤18) (_hp6 : p6≤18) (_hc6 : c6≤18)
    (_hi7 : i7≤18) (_hh7 : _h7≤18)
    (_hir7 : ir7<2) (_hhr7 : _hr7<2) (_hgr7 : gr7<2) (_hfr7 : fr7<2)
    (_her7 : er7<2) (_har7 : ar7<2) (_hpr7 : pr7<2) (_hcr7 : cr7<2)
    (_hir8 : ir8<2) (_hhr8 : _hr8<2)
    (_hIrev : carry i6 ir7=1)
    (_hIH : _h6=lowDigit i6 1+lowDigit i6 ir7)
    (_hHrev : carry _h6 _hr7=1)
    (_hHG : g6=lowDigit _h6 1+lowDigit _h6 _hr7)
    (_hGrev : carry g6 gr7=v)
    (_hGF : f6=lowDigit g6 1+lowDigit g6 gr7)
    (_hFrev : carry f6 fr7+v=1)
    (_hFE : e6=lowDigit f6 0+lowDigit f6 fr7)
    (_hEA : a6=lowDigit e6 1+lowDigit (16+v) (carry e6 er7))
    (_hAP : p6=lowDigit a6 0+lowDigit (6+v) (carry a6 ar7))
    (_hPC : c6=lowDigit p6 1+lowDigit (11+v) (carry p6 pr7))
    (_hCrev : carry c6 cr7=1)
    (_hIback7 : carry i7 ir8=ir7)
    (_hIH7 : _h7=lowDigit i7 1+lowDigit i7 ir8)
    (_hHback7 : carry _h7 _hr8=_hr7),
  (v=0 ∧ i6=15 ∧ 9≤i7 ∧ i7≤14) ∨
    (v=0 ∧ i6=16 ∧ (i7≤4 ∨ i7=9)) ∨
    (v=1 ∧ i6=16 ∧ 9≤i7) ∨
    (v=1 ∧ i6=17 ∧ (i7≤9 ∨ 14≤i7)) :=
  Actual196C2BOneJZeroFirstGrowingEighthScalar.case_one_eighth_coupled_cases

#check Actual196C2BOneJZeroFirstGrowingEighthScalar.case_one_eighth_coupled_cases
#print axioms Actual196C2BOneJZeroFirstGrowingEighthScalar.case_one_eighth_coupled_cases

