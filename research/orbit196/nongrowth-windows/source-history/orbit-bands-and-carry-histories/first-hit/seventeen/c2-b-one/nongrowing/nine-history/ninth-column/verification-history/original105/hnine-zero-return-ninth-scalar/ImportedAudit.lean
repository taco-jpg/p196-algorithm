import P196.Actual196C2BOneHNineZeroReturnNinthScalar

open Actual196C2BOneHNineZeroReturnNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (r h u q p rr rn _hr _hn un qn pn : Nat)
    (_hrange : r<19)
    (_hrr : rr<2) (_hrn : rn<2) (_hhr : _hr<2) (_hhn : _hn<2)
    (_hun : un<2) (_hqn : qn<2)
    (_hrrule : (r+rn)/10=rr)
    (_hhrule : (h+_hn)/10=_hr)
    (_hurule : (u+un)/10=0)
    (_hqrule : (q+qn)/10=1)
    (_hprule : (p+pn)/10=0)
    (_hrh : h=(r+1)%10+(11+rr)%10)
    (_hhu : u=h%10+(1+_hr)%10)
    (_huq : q=u%10+(u+un)%10)
    (_hqp : p=(q+1)%10+(q+qn)%10),
    _hr=0 ∧ 3≤h ∧ h≤6 ∧ u=h+1 ∧ 4≤u ∧ u≤7 ∧
      9≤q ∧ q≤14 ∧ p≤9 ∧
      ((1≤r ∧ r≤4) ∨ (10≤r ∧ r≤13)) :=
  Actual196C2BOneHNineZeroReturnNinthScalar.hnine_zero_return_ninth_ranges

#check Actual196C2BOneHNineZeroReturnNinthScalar.hnine_zero_return_ninth_ranges
#print axioms Actual196C2BOneHNineZeroReturnNinthScalar.hnine_zero_return_ninth_ranges


#check @Actual196C2BOneHNineZeroReturnNinthScalar.hnine_zero_return_ninth_ranges
