import P196.Actual196C2BOneHNineRetainedOneTenthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (r h u q rb hb ub qb : Nat)
    (hr : r<19) (hrb : rb<2) (hhb : hb<2) (hub : ub<2) (hqb : qb<2)
    (hh : h=SevenColumn.lowDigit r 0+
      SevenColumn.lowDigit 1 (SevenColumn.carry r rb))
    (hu : u=SevenColumn.lowDigit h 0+
      SevenColumn.lowDigit 3 (SevenColumn.carry h hb))
    (hq : q=SevenColumn.lowDigit u 0+SevenColumn.lowDigit u ub)
    (hur : SevenColumn.carry u ub=1)
    (hqr : SevenColumn.carry q qb=1) :
    r=5 ∨ r=14 :=
  Actual196C2BOneHNineRetainedOneTenthScalar.forward_tenth_cases r h u q rb hb ub qb hr hrb hhb hub hqb hh hu hq hur hqr

#print Actual196C2BOneHNineRetainedOneTenthScalar.forward_tenth_cases
#print axioms Actual196C2BOneHNineRetainedOneTenthScalar.forward_tenth_cases

example (d c b e r nc nb ne : Nat)
    (hd : d<19) (hnc : nc<2) (hnb : nb<2) (hne : ne<2)
    (hcase : d=9 ∨ 14≤d)
    (hc : c=d%10)
    (hb : b=SevenColumn.lowDigit c 1+SevenColumn.lowDigit c nc)
    (he : e=SevenColumn.lowDigit b 0+SevenColumn.lowDigit b nb)
    (hr : r=SevenColumn.lowDigit e 1+SevenColumn.lowDigit e ne)
    (hcr : SevenColumn.carry c nc=0)
    (hbr : SevenColumn.carry b nb=1)
    (her : SevenColumn.carry e ne=0)
    (hroot : r=5 ∨ r=14) :
    (d=15 ∨ d=16) ∧ (c=5 ∨ c=6) ∧ nc=0 ∧ nb=0 :=
  Actual196C2BOneHNineRetainedOneTenthScalar.earlier_tenth_cases d c b e r nc nb ne hd hnc hnb hne hcase hc hb he hr hcr hbr her hroot

#print Actual196C2BOneHNineRetainedOneTenthScalar.earlier_tenth_cases
#print axioms Actual196C2BOneHNineRetainedOneTenthScalar.earlier_tenth_cases

example (x y b c : Nat)
    (hx : SevenColumn.carry x b=0)
    (hy : SevenColumn.carry y c=0)
    (he : y=SevenColumn.lowDigit x 0+SevenColumn.lowDigit x b) :
    x≤4 :=
  Actual196C2BOneHNineRetainedOneTenthScalar.nongrowing_zero_ports_upper x y b c hx hy he

#print Actual196C2BOneHNineRetainedOneTenthScalar.nongrowing_zero_ports_upper
#print axioms Actual196C2BOneHNineRetainedOneTenthScalar.nongrowing_zero_ports_upper

example (d b : Nat)
    (hd : d=15 ∨ d=16) (hb : b<2) :
    5≤SevenColumn.lowDigit d b :=
  Actual196C2BOneHNineRetainedOneTenthScalar.fifteen_sixteen_delay_lower d b hd hb

#print Actual196C2BOneHNineRetainedOneTenthScalar.fifteen_sixteen_delay_lower
#print axioms Actual196C2BOneHNineRetainedOneTenthScalar.fifteen_sixteen_delay_lower

#check @Actual196C2BOneHNineRetainedOneTenthScalar.forward_tenth_cases
#check @Actual196C2BOneHNineRetainedOneTenthScalar.earlier_tenth_cases
#check @Actual196C2BOneHNineRetainedOneTenthScalar.nongrowing_zero_ports_upper
#check @Actual196C2BOneHNineRetainedOneTenthScalar.fifteen_sixteen_delay_lower
