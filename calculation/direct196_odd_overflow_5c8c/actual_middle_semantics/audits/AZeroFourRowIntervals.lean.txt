import P196.Direct196Overflow.AZeroFourRowIntervals
open Agent107.FoldedTransducer
set_option autoImplicit false

example : ∀
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (_hp : Transition p b p')
    (_hl : Transition l c l') (_hk : Transition k d k')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hlk : emit l c l'.high = d)
    (_hrg : r.overflow = 1) (_hpg : p.overflow = 1)
    (_hplow : p.low = 1) (_hphigh : p.high = 1)
    (_hlg : l.overflow = 0) (_hllow : l.low ≤ 1)
    (_hlhigh : l.high = 0) (_hkhigh : k.high = 1),
    4 ≤ r.delay.toNat + p.delay.toNat :=
  @Direct196Overflow.AZeroFourRowIntervals.high_ports_low_middle_delay_lower

example : ∀
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (_hp : Transition p b p')
    (_hl : Transition l c l') (_hk : Transition k d k')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hlk : emit l c l'.high = d)
    (_hrg : r.overflow = 1) (_hpg : p.overflow = 1)
    (_hplow : p.low = 0) (_hphigh : p.high = 0)
    (_hlg : l.overflow = 0) (_hllow : l.low = 0)
    (_hlhigh : l.high = 0) (_hkhigh : k.high = 0),
    r.delay.toNat + p.delay.toNat ≤ 4 :=
  @Direct196Overflow.AZeroFourRowIntervals.low_ports_low_middle_delay_upper

example : ∀
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (_hp : Transition p b p')
    (_hl : Transition l c l') (_hk : Transition k d k')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hlk : emit l c l'.high = d)
    (_hrg : r.overflow = 1) (_hpg : p.overflow = 1)
    (_hplow : p.low = 0) (_hphigh : p.high = 0)
    (_hlg : l.overflow = 0) (_hllow : l.low ≤ 1)
    (_hlhigh : l.high = 1) (_hkhigh : k.high = 0),
    r.delay.toNat + p.delay.toNat ≤ 14 :=
  @Direct196Overflow.AZeroFourRowIntervals.low_ports_high_middle_delay_upper

example : ∀
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r') (_hp : Transition p b p')
    (_hl : Transition l c l') (_hk : Transition k d k')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hlk : emit l c l'.high = d)
    (_hrg : r.overflow = 1) (_hpg : p.overflow = 1)
    (_hplow : p.low = 1) (_hphigh : p.high = 0)
    (_hlg : l.overflow = 0) (_hllow : l.low ≤ 1)
    (_hlhigh : l.high = 0) (_hkhigh : k.high = 1)
    (_hsmall : p.delay.toNat ≤ 3),
    r.delay.toNat + p.delay.toNat ≤ 8 :=
  @Direct196Overflow.AZeroFourRowIntervals.small_delay_sum_upper

#print axioms Direct196Overflow.AZeroFourRowIntervals.high_ports_low_middle_delay_lower
#print axioms Direct196Overflow.AZeroFourRowIntervals.low_ports_low_middle_delay_upper
#print axioms Direct196Overflow.AZeroFourRowIntervals.low_ports_high_middle_delay_upper
#print axioms Direct196Overflow.AZeroFourRowIntervals.small_delay_sum_upper
