import P196.Direct196Overflow.AZeroFourRowDelayGap
open Agent107.FoldedTransducer
set_option autoImplicit false

example : ∀
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r')
    (_hp : Transition p b p') (_hl : Transition l c l')
    (_hk : Transition k d k')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hlk : emit l c l'.high = d)
    (_hrg : r.overflow = 1) (_hrd : 8 ≤ r.delay.toNat)
    (_hpg : p.overflow = 1) (_hplow : p.low = 1) (_hphigh : p.high = 0)
    (_hlg : l.overflow = 0) (_hllow : l.low = 1) (_hlhigh : l.high = 0)
    (_hkhigh : k.high = 1),
    p.delay.toNat = 0 ∨ 4 ≤ p.delay.toNat :=
  @Direct196Overflow.AZeroFourRowDelayGap.source_delay_gap

example : ∀
    (r p l k r' p' l' k' : State) (a b c d : Nat)
    (_hr : Transition r a r')
    (_hp : Transition p b p') (_hl : Transition l c l')
    (_hk : Transition k d k')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hlk : emit l c l'.high = d)
    (_hrg : r.overflow = 1) (_hrd : 8 ≤ r.delay.toNat)
    (_hpg : p.overflow = 1) (_hplow : p.low = 1) (_hphigh : p.high = 0)
    (_hlg : l.overflow = 0) (_hllow : l.low = 1) (_hlhigh : l.high = 0)
    (_hkhigh : k.high = 1)
    (_hpositive : 0 < p.delay.toNat) (_hsmall : p.delay.toNat ≤ 3),
    False :=
  @Direct196Overflow.AZeroFourRowDelayGap.no_small_positive_delay_column

#print axioms Direct196Overflow.AZeroFourRowDelayGap.source_delay_gap
#print axioms Direct196Overflow.AZeroFourRowDelayGap.no_small_positive_delay_column
