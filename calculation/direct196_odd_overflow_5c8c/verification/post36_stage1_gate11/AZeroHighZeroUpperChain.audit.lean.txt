import P196.Direct196Overflow.AZeroHighZeroUpperChain
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (_hp : Transition p a p')
    (_hl : Transition l b l') (_hk : Transition k c k')
    (_hj : Transition j d j') (_hi : Transition i e i')
    (_hpl : emit p a p'.high = b) (_hlk : emit l b l'.high = c)
    (_hkj : emit k c k'.high = d) (_hji : emit j d j'.high = e)
    (_pg : p.overflow = 1)
    (_lg : l.overflow = 0) (_ll : l.low = 1) (_lh : l.high = 1)
    (_kg : k.overflow = 0) (_kl : k.low = 0) (_kh : k.high = 1)
    (_jg : j.overflow = 0) (_jl : j.low = 1) (_jh : j.high = 1)
    (_ih : i.high = 1), 9 ≤ p.delay.toNat :=
  @Direct196Overflow.AZeroHighZeroUpperChain.high_zero_chain_delay_lower

example : ∀ (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (_hp : Transition p a p')
    (_hl : Transition l b l') (_hk : Transition k c k')
    (_hj : Transition j d j') (_hi : Transition i e i')
    (_hpl : emit p a p'.high = b) (_hlk : emit l b l'.high = c)
    (_hkj : emit k c k'.high = d) (_hji : emit j d j'.high = e)
    (_pg : p.overflow = 1)
    (_lg : l.overflow = 0) (_ll : l.low = 1) (_lh : l.high = 1)
    (_kg : k.overflow = 0) (_kl : k.low = 0) (_kh : k.high = 1)
    (_jg : j.overflow = 0) (_jl : j.low = 1) (_jh : j.high = 1)
    (_ih : i.high = 1) (_pd : p.delay.toNat ≤ 8), False :=
  @Direct196Overflow.AZeroHighZeroUpperChain.delay_eight_high_zero_chain_impossible

#print axioms Direct196Overflow.AZeroHighZeroUpperChain.high_zero_chain_delay_lower
#print axioms Direct196Overflow.AZeroHighZeroUpperChain.delay_eight_high_zero_chain_impossible
