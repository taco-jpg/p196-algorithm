import P196.Direct196Overflow.AZeroUpperChainDelay
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (p l k j p' l' k' j' : State) (a b c d : Nat)
    (_hp : Transition p a p')
    (_hl : Transition l b l') (_hk : Transition k c k')
    (_hj : Transition j d j')
    (_hpl : emit p a p'.high = b)
    (_hlk : emit l b l'.high = c)
    (_hkj : emit k c k'.high = d)
    (_hpg : p.overflow = 1)
    (_hlg : l.overflow = 0) (_hll : l.low = 0)
    (_hlh : l.high = 1) (_hkg : k.overflow = 0)
    (_hkl : k.low = 1) (_hkh : k.high = 1)
    (_hjh : j.high = 1),
    8 ≤ p.delay.toNat :=
  @Direct196Overflow.AZeroUpperChainDelay.upper_chain_delay_lower

example : ∀ (p l k j p' l' k' j' : State) (a b c d : Nat)
    (_hp : Transition p a p')
    (_hl : Transition l b l') (_hk : Transition k c k')
    (_hj : Transition j d j')
    (_hpl : emit p a p'.high = b)
    (_hlk : emit l b l'.high = c)
    (_hkj : emit k c k'.high = d)
    (_hpg : p.overflow = 1) (_hpd : p.delay.toNat ≤ 7)
    (_hlg : l.overflow = 0) (_hll : l.low = 0)
    (_hlh : l.high = 1) (_hkg : k.overflow = 0)
    (_hkl : k.low = 1) (_hkh : k.high = 1)
    (_hjh : j.high = 1),
    False :=
  @Direct196Overflow.AZeroUpperChainDelay.delay_seven_upper_chain_impossible

#print axioms Direct196Overflow.AZeroUpperChainDelay.upper_chain_delay_lower
#print axioms Direct196Overflow.AZeroUpperChainDelay.delay_seven_upper_chain_impossible
