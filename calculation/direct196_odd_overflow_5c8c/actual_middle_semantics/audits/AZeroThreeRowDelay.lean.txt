import P196.Direct196Overflow.AZeroThreeRowDelay
open Agent107.FoldedTransducer Direct196Overflow.AZeroThreeRowDelay
set_option autoImplicit false
set_option Elab.async false

example : ∀ (p l k p' l' k' : State) (a b c : Nat)
    (_hp : Transition p a p')
    (_hl : Transition l b l') (_hk : Transition k c k')
    (_hpl : emit p a p'.high = b)
    (_hlk : emit l b l'.high = c)
    (_hpg : p.overflow = 1)
    (_hlg : l.overflow = 0) (_hll : l.low = 1)
    (_hlh : l.high = 1) (_hkh : k.high = 1),
    5 ≤ p.delay.toNat :=
  @source_delay_lower

example : ∀ (p l k p' l' k' : State) (a b c : Nat)
    (_hp : Transition p a p')
    (_hl : Transition l b l') (_hk : Transition k c k')
    (_hpl : emit p a p'.high = b)
    (_hlk : emit l b l'.high = c)
    (_hpg : p.overflow = 1)
    (_hlg : l.overflow = 0) (_hll : l.low = 1)
    (_hlh : l.high = 1) (_hkh : k.high = 1)
    (_hd : p.delay.toNat ≤ 4), False :=
  @no_small_delay_column

#print axioms source_delay_lower
#print axioms no_small_delay_column
