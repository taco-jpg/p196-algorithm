import P196.Direct196Overflow.AZeroLowCarryPropagation
open Agent107.FoldedTransducer
set_option autoImplicit false

example (l k l' k' : State) (b c : Nat)
    (hl : Transition l b l') (hk : Transition k c k')
    (hlk : emit l b l'.high = c)
    (hlg : l.overflow = 0) (hll : l.low = 0)
    (hlh : l.high = 1) (hkh : k.high = 1) :
    b = 9 ∨ 14 ≤ b :=
  Direct196Overflow.AZeroLowCarryPropagation.middle_input_gap
    l k l' k' b c hl hk hlk hlg hll hlh hkh

example (p l k p' l' k' : State) (a b c : Nat)
    (hp : Transition p a p')
    (hl : Transition l b l') (hk : Transition k c k')
    (hpl : emit p a p'.high = b)
    (hlk : emit l b l'.high = c)
    (hpg : p.overflow = 1) (hpd : p.delay.toNat ≤ 4)
    (hlg : l.overflow = 0) (hll : l.low = 0)
    (hlh : l.high = 1) (hkh : k.high = 1) :
    b = 9 ∧ c = 9 ∧ l'.high = 1 :=
  Direct196Overflow.AZeroLowCarryPropagation.small_delay_forces_nines
    p l k p' l' k' a b c hp hl hk hpl hlk hpg hpd hlg hll hlh hkh

#print axioms Direct196Overflow.AZeroLowCarryPropagation.middle_input_gap
#print axioms Direct196Overflow.AZeroLowCarryPropagation.small_delay_forces_nines
