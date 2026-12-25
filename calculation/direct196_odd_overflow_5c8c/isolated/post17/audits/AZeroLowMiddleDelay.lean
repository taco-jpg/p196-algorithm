import P196.Direct196Overflow.AZeroLowMiddleDelay
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (p l k j p' l' k' j' : State) (a b c d : Nat)
    (_hp : Transition p a p') (_hl : Transition l b l')
    (_hk : Transition k c k') (_hj : Transition j d j')
    (_hpl : emit p a p'.high = b)
    (_hlk : emit l b l'.high = c)
    (_hkj : emit k c k'.high = d)
    (_hpg : p.overflow = 1)
    (_hlg : l.overflow = 0) (_hll : l.low = 1) (_hlh : l.high = 0)
    (_hkg : k.overflow = 0) (_hkl : k.low = 0) (_hkh : k.high = 0)
    (_hjh : j.high = 0), p.delay.toNat ≤ 1 :=
  @Direct196Overflow.AZeroLowMiddleDelay.growing_delay_at_most_one

#print axioms Direct196Overflow.AZeroLowMiddleDelay.growing_delay_at_most_one

example : ∀ (q : Nat → Nat → Nat) (W : Nat → Nat) (i : Nat)
    (_ha : ∀ r, r < 4 → Admissible (W r) (q r))
    (_hi : ∀ r, r < 4 → i < W r)
    (_hm : ∀ r, r < 3 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hpg : (actualState (W 0) (q 0) i).overflow = 1)
    (_hlg : (actualState (W 1) (q 1) i).overflow = 0)
    (_hll : (actualState (W 1) (q 1) i).low = 1)
    (_hlh : (actualState (W 1) (q 1) i).high = 0)
    (_hkg : (actualState (W 2) (q 2) i).overflow = 0)
    (_hkl : (actualState (W 2) (q 2) i).low = 0)
    (_hkh : (actualState (W 2) (q 2) i).high = 0)
    (_hjh : (actualState (W 3) (q 3) i).high = 0), (actualState (W 0) (q 0) i).delay.toNat ≤ 1 :=
  @Direct196Overflow.AZeroLowMiddleDelay.physical_growing_delay_at_most_one

#print axioms Direct196Overflow.AZeroLowMiddleDelay.physical_growing_delay_at_most_one
