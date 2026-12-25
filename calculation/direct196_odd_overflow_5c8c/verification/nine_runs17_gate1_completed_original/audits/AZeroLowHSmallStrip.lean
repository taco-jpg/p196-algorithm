import P196.Direct196Overflow.AZeroLowHSmallStrip

open Agent107.FoldedTransducer
set_option autoImplicit false

example :
    ∀ (s t : Nat → State) (a : Nat → Nat)
      (_ht : ∀ r, r < 5 → Transition (s r) (a r) (t r))
      (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
      (_hP : (s 0).overflow = 1)
      (_hdelay : (s 0).delay.toNat ≤ 4)
      (_hL : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
      (_hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
      (_hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
      (_hI : (s 4).high = 1), False :=
  Direct196Overflow.AZeroLowHSmallStrip.small_delay_upper_strip_impossible

#print axioms Direct196Overflow.AZeroLowHSmallStrip.small_delay_upper_strip_impossible
