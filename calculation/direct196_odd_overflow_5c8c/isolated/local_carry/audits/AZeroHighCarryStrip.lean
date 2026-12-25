import P196.Direct196Overflow.AZeroHighCarryStrip
open Agent107.FoldedTransducer Direct196Overflow.AZeroHighCarryStrip
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 7 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 6 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : (s 0).overflow = 1 ∧ (s 0).delay.toNat = 0)
    (_hl : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (_hk : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (_hj : (s 3).overflow = 0 ∧ (s 3).low = 0)
    (_hi : (s 4).overflow = 0 ∧ (s 4).low = 1)
    (_hh : (s 5).overflow = 1)
    (_hg : (s 6).high = 1),
    5 ≤ (s 5).low + (s 5).delay.toNat :=
  @coupled_delay_lower

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 7 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 6 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : (s 0).overflow = 1 ∧ (s 0).delay.toNat = 0)
    (_hl : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (_hk : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (_hj : (s 3).overflow = 0 ∧ (s 3).low = 0)
    (_hi : (s 4).overflow = 0 ∧ (s 4).low = 1)
    (_hh : (s 5).overflow = 1)
    (_hg : (s 6).high = 1)
    (_hsmall : (s 5).low + (s 5).delay.toNat ≤ 4), False :=
  @no_small_delay_column

#print axioms coupled_delay_lower
#print axioms no_small_delay_column
