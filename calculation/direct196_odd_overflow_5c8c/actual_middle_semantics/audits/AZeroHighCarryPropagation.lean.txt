import P196.Direct196Overflow.AZeroHighCarryPropagation
open Agent107.FoldedTransducer
set_option autoImplicit false

example (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 7 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 6 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : (s 0).overflow = 1 ∧ (s 0).delay.toNat ≤ 4)
    (hl : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hk : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hj : (s 3).overflow = 0 ∧ (s 3).low = 0)
    (hi : (s 4).overflow = 0 ∧ (s 4).low = 1) :
    (s 3).high = 0 ∧ (s 4).high = 0 ∧ (s 5).high = 0 :=
  Direct196Overflow.AZeroHighCarryPropagation.small_delay_zero_high
    s t a ht he hp hl hk hj hi

example (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 7 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 6 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : (s 0).overflow = 1 ∧ (s 0).delay.toNat ≤ 4)
    (hl : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hk : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hj : (s 3).overflow = 0 ∧ (s 3).low = 0)
    (hi : (s 4).overflow = 0 ∧ (s 4).low = 1)
    (hh : (s 5).overflow = 1) (hg : (s 6).high = 1) :
    5 ≤ (s 5).low + (s 5).delay.toNat :=
  Direct196Overflow.AZeroHighCarryPropagation.coupled_delay_lower
    s t a ht he hp hl hk hj hi hh hg

example (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 7 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 6 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : (s 0).overflow = 1 ∧ (s 0).delay.toNat ≤ 4)
    (hl : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hk : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hj : (s 3).overflow = 0 ∧ (s 3).low = 0)
    (hi : (s 4).overflow = 0 ∧ (s 4).low = 1)
    (hh : (s 5).overflow = 1) (hg : (s 6).high = 1)
    (hsmall : (s 5).low + (s 5).delay.toNat ≤ 4) : False :=
  Direct196Overflow.AZeroHighCarryPropagation.no_small_delay_column
    s t a ht he hp hl hk hj hi hh hg hsmall

#print axioms Direct196Overflow.AZeroHighCarryPropagation.small_delay_zero_high
#print axioms Direct196Overflow.AZeroHighCarryPropagation.coupled_delay_lower
#print axioms Direct196Overflow.AZeroHighCarryPropagation.no_small_delay_column
