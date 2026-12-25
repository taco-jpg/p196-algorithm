import P196.Direct196Overflow.AZeroPhysicalCarryPropagation
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false

example : ∀
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 7 → Admissible (W r) (q r))
    (_hfit : ∀ r, r < 7 → j < W r)
    (_hmap : ∀ r, r < 6 → nextColumns (q r) (W r) j = q (r+1) j)
    (_hp : carry (q 0) (W 0) = 1 ∧
      (actualState (W 0) (q 0) j).delay.toNat ≤ 4)
    (_hl : carry (q 1) (W 1) = 0 ∧ carry (q 1) j = 0 ∧
      carry (q 1) (W 1-j) = 1)
    (_hk : carry (q 2) (W 2) = 0 ∧ carry (q 2) j = 1 ∧
      carry (q 2) (W 2-j) = 1)
    (_hj : carry (q 3) (W 3) = 0 ∧ carry (q 3) j = 0)
    (_hi : carry (q 4) (W 4) = 0 ∧ carry (q 4) j = 1),
    carry (q 3) (W 3-j) = 0 ∧ carry (q 4) (W 4-j) = 0 ∧
      carry (q 5) (W 5-j) = 0 :=
  @Direct196Overflow.AZeroPhysicalCarryPropagation.physical_small_delay_zero_high

example : ∀
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 7 → Admissible (W r) (q r))
    (_hfit : ∀ r, r < 7 → j < W r)
    (_hmap : ∀ r, r < 6 → nextColumns (q r) (W r) j = q (r+1) j)
    (_hp : carry (q 0) (W 0) = 1 ∧
      (actualState (W 0) (q 0) j).delay.toNat ≤ 4)
    (_hl : carry (q 1) (W 1) = 0 ∧ carry (q 1) j = 0 ∧
      carry (q 1) (W 1-j) = 1)
    (_hk : carry (q 2) (W 2) = 0 ∧ carry (q 2) j = 1 ∧
      carry (q 2) (W 2-j) = 1)
    (_hj : carry (q 3) (W 3) = 0 ∧ carry (q 3) j = 0)
    (_hi : carry (q 4) (W 4) = 0 ∧ carry (q 4) j = 1)
    (_hh : carry (q 5) (W 5) = 1)
    (_hg : carry (q 6) (W 6-j) = 1),
    5 ≤ carry (q 5) j + (actualState (W 5) (q 5) j).delay.toNat :=
  @Direct196Overflow.AZeroPhysicalCarryPropagation.physical_generalized_delay_lower

#print axioms Direct196Overflow.AZeroPhysicalCarryPropagation.physical_small_delay_zero_high
#print axioms Direct196Overflow.AZeroPhysicalCarryPropagation.physical_generalized_delay_lower
