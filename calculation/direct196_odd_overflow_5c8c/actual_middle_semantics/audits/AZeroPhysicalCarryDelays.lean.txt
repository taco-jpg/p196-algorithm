import P196.Direct196Overflow.AZeroPhysicalCarryDelays
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroPhysicalCarryDelays
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 3 → Admissible (W r) (q r))
    (_hfit : ∀ r, r < 3 → j < W r)
    (_hmap : ∀ r, r < 2 → nextColumns (q r) (W r) j = q (r+1) j)
    (_hpg : carry (q 0) (W 0) = 1)
    (_hlg : carry (q 1) (W 1) = 0)
    (_hll : carry (q 1) j = 1)
    (_hlh : carry (q 1) (W 1-j) = 1)
    (_hkh : carry (q 2) (W 2-j) = 1),
    5 ≤ (actualState (W 0) (q 0) j).delay.toNat :=
  @physical_three_row_delay_lower

example : ∀ (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 7 → Admissible (W r) (q r))
    (_hfit : ∀ r, r < 7 → j < W r)
    (_hmap : ∀ r, r < 6 → nextColumns (q r) (W r) j = q (r+1) j)
    (_hp : carry (q 0) (W 0) = 1 ∧
      (actualState (W 0) (q 0) j).delay.toNat = 0)
    (_hl : carry (q 1) (W 1) = 0 ∧ carry (q 1) j = 0 ∧
      carry (q 1) (W 1-j) = 1)
    (_hk : carry (q 2) (W 2) = 0 ∧ carry (q 2) j = 1 ∧
      carry (q 2) (W 2-j) = 1)
    (_hj : carry (q 3) (W 3) = 0 ∧ carry (q 3) j = 0)
    (_hi : carry (q 4) (W 4) = 0 ∧ carry (q 4) j = 1)
    (_hh : carry (q 5) (W 5) = 1)
    (_hg : carry (q 6) (W 6-j) = 1),
    5 ≤ carry (q 5) j + (actualState (W 5) (q 5) j).delay.toNat :=
  @physical_seven_row_delay_lower

#print axioms physical_three_row_delay_lower
#print axioms physical_seven_row_delay_lower
