import P196.Direct196Overflow.AZeroBalanceFourEvenCenter
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (k : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hW6 : W 6 = 2*k) (_hW7 : W 7 = 2*k+1)
    (_hfit : ∀ r, 7 ≤ r → r < 11 → k < W r)
    (_hH : (actualState (W 6) (q 6) k).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) k).delay.toNat+
      (actualState (W 6) (q 6) k).low =
        4+(actualState (W 6) (q 6) k).high)
    (_hG : (actualState (W 7) (q 7) k).overflow = 0 ∧
      (actualState (W 7) (q 7) k).low = 1 ∧
      (actualState (W 7) (q 7) k).high = 0)
    (_hF : (actualState (W 8) (q 8) k).overflow = 1 ∧
      (actualState (W 8) (q 8) k).low = 1 ∧
      (actualState (W 8) (q 8) k).high = 1 ∧
      (actualState (W 8) (q 8) k).delay.toNat = 0)
    (_hE : (actualState (W 9) (q 9) k).overflow = 0 ∧
      (actualState (W 9) (q 9) k).low = 0 ∧
      (actualState (W 9) (q 9) k).high = 0)
    (_hbinary : q 10 k = 0 ∨ q 10 k = 11), False :=
  @Direct196Overflow.AZeroBalanceFourEvenCenter.physical_even_H_balance_four_impossible

#print axioms Direct196Overflow.AZeroBalanceFourEvenCenter.physical_even_H_balance_four_impossible
