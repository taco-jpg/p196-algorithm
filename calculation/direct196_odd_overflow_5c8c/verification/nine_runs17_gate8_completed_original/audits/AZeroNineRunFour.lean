import P196.Direct196Overflow.AZeroNineRunFour
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineRunSuffix
open Direct196Overflow.AZeroNineRunFour
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hwidth : W 7 = W 6+1)
    (_hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (_hsize : 3 ≤ W 6)
    (_hroom : 2*j ≤ W 6)
    (_hg : (actualState (W 6) (q 6) j).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        4+(actualState (W 6) (q 6) j).high)
    (_htail : TailPorts W q j)
    (_hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11),
    ∃ k, j ≤ k ∧ 2*k < W 6 ∧ q 7 k = 4 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          4+(actualState (W 6) (q 6) k).high
      ∧ ExitReset W q k :=
  Direct196Overflow.AZeroNineRunFour.actual_first_non_nine_is_four_with_reset

#print axioms Direct196Overflow.AZeroNineRunFour.actual_first_non_nine_is_four_with_reset
