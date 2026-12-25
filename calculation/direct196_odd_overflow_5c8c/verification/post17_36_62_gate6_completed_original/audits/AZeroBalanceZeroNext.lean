import P196.Direct196Overflow.AZeroBalanceZeroNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroNineRunSuffix
open Direct196Overflow.AZeroNineRunFour
open Direct196Overflow.AZeroBalanceZeroNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hH : (s 0).overflow = 1) (_hl : (s 0).low ≤ 1)
    (_hbalance : (s 0).delay.toNat+(s 0).low = (s 0).high)
    (_hG : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (_hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_hbinary : a 4 = 0 ∨ a 4 = 11), ZeroTailNext s t a :=
  @Direct196Overflow.AZeroBalanceZeroNext.balance_zero_binary_tail_next_cases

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
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧ (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          4+(actualState (W 6) (q 6) k).high
      ∧ ExitReset W q k ∧
      ZeroTailNext
        (fun r => actualState (W (r+6)) (q (r+6)) (k+1))
        (fun r => actualState (W (r+6)) (q (r+6)) ((k+1)+1))
        (fun r => q (r+6) (k+1)) :=
  @Direct196Overflow.AZeroBalanceZeroNext.actual_first_four_has_even_prefix_and_next_cases

#print axioms Direct196Overflow.AZeroBalanceZeroNext.balance_zero_binary_tail_next_cases
#print axioms Direct196Overflow.AZeroBalanceZeroNext.actual_first_four_has_even_prefix_and_next_cases
