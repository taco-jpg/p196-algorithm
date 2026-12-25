import P196.Direct196Overflow.AZeroBalanceFourExit

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hH : (s 0).overflow = 1)
    (_hl : (s 0).low ≤ 1)
    (_hbalance : (s 0).delay.toNat+(s 0).low = 4+(s 0).high)
    (_hG : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (_hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_hbinary : a 4 = 0 ∨ a 4 = 11)
    (_hg6 : a 1 = 6), (t 0).overflow = 1 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 1) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧
        (t 2).delay.toNat = 4+(t 2).high) ∧
      ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 1) ∧
      (((s 0).high = 0 ∧ a 0 = 2 ∧ (t 0).low = 0 ∧
        (t 0).delay.toNat = 2+(t 0).high) ∨
       ((s 0).high = 1 ∧ a 0 = 11 ∧ (t 0).delay.toNat ≤ 2)) :=
  @Direct196Overflow.AZeroBalanceFourExit.balance_four_six_next_cases

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hwidth : W 7 = W 6+1)
    (_hfit : ∀ r, 6 ≤ r → r < 11 → j+1 < W r)
    (_hroom : 2*j ≤ W 6)
    (_hH : (actualState (W 6) (q 6) j).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        4+(actualState (W 6) (q 6) j).high)
    (_hG : (actualState (W 7) (q 7) j).overflow = 0 ∧
      (actualState (W 7) (q 7) j).low = 1 ∧
      (actualState (W 7) (q 7) j).high = 0)
    (_hF : (actualState (W 8) (q 8) j).overflow = 1 ∧
      (actualState (W 8) (q 8) j).low = 1 ∧
      (actualState (W 8) (q 8) j).high = 1 ∧
      (actualState (W 8) (q 8) j).delay.toNat = 0)
    (_hE : (actualState (W 9) (q 9) j).overflow = 0 ∧
      (actualState (W 9) (q 9) j).low = 0 ∧
      (actualState (W 9) (q 9) j).high = 0)
    (_hbinary : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hnotnine : q 7 j ≠ 9), q 7 j = 4 :=
  @Direct196Overflow.AZeroBalanceFourExit.physical_balance_four_non_nine_is_four

#print axioms Direct196Overflow.AZeroBalanceFourExit.balance_four_six_next_cases
#print axioms Direct196Overflow.AZeroBalanceFourExit.physical_balance_four_non_nine_is_four

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hH : (s 0).overflow = 1)
    (_hl : (s 0).low ≤ 1)
    (_hbalance : (s 0).delay.toNat+(s 0).low = 4+(s 0).high)
    (_hG : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (_hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_hbinary : a 4 = 0 ∨ a 4 = 11)
    (_hg4 : a 1 = 4), ((a 0 = 0 ∧ (s 0).high = 0) ∨
      (a 0 = 9 ∧ (s 0).low = 1 ∧ (s 0).high = 1)) ∧
      ((t 0).overflow = 1 ∧ (t 0).low ≤ 1 ∧ (t 0).high ≤ 1 ∧
        (t 0).delay.toNat+(t 0).low = (t 0).high) ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧
        (t 2).high = 1 ∧ (t 2).delay.toNat = 0) ∧
      ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0) ∧
      a 2 = 9 ∧ a 3 = 0 ∧ a 4 = 0 :=
  @Direct196Overflow.AZeroBalanceFourExit.balance_four_four_resets_suffix

#print axioms Direct196Overflow.AZeroBalanceFourExit.balance_four_four_resets_suffix
