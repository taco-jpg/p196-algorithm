import P196.Direct196Overflow.AZeroLowHUpperNineActual

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHUpperNine
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (_hp : UpperNine (fun r => actualState (W (r+1)) (q (r+1)) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11), q 2 j = 9 ∧ q 3 j = 9 ∧ q 4 j = 18 ∧ q 5 j = 16 ∧ q 6 j = 14 ∧
      q 7 j = 9 ∧ q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0 ∧
      (actualState (W 6) (q 6) j).high = 1 ∧
      UpperZero (fun r => actualState (W (r+1)) (q (r+1)) (j+1)) :=
  @Direct196Overflow.AZeroLowHUpperNineActual.physical_upper_balance_nine_forces_nine

#print axioms Direct196Overflow.AZeroLowHUpperNineActual.physical_upper_balance_nine_forces_nine

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (_hp : UpperZero (fun r => actualState (W (r+1)) (q (r+1)) j))
    (_hg : q 7 j = 9) (_hb : q 10 j = 0 ∨ q 10 j = 11), q 1 j = (actualState (W 6) (q 6) j).high+
      9*(actualState (W 1) (q 1) j).high ∧
    q 2 j = (actualState (W 6) (q 6) j).high ∧
    q 3 j = 2+(actualState (W 6) (q 6) j).high ∧
    q 4 j = 5+2*(actualState (W 6) (q 6) j).high ∧
    q 5 j = 11+5*(actualState (W 6) (q 6) j).high ∧
    q 6 j = 4+9*(actualState (W 6) (q 6) j).high ∧
    q 7 j = 9 ∧ q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0 ∧
    SmallUpper (actualState (W 6) (q 6) j).high
      (fun r => actualState (W (r+1)) (q (r+1)) (j+1)) :=
  @Direct196Overflow.AZeroLowHUpperNineActual.physical_upper_zero_nine_transports

#print axioms Direct196Overflow.AZeroLowHUpperNineActual.physical_upper_zero_nine_transports

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (_hp : SmallUpper 0 (fun r => actualState (W (r+1)) (q (r+1)) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11), False :=
  @Direct196Overflow.AZeroLowHUpperNineActual.physical_small_upper_zero_binary_impossible

#print axioms Direct196Overflow.AZeroLowHUpperNineActual.physical_small_upper_zero_binary_impossible
