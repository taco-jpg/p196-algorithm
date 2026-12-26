import P196.Direct196Overflow.AZeroZeroOneFullExit

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroOneFullExit
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L : Nat) (_ha : Admissible L q)
    (_hc : DecimalDigits.carry q L = 0), (actualState L q (L-1)).high = 0 :=
  @Direct196Overflow.AZeroZeroOneFullExit.actual_nongrowth_last_high_zero

#print axioms Direct196Overflow.AZeroZeroOneFullExit.actual_nongrowth_last_high_zero

example : ∀ (q : Nat → Nat) (L j : Nat)
    (_ha : Admissible L q) (_hc : DecimalDigits.carry q L = 0)
    (_hl : (actualState L q j).low = 0)
    (_hh : (actualState L q j).high = 1), ∃ k, j ≤ k ∧ k < L-1 ∧
      (actualState L q k).low = 0 ∧
      (actualState L q k).high = 1 ∧
      q k ≠ 9 ∧ ∀ i, j ≤ i → i < k → q i = 9 :=
  @Direct196Overflow.AZeroZeroOneFullExit.actual_first_zero_one_full_exit

#print axioms Direct196Overflow.AZeroZeroOneFullExit.actual_first_zero_one_full_exit

