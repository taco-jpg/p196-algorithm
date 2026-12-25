import P196.Direct196Overflow.AZeroNineRunBalance
open FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q Q : Nat → Nat) (L j B : Nat)
    (_ha : Admissible L q) (_hA : Admissible (L+1) Q)
    (_hcols : ∀ i, i < L+1 → Q i = nextColumns q L i)
    (_hg : DecimalDigits.carry q L = 1)
    (_hroom : 2*j ≤ L)
    (_hl : (actualState (L+1) Q j).low = 1)
    (_hh : (actualState (L+1) Q j).high = 0)
    (_hB : 1 ≤ B) (_hB8 : B ≤ 8)
    (_hbalance : (actualState L q j).delay.toNat+
      (actualState L q j).low = B+(actualState L q j).high),
    ∃ k b, j ≤ k ∧ 2*k ≤ L ∧
      (actualState (L+1) Q k).low = 1 ∧
      (actualState (L+1) Q k).high = 0 ∧ Q k ≠ 9 ∧
      (∀ i, j ≤ i → i < k → Q i = 9) ∧
      (b = B ∨ b+B = 9) ∧ 1 ≤ b ∧ b ≤ 8 ∧
      (actualState L q k).delay.toNat+
        (actualState L q k).low = b+(actualState L q k).high :=
  @Direct196Overflow.AZeroNineRunBalance.actual_first_non_nine_exit_with_balance

#print axioms Direct196Overflow.AZeroNineRunBalance.actual_first_non_nine_exit_with_balance
