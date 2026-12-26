import P196.Direct196Overflow.AZeroZeroOneNineBalance
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroOneNineBalance
set_option autoImplicit false
set_option Elab.async false

example : ∀ (h g : Nat → Nat) (L j : Nat)
    (_ha : Admissible L h) (_hga : Admissible (L+1) g)
    (_hcols : ∀ i, i < L+1 → g i = nextColumns h L i)
    (_hroom : 2*j ≤ L)
    (_hg : (actualState L h j).overflow = 1)
    (_hbalance : (actualState L h j).delay.toNat+
      (actualState L h j).low = 5+(actualState L h j).high)
    (_hl : (actualState (L+1) g j).low = 0)
    (_hh : (actualState (L+1) g j).high = 1), ∃ k, j ≤ k ∧ 2*k ≤ L ∧
      (actualState (L+1) g k).low = 0 ∧
      (actualState (L+1) g k).high = 1 ∧
      g k ≠ 9 ∧
      (∀ i, j ≤ i → i < k → g i = 9) ∧
      (((k-j)%2 = 0 ∧ (actualState L h k).delay.toNat+
          (actualState L h k).low = 5+(actualState L h k).high) ∨
       ((k-j)%2 = 1 ∧ (actualState L h k).delay.toNat+
          (actualState L h k).low = 4+(actualState L h k).high)) :=
  @Direct196Overflow.AZeroZeroOneNineBalance.actual_first_zero_one_exit_balance_five_parity

#print axioms Direct196Overflow.AZeroZeroOneNineBalance.actual_first_zero_one_exit_balance_five_parity

example : ∀ (h : Nat → Nat) (L j k : Nat)
    (_ha : Admissible L h) (_hjk : j ≤ k) (_hk : k ≤ L)
    (_hg : (actualState L h j).overflow = 1)
    (_hbalance : (actualState L h j).delay.toNat+
      (actualState L h j).low = 5+(actualState L h j).high)
    (_prefix : ∀ i, j ≤ i → i < k → nextColumns h L i = 9), ((k-j)%2 = 0 ∧ (actualState L h k).delay.toNat+
        (actualState L h k).low = 5+(actualState L h k).high) ∨
    ((k-j)%2 = 1 ∧ (actualState L h k).delay.toNat+
        (actualState L h k).low = 4+(actualState L h k).high) :=
  @Direct196Overflow.AZeroZeroOneNineBalance.actual_nine_prefix_balance_five_parity

#print axioms Direct196Overflow.AZeroZeroOneNineBalance.actual_nine_prefix_balance_five_parity
