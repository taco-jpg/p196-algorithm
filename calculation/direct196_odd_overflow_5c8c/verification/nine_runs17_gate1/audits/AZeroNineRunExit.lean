import P196.Direct196Overflow.AZeroNineRunExit
open FoldedDecimal
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L j : Nat)
    (_ha : Admissible L q) (_hroom : 2*j < L)
    (_hl : (actualState L q j).low = 1)
    (_hh : (actualState L q j).high = 0),
    ∃ k, j ≤ k ∧ 2*k < L ∧
      (actualState L q k).low = 1 ∧
      (actualState L q k).high = 0 ∧ q k ≠ 9 ∧
      ∀ i, j ≤ i → i < k → q i = 9 :=
  @Direct196Overflow.AZeroNineRunExit.actual_first_non_nine_exit

#print axioms Direct196Overflow.AZeroNineRunExit.actual_first_non_nine_exit
