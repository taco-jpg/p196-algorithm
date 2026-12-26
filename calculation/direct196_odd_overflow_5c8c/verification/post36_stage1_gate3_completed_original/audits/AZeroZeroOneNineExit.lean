import P196.Direct196Overflow.AZeroZeroOneNineExit
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroOneNineExit
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L j : Nat) (_ha : Admissible L q)
    (_hj : j < L)
    (_hl : (actualState L q j).low = 0)
    (_hh : (actualState L q j).high = 1)
    (_hn : q j = 9), (actualState L q (j+1)).low = 0 ∧
      (actualState L q (j+1)).high = 1 :=
  @Direct196Overflow.AZeroZeroOneNineExit.nine_next_ports_zero_one

#print axioms Direct196Overflow.AZeroZeroOneNineExit.nine_next_ports_zero_one

example : ∀ (q : Nat → Nat) (L j : Nat)
    (_ha : Admissible L q) (_hroom : 2*j < L)
    (_hl : (actualState L q j).low = 0)
    (_hh : (actualState L q j).high = 1)
    (_hn : q j = 9), 2*(j+1) < L :=
  @Direct196Overflow.AZeroZeroOneNineExit.actual_nine_zero_one_advances_room

#print axioms Direct196Overflow.AZeroZeroOneNineExit.actual_nine_zero_one_advances_room

example : ∀ (q : Nat → Nat) (L j : Nat)
    (_ha : Admissible L q) (_hroom : 2*j < L)
    (_hl : (actualState L q j).low = 0)
    (_hh : (actualState L q j).high = 1), ∃ k, j ≤ k ∧ 2*k < L ∧
      (actualState L q k).low = 0 ∧
      (actualState L q k).high = 1 ∧
      q k ≠ 9 ∧ ∀ i, j ≤ i → i < k → q i = 9 :=
  @Direct196Overflow.AZeroZeroOneNineExit.actual_first_non_nine_zero_one_exit

#print axioms Direct196Overflow.AZeroZeroOneNineExit.actual_first_non_nine_zero_one_exit

