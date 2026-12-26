import P196.Direct196Overflow.AZeroBalanceSevenZeroTail
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBalanceSevenZeroTail
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hh : (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
      (s 0).delay.toNat+(s 0).low = 7+(s 0).high)
    (_hg : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (_hf : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).delay.toNat = 4+(s 2).high)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (_hb : a 4 = 0 ∨ a 4 = 11),
    a 1 = 7 ∧ a 2 = 14 ∧ a 3 = 10 ∧ a 4 = 0 ∧
    (s 2).high = 1 ∧ a 0 = 9*(s 0).high ∧
    ((t 0).overflow = 1 ∧ (t 0).low = (s 0).high ∧
      (t 0).high ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low = (t 0).high) ∧
    ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0) ∧
    ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧ (t 2).high ≤ 1 ∧
      (t 2).delay.toNat = 4+(t 2).high) ∧
    ((t 3).overflow = 0 ∧ (t 3).low = 1 ∧ (t 3).high = 0) :=
  @Direct196Overflow.AZeroBalanceSevenZeroTail.balance_seven_zero_tail_step

#print axioms Direct196Overflow.AZeroBalanceSevenZeroTail.balance_seven_zero_tail_step

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hh : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧ (s 0).high ≤ 1 ∧
      (s 0).delay.toNat+(s 0).low = (s 0).high)
    (_hg : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (_hf : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).delay.toNat = 4+(s 2).high)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (_hb : a 4 = 0 ∨ a 4 = 11),
    a 3 = 5 ∧ a 4 = 11 ∧ a 0 = a 1+9*(s 0).high ∧
    ((t 0).overflow = 1 ∧ (t 0).low = (s 0).high ∧ (t 0).high ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low = a 1+(t 0).high) ∧
    ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0) ∧
    (((s 2).high = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
      (s 0).high = 0 ∧ a 0 = 0 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 0 ∧ (t 2).high ≤ 1 ∧
        (t 2).delay.toNat = (t 2).high)) ∨
     ((s 2).high = 1 ∧ a 1 = 4 ∧ a 2 = 9 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 1) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧ (t 2).high = 1 ∧
        (t 2).delay.toNat = 0))) :=
  @Direct196Overflow.AZeroBalanceSevenZeroTail.zero_balance_low_E_tail_step
#print axioms Direct196Overflow.AZeroBalanceSevenZeroTail.zero_balance_low_E_tail_step

example :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_hg : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 0)
    (_hf : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).delay.toNat = 4+(s 1).high)
    (_hE : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (_hb : a 3 = 0 ∨ a 3 = 11),
    ((s 1).high = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 5 ∧ a 3 = 11 ∧
      (t 0).high = 0 ∧ (t 2).high = 0) ∨
    ((s 1).high = 1 ∧ a 0 = 4 ∧ a 1 = 9 ∧ a 2 = 5 ∧ a 3 = 11 ∧
      (t 0).high = 1 ∧ (t 1).high = 1 ∧ (t 2).high = 0) :=
  @Direct196Overflow.AZeroBalanceSevenZeroTail.low_E_three_row_tail_cases

#print axioms Direct196Overflow.AZeroBalanceSevenZeroTail.low_E_three_row_tail_cases
