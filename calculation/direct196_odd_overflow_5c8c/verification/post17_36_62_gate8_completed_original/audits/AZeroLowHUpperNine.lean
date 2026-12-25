import P196.Direct196Overflow.AZeroLowHUpperNine

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHUpperNine
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : UpperNine s) (_hb : a 9 = 0 ∨ a 9 = 11), a 1 = 9 ∧ a 2 = 9 ∧ a 3 = 18 ∧ a 4 = 16 ∧ a 5 = 14 ∧
      a 6 = 9 ∧ a 7 = 9 ∧ a 8 = 0 ∧ a 9 = 0 ∧
      (s 5).high = 1 ∧ UpperZero t :=
  @Direct196Overflow.AZeroLowHUpperNine.upper_balance_nine_forces_nine

#print axioms Direct196Overflow.AZeroLowHUpperNine.upper_balance_nine_forces_nine

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : UpperZero s) (_hg : a 6 = 9) (_hb : a 9 = 0 ∨ a 9 = 11), a 0 = (s 5).high+9*(s 0).high ∧
    a 1 = (s 5).high ∧ a 2 = 2+(s 5).high ∧
    a 3 = 5+2*(s 5).high ∧ a 4 = 11+5*(s 5).high ∧
    a 5 = 4+9*(s 5).high ∧ a 6 = 9 ∧ a 7 = 9 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    SmallUpper (s 5).high t :=
  @Direct196Overflow.AZeroLowHUpperNine.upper_zero_nine_transports

#print axioms Direct196Overflow.AZeroLowHUpperNine.upper_zero_nine_transports

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : SmallUpper 0 s) (_hb : a 9 = 0 ∨ a 9 = 11), False :=
  @Direct196Overflow.AZeroLowHUpperNine.small_upper_zero_binary_impossible

#print axioms Direct196Overflow.AZeroLowHUpperNine.small_upper_zero_binary_impossible
