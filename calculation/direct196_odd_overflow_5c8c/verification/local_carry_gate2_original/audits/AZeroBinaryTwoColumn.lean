import P196.Direct196Overflow.AZeroBinaryTwoColumn
set_option autoImplicit false
set_option Elab.async false
open Agent107.FoldedTransducer

example : ∀
    (s t : Nat → State) (a : Nat → Nat) (beta : Nat) (_hbeta : beta ≤ 1)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hP : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).high = beta ∧ (s 0).delay.toNat = 8+beta)
    (_hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (_hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (_hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1)
    (_hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = 0 ∧ (s 5).delay.toNat = 8)
    (_hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (_hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (_hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (_hbinary : a 9 = 0 ∨ a 9 = 11),
    (t 0).overflow = 1 ∧ (t 0).delay.toNat ≤ 3 ∧
      (t 1).overflow = 0 ∧ (t 1).low = 1 ∧
      (t 1).high = 1 ∧ (t 2).high = 1 :=
  @Direct196Overflow.AZeroBinaryTwoColumn.outer_one_one_zero_eta_next_ports

example : ∀
    (s t u : Nat → State) (a b : Nat → Nat) (beta : Nat) (_hbeta : beta ≤ 1)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hP : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).high = beta ∧ (s 0).delay.toNat = 8+beta)
    (_hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (_hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (_hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1)
    (_hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = 0 ∧ (s 5).delay.toNat = 8)
    (_hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (_hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (_hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (_hbinary : a 9 = 0 ∨ a 9 = 11)
    (_htnext : ∀ r, r < 9 → Transition (t r) (b r) (u r))
    (_henext : ∀ r, r < 9 → emit (t r) (b r) (u r).high = b (r+1)),
    False :=
  @Direct196Overflow.AZeroBinaryTwoColumn.outer_one_one_zero_eta_two_columns_impossible


#print axioms Direct196Overflow.AZeroBinaryTwoColumn.outer_one_one_zero_eta_next_ports
#print axioms Direct196Overflow.AZeroBinaryTwoColumn.outer_one_one_zero_eta_two_columns_impossible
