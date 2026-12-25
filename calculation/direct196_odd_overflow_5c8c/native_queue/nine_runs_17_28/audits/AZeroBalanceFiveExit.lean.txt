import P196.Direct196Overflow.AZeroBalanceFiveExit

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (_hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 1 ∧ (s 1).delay.toNat = 0)
    (_hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_hnine : a 0 = 9)
    (_hbinary : a 3 = 0 ∨ a 3 = 11), a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      ((t 0).overflow = 0 ∧ (t 0).low = 1 ∧ (t 0).high = 0) ∧
      ((t 1).overflow = 1 ∧ (t 1).low = 1 ∧
        (t 1).high = 1 ∧ (t 1).delay.toNat = 0) ∧
      ((t 2).overflow = 0 ∧ (t 2).low = 0 ∧ (t 2).high = 0) :=
  @Direct196Overflow.AZeroBalanceFiveExit.nine_tail_preserves_ports

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht' : ∀ r, r < 4 → Transition (t r) (b r) (u r))
    (_he' : ∀ r, r < 4 → emit (t r) (b r) (u r).high = b (r+1))
    (_hH : (s 0).overflow = 1)
    (_hl : (s 0).low ≤ 1)
    (_hbalance : (s 0).delay.toNat+(s 0).low = 5+(s 0).high)
    (_hG : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (_hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_haBinary : a 4 = 0 ∨ a 4 = 11)
    (_hbBinary : b 4 = 0 ∨ b 4 = 11), ((s 0).low = 1 ∧ (s 0).high = 0 ∧ a 0 = 9 ∧
      Direct196Overflow.AZeroAbsorbingLow.LowTrapped (t 0) (t 1)) ∨
      a 1 = 9 :=
  @Direct196Overflow.AZeroBalanceFiveExit.balance_five_two_columns_trap_or_nine

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 6 ≤ r → r < 11 → j+1 < W r)
    (_hwidth : W 6 ≤ W 7)
    (_hroom : 2*j ≤ W 6)
    (_hH : (actualState (W 6) (q 6) j).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
      5+(actualState (W 6) (q 6) j).high)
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
    (_hbinary : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11), q 7 j = 9 :=
  @Direct196Overflow.AZeroBalanceFiveExit.physical_balance_five_forces_nine

#print axioms Direct196Overflow.AZeroBalanceFiveExit.nine_tail_preserves_ports
#print axioms Direct196Overflow.AZeroBalanceFiveExit.balance_five_two_columns_trap_or_nine
#print axioms Direct196Overflow.AZeroBalanceFiveExit.physical_balance_five_forces_nine

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (_hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 1 ∧ (s 1).delay.toNat = 0)
    (_hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (_hbinary : a 3 = 0 ∨ a 3 = 11), (a 0 = 4 ∧ a 1 = 9 ∧ a 2 = 0 ∧
      (t 0).high = 0 ∧ (t 1).high = 1 ∧ (t 2).high = 0) ∨
    (a 0 = 6 ∧ a 1 = 14 ∧ a 2 = 5 ∧
      (t 0).high = 1 ∧ (t 2).high = 1) ∨
    (a 0 = 9 ∧ a 1 = 9 ∧ a 2 = 0 ∧
      (t 0).high = 0 ∧ (t 1).high = 1 ∧ (t 2).high = 0) :=
  @Direct196Overflow.AZeroBalanceFiveExit.tail_cases

#print axioms Direct196Overflow.AZeroBalanceFiveExit.tail_cases
