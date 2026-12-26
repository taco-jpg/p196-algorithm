import P196.Direct196Overflow.AZeroForkOneHighINext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroForkOneNineNext
open Direct196Overflow.AZeroForkOneHighINext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkOneNineFollower s 0)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    (t 1).low = (s 1).high ∧ ForkOneHighIColumn s a ∧
      ForkOneHighIFollower t (s 6).high ∧
      ((s 6).high = 0 → (s 1).high = 0 ∧ (t 1).low = 0 ∧
        (t 1).high = 1 ∧ (t 1).delay.toNat = 8) :=
  @Direct196Overflow.AZeroForkOneHighINext.fork_one_high_i_two_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkOneNineFollower (fun r => actualState (W r) (q r) j) 0)
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    (actualState (W 1) (q 1) (j+1)).low = (actualState (W 1) (q 1) j).high ∧
    ForkOneHighIColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkOneHighIFollower (fun r => actualState (W r) (q r) (j+1))
      (actualState (W 6) (q 6) j).high ∧
    ((actualState (W 6) (q 6) j).high = 0 →
      (actualState (W 1) (q 1) j).high = 0 ∧
      (actualState (W 1) (q 1) (j+1)).low = 0 ∧
      (actualState (W 1) (q 1) (j+1)).high = 1 ∧
      (actualState (W 1) (q 1) (j+1)).delay.toNat = 8) :=
  @Direct196Overflow.AZeroForkOneHighINext.physical_fork_one_high_i_two_columns

#print axioms Direct196Overflow.AZeroForkOneHighINext.fork_one_high_i_two_columns
#print axioms Direct196Overflow.AZeroForkOneHighINext.physical_fork_one_high_i_two_columns
