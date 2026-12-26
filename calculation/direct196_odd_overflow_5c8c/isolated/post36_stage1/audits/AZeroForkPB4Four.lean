import P196.Direct196Overflow.AZeroForkPB4Four
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow
open Direct196Overflow.AZeroForkBareHighNineNext
open Direct196Overflow.AZeroForkPB4Four
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighNineNextFollower s) (_hb0 : a 10 = 0 ∨ a 10 = 11)
    (_hg4 : a 7 = 4),
    (s 6).high = 0 ∧ ForkPB4FourColumn s a ∧
    ForkPB4FourFollower t ∧ (t 1).low = (s 1).high :=
  Direct196Overflow.AZeroForkPB4Four.fork_pb4_first_four_two_columns
#print axioms Direct196Overflow.AZeroForkPB4Four.fork_pb4_first_four_two_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkBareHighNineNextFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11) (_hg4 : q 7 j = 4),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkPB4FourColumn
      (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkPB4FourFollower (fun r => actualState (W r) (q r) (j+1)) ∧
    (actualState (W 1) (q 1) (j+1)).low =
      (actualState (W 1) (q 1) j).high :=
  Direct196Overflow.AZeroForkPB4Four.physical_fork_pb4_first_four_two_columns
#print axioms Direct196Overflow.AZeroForkPB4Four.physical_fork_pb4_first_four_two_columns

