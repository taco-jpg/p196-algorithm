import P196.Direct196Overflow.AZeroForkPB3FourNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroForkPB4Four
open Direct196Overflow.AZeroForkPB3FourNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkPB4FourFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hg4 : a 7 = 4),
    ForkPB3FourContinuation s t u a b :=
  @Direct196Overflow.AZeroForkPB3FourNext.fork_pb3_four_two_columns
#print axioms Direct196Overflow.AZeroForkPB3FourNext.fork_pb3_four_two_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkPB4FourFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hg4 : q 7 j = 4),
    ForkPB3FourContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => actualState (W r) (q r) (j+2))
      (fun r => q r j) (fun r => q r (j+1)) :=
  @Direct196Overflow.AZeroForkPB3FourNext.physical_fork_pb3_four_two_columns
#print axioms Direct196Overflow.AZeroForkPB3FourNext.physical_fork_pb3_four_two_columns
