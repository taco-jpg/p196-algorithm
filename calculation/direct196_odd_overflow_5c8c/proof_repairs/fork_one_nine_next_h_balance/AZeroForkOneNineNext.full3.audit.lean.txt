import P196.Direct196Overflow.AZeroForkOneNineNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroForkNineLowNext
open Direct196Overflow.AZeroForkOneNineNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hs : ForkNineOneFollower s)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hg9 : a 7 = 9),
    ForkOneNineColumn s a ∧ ForkOneNineFollower t (s 6).high :=
  @Direct196Overflow.AZeroForkOneNineNext.fork_one_first_nine

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkNineOneFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hg9 : a 7 = 9),
    (s 6).high = 0 ∧ ForkOneNineColumn s a ∧ ForkOneNineFollower t 0 :=
  @Direct196Overflow.AZeroForkOneNineNext.fork_one_first_nine_two_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : ForkNineOneFollower (fun r => actualState (W r) (q r) j))
    (_hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hg9 : q 7 j = 9),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkOneNineColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkOneNineFollower (fun r => actualState (W r) (q r) (j+1)) 0 :=
  @Direct196Overflow.AZeroForkOneNineNext.physical_fork_one_first_nine_two_columns

#print axioms Direct196Overflow.AZeroForkOneNineNext.fork_one_first_nine
#print axioms Direct196Overflow.AZeroForkOneNineNext.fork_one_first_nine_two_columns
#print axioms Direct196Overflow.AZeroForkOneNineNext.physical_fork_one_first_nine_two_columns
