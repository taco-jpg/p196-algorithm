import P196.Direct196Overflow.AZeroForkPB4Nine
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroForkBareHighNineNext
open Direct196Overflow.AZeroForkPB4Nine
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_ht2 : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_he2 : ∀ r, 1 ≤ r → r < 10 → emit (u r) (c r) (v r).high = c (r+1))
    (_hs : ForkBareHighNineNextFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11)
    (_hb1 : b 10 = 0 ∨ b 10 = 11) (_hb2 : c 10 = 0 ∨ c 10 = 11)
    (_hg9 : a 7 = 9),
    (s 6).high = 0 ∧ ForkPB4NineColumn s a ∧
    ForkPB4NineFollower t ∧ (t 1).low = (s 1).high :=
  Direct196Overflow.AZeroForkPB4Nine.fork_pb4_first_nine_three_columns
#print axioms Direct196Overflow.AZeroForkPB4Nine.fork_pb4_first_nine_three_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hs : ForkBareHighNineNextFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hb2 : q 10 (j+2) = 0 ∨ q 10 (j+2) = 11)
    (_hg9 : q 7 j = 9),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkPB4NineColumn
      (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkPB4NineFollower (fun r => actualState (W r) (q r) (j+1)) ∧
    (actualState (W 1) (q 1) (j+1)).low =
      (actualState (W 1) (q 1) j).high :=
  Direct196Overflow.AZeroForkPB4Nine.physical_fork_pb4_first_nine_three_columns
#print axioms Direct196Overflow.AZeroForkPB4Nine.physical_fork_pb4_first_nine_three_columns

