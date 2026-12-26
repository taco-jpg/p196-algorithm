import P196.Direct196Overflow.AZeroFourteenNineForkFour
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFourteenNineForced
open Direct196Overflow.AZeroFourteenNineForkFour
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hs : FourteenNineFork s 0)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hg4 : a 7 = 4),
    (s 6).high = 0 ∧ ForkZeroFourColumn s a ∧ ForkZeroFourSurvivor t :=
  @Direct196Overflow.AZeroFourteenNineForkFour.fork_zero_first_four

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hs : FourteenNineFork (fun r => actualState (W r) (q r) j) 0)
    (_hb : q 10 j = 0 ∨ q 10 j = 11) (_hg4 : q 7 j = 4),
    (actualState (W 6) (q 6) j).high = 0 ∧
    ForkZeroFourColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkZeroFourSurvivor (fun r => actualState (W r) (q r) (j+1)) :=
  @Direct196Overflow.AZeroFourteenNineForkFour.physical_fork_zero_first_four

#print axioms Direct196Overflow.AZeroFourteenNineForkFour.fork_zero_first_four
#print axioms Direct196Overflow.AZeroFourteenNineForkFour.physical_fork_zero_first_four
