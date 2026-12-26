import P196.Direct196Overflow.AZeroForkBareHighCover
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow
open Direct196Overflow.AZeroForkBareNext
open Direct196Overflow.AZeroForkBareHighCover
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighFollower s) (_hb0 : a 10 = 0 ∨ a 10 = 11)
    (_hg4 : a 7 = 4),
    ForkBareHighFourColumn s a (s 6).high ∧
    ForkBareHighFourFollower t (s 1).high (s 6).high :=
  @Direct196Overflow.AZeroForkBareHighCover.fork_bare_high_first_four_two_columns

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    HighTrapped (u 6) (u 7) ∨ ForkBareHighContinuation s t a :=
  @Direct196Overflow.AZeroForkBareHighCover.fork_bare_high_two_columns_cover

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : ForkBareHighFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    ForkBareHighContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1)) (fun r => q r j) :=
  @Direct196Overflow.AZeroForkBareHighCover.physical_fork_bare_high_two_columns_cover

#print axioms Direct196Overflow.AZeroForkBareHighCover.fork_bare_high_first_four_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighCover.fork_bare_high_two_columns_cover
#print axioms Direct196Overflow.AZeroForkBareHighCover.physical_fork_bare_high_two_columns_cover

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hgrow : (s 6).overflow = 1) (_hlow : (s 6).low ≤ 1)
    (_hbalance : (s 6).delay.toNat+(s 6).low = 4+(s 6).high)
    (_g : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 0)
    (_f : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (_e : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hg6 : a 7 = 6), HighTrapped (u 6) (u 7) :=
  @Direct196Overflow.AZeroForkBareHighCover.balance_four_six_two_columns_high_trap

#print axioms Direct196Overflow.AZeroForkBareHighCover.balance_four_six_two_columns_high_trap
