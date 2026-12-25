import P196.Direct196Overflow.AZeroFourFollowerZero
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighIResetFourContinuation
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFourFollowerZero
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : FourFollower s 0)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11),
    HighTrapped (t 1) (t 2) ∨ HighTrapped (u 1) (u 2) ∨
      (ZeroDelayColumn a ∧ ZeroDelayFollower t) :=
  @Direct196Overflow.AZeroFourFollowerZero.four_follower_zero_two_columns

example :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidth : W 1 ≤ W 2) (_hroom : 2*(j+2) ≤ W 1)
    (_hp : FourFollower (fun r => actualState (W r) (q r) j) 0)
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hbn : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    ZeroDelayColumn (fun r => q r j) ∧
    ZeroDelayFollower (fun r => actualState (W r) (q r) (j+1)) :=
  @Direct196Overflow.AZeroFourFollowerZero.physical_four_follower_zero_two_columns

#print axioms Direct196Overflow.AZeroFourFollowerZero.four_follower_zero_two_columns
#print axioms Direct196Overflow.AZeroFourFollowerZero.physical_four_follower_zero_two_columns
