import P196.Direct196Overflow.AZeroZeroDelayFourteen
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroFourFollowerZero
open Direct196Overflow.AZeroZeroDelayFourteen
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_ht2 : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_he2 : ∀ r, 1 ≤ r → r < 10 → emit (u r) (c r) (v r).high = c (r+1))
    (_hs : ZeroDelayFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11)
    (_hb2 : c 10 = 0 ∨ c 10 = 11) (_hg14 : a 7 = 14),
    (t 6).high = 1 ∧ FourteenNextColumn t b ∧ FourteenSurvivor u :=
  @Direct196Overflow.AZeroZeroDelayFourteen.zero_delay_fourteen_three_columns
#print axioms Direct196Overflow.AZeroZeroDelayFourteen.zero_delay_fourteen_three_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hs : ZeroDelayFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hb2 : q 10 (j+2) = 0 ∨ q 10 (j+2) = 11)
    (_hg14 : q 7 j = 14),
    (actualState (W 6) (q 6) (j+1)).high = 1 ∧
    FourteenNextColumn (fun r => actualState (W r) (q r) (j+1))
      (fun r => q r (j+1)) ∧
    FourteenSurvivor (fun r => actualState (W r) (q r) (j+2)) :=
  @Direct196Overflow.AZeroZeroDelayFourteen.physical_zero_delay_fourteen_three_columns
#print axioms Direct196Overflow.AZeroZeroDelayFourteen.physical_zero_delay_fourteen_three_columns

example : ∃ (s t u v : Nat → State) (a b c : Nat → Nat),
    ZeroDelayFollower s ∧
    (∀ r, 1 ≤ r → r < 10 →
      Transition (s r) (a r) (t r) ∧ emit (s r) (a r) (t r).high = a (r+1)) ∧
    (∀ r, 1 ≤ r → r < 10 →
      Transition (t r) (b r) (u r) ∧ emit (t r) (b r) (u r).high = b (r+1)) ∧
    (∀ r, 1 ≤ r → r < 10 →
      Transition (u r) (c r) (v r) ∧ emit (u r) (c r) (v r).high = c (r+1)) ∧
    a 7 = 14 ∧ a 10 = 0 ∧ b 10 = 0 ∧ c 10 = 11 :=
  @Direct196Overflow.AZeroZeroDelayFourteen.local_three_binary_columns_with_fourteen
#print axioms Direct196Overflow.AZeroZeroDelayFourteen.local_three_binary_columns_with_fourteen
