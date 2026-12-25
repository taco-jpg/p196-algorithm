import P196.Direct196Overflow.AZeroFourteenNineNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroFourteenNineNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : FourteenSurvivor s)
    (_hb : a 10 = 0 ∨ a 10 = 11) (_hg9 : a 7 = 9),
    (s 6).high = 0 ∧ FourteenNineColumn s a ∧ FourteenNineSurvivor t :=
  Direct196Overflow.AZeroFourteenNineNext.fourteen_survivor_nine_two_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11) (_hg9 : q 7 j = 9),
    (actualState (W 6) (q 6) j).high = 0 ∧
    FourteenNineColumn (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    FourteenNineSurvivor (fun r => actualState (W r) (q r) (j+1)) :=
  Direct196Overflow.AZeroFourteenNineNext.physical_fourteen_survivor_nine_two_columns

#print axioms Direct196Overflow.AZeroFourteenNineNext.fourteen_survivor_nine_two_columns
#print axioms Direct196Overflow.AZeroFourteenNineNext.physical_fourteen_survivor_nine_two_columns
