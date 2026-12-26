import P196.Direct196Overflow.AZeroNineBranchTrace
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroNineBranchTrace
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+8 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb : ∀ c, c < 9 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hg0 : q 7 j = 9) (_hg2 : q 7 (j+2) = 9) (_hg6 : q 7 (j+6) = 9),
    NineBranchTrace
      (fun c r => actualState (W r) (q r) (j+c))
      (fun c r => q r (j+c)) :=
  @Direct196Overflow.AZeroNineBranchTrace.physical_fourteen_nine_branch_nine_columns

#print axioms Direct196Overflow.AZeroNineBranchTrace.physical_fourteen_nine_branch_nine_columns
