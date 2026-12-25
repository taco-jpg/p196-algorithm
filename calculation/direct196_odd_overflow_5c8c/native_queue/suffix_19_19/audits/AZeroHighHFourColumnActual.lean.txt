import P196.Direct196Overflow.AZeroHighHFourColumnActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighHFourColumn
open Direct196Overflow.AZeroHighHFourColumnActual
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 10 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 9 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, r < 10 → j+3 < W r)
    (_hf : HighHFamily (fun r => actualState (W r) (q r) j))
    (_hbinary : ∀ c, c < 4 → q 9 (j+c) = 0 ∨ q 9 (j+c) = 11), False :=
  @Direct196Overflow.AZeroHighHFourColumnActual.physical_high_H_four_columns_impossible

#print axioms Direct196Overflow.AZeroHighHFourColumnActual.physical_high_H_four_columns_impossible
