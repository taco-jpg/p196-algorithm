import P196.Direct196Overflow.AZeroLowFBinaryTailActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowFBinaryTailActual
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 7 ≤ r → r < 11 → j < W r)
    (_hG : (actualState (W 7) (q 7) j).overflow = 0 ∧
      (actualState (W 7) (q 7) j).low = 1 ∧
      (actualState (W 7) (q 7) j).high = 0)
    (_hF : (actualState (W 8) (q 8) j).overflow = 1 ∧
      (actualState (W 8) (q 8) j).low = 0 ∧
      (actualState (W 8) (q 8) j).delay.toNat =
        5+(actualState (W 8) (q 8) j).high)
    (_hE : (actualState (W 9) (q 9) j).overflow = 0 ∧
      (actualState (W 9) (q 9) j).low = 1 ∧
      (actualState (W 9) (q 9) j).high = 0)
    (_hbinary : q 10 j = 0 ∨ q 10 j = 11), False :=
  @Direct196Overflow.AZeroLowFBinaryTailActual.physical_low_F_binary_tail_impossible

#print axioms Direct196Overflow.AZeroLowFBinaryTailActual.physical_low_F_binary_tail_impossible
