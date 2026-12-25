import P196.Direct196Overflow.AZeroHighGTrapBoundary
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroHighGTrapBoundary
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 6 ≤ r → r < 11 → j < W r)
    (_hwidth : W 6 ≤ W 7)
    (_hremain : 2*j ≤ W 6)
    (_hH : (actualState (W 6) (q 6) j).overflow = 1 ∧
      (actualState (W 6) (q 6) j).low = 0 ∧
      (actualState (W 6) (q 6) j).delay.toNat =
        2+(actualState (W 6) (q 6) j).high)
    (_hG : (actualState (W 7) (q 7) j).overflow = 0 ∧
      (actualState (W 7) (q 7) j).low = 0 ∧
      (actualState (W 7) (q 7) j).high = 1)
    (_hF : (actualState (W 8) (q 8) j).overflow = 1 ∧
      (actualState (W 8) (q 8) j).low = 1 ∧
      (actualState (W 8) (q 8) j).delay.toNat =
        4+(actualState (W 8) (q 8) j).high)
    (_hE : (actualState (W 9) (q 9) j).overflow = 0 ∧
      (actualState (W 9) (q 9) j).low = 0 ∧
      (actualState (W 9) (q 9) j).high = 1)
    (_hb : q 10 j = 0 ∨ q 10 j = 11), False :=
  @Direct196Overflow.AZeroHighGTrapBoundary.physical_delay_two_binary_tail_impossible_at_centre

#print axioms Direct196Overflow.AZeroHighGTrapBoundary.physical_delay_two_binary_tail_impossible_at_centre
