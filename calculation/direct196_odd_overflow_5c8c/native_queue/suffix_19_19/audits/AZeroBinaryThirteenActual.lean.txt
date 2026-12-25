import P196.Direct196Overflow.AZeroBinaryThirteenActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryThirteenActual
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, r < 11 → j < W r)
    (_hR : (actualState (W 0) (q 0) j).overflow = 1) (_hdelay : 5 ≤ (actualState (W 0) (q 0) j).delay.toNat)
    (_hP : (actualState (W 1) (q 1) j).overflow = 1 ∧ (actualState (W 1) (q 1) j).low = 0 ∧
      (actualState (W 1) (q 1) j).high = 0 ∧ (actualState (W 1) (q 1) j).delay.toNat = 9)
    (_hL : (actualState (W 2) (q 2) j).overflow = 0 ∧ (actualState (W 2) (q 2) j).low = 1 ∧ (actualState (W 2) (q 2) j).high = 1)
    (_hK : (actualState (W 3) (q 3) j).overflow = 0 ∧ (actualState (W 3) (q 3) j).low = 1 ∧ (actualState (W 3) (q 3) j).high = 0)
    (_hJ : (actualState (W 4) (q 4) j).overflow = 0 ∧ (actualState (W 4) (q 4) j).low = 0 ∧ (actualState (W 4) (q 4) j).high = 1)
    (_hI : (actualState (W 5) (q 5) j).overflow = 0 ∧ (actualState (W 5) (q 5) j).low = 1 ∧ (actualState (W 5) (q 5) j).high = 1)
    (_hH : (actualState (W 6) (q 6) j).overflow = 1 ∧ (actualState (W 6) (q 6) j).low = 1 ∧
      (actualState (W 6) (q 6) j).delay.toNat = 8+(actualState (W 6) (q 6) j).high)
    (_hG : (actualState (W 7) (q 7) j).overflow = 0 ∧ (actualState (W 7) (q 7) j).low = 1 ∧ (actualState (W 7) (q 7) j).high = 1)
    (_hF : (actualState (W 8) (q 8) j).overflow = 1 ∧ (actualState (W 8) (q 8) j).low = 1 ∧
      (actualState (W 8) (q 8) j).high = 1 ∧ (actualState (W 8) (q 8) j).delay.toNat = 0)
    (_hE : (actualState (W 9) (q 9) j).overflow = 0 ∧ (actualState (W 9) (q 9) j).low = 0 ∧ (actualState (W 9) (q 9) j).high = 0)
    (_hbinary : q 10 j = 0 ∨ q 10 j = 11), False :=
  @Direct196Overflow.AZeroBinaryThirteenActual.physical_root_delay_binary_thirteen_impossible

#print axioms Direct196Overflow.AZeroBinaryThirteenActual.physical_root_delay_binary_thirteen_impossible
