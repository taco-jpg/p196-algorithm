import P196.Direct196Overflow.AZeroPhysicalHalfCut
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false

example : ∀
    (n : Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (k : Nat)
    (_hW : 2 ≤ W 0)
    (_hmin : ∀ r, r < n → W 0 ≤ W r)
    (_hcut : 2*k ≤ W 0)
    (_ha : ∀ r, r < n → Admissible (W r) (q r))
    (_hmap : ∀ r, r+1 < n →
      nextColumns (q r) (W r) k = q (r+1) k),
    ∃ (t : Nat → State) (a : Nat → Nat),
      (∀ r, r < n →
        Transition (actualState (W r) (q r) k) (a r) (t r)) ∧
      (∀ r, r+1 < n →
        emit (actualState (W r) (q r) k) (a r) (t r).high = a (r+1)) :=
  @Direct196Overflow.AZeroPhysicalHalfCut.physical_half_cut_has_column

#print axioms Direct196Overflow.AZeroPhysicalHalfCut.physical_half_cut_has_column
