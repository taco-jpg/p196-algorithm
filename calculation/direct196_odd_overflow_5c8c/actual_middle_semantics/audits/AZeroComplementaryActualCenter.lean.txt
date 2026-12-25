import P196.Direct196Overflow.AZeroComplementaryActualCenter
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroComplementaryCenter
open Direct196Overflow.AZeroBinaryTailFifteenActualCenter
open Direct196Overflow.AZeroComplementaryActualCenter
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (n : Nat) (q : Nat → Nat → Nat)
    (_ha : ∀ r, r < 11 → Admissible (rowWidth n r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ j, j < rowWidth n (r+1) →
      q (r+1) j = nextColumns (q r) (rowWidth n r) j)
    (_hp : ComplementaryFamily
      (fun r => actualState (rowWidth n r) (q r) (n/2)))
    (_hb : q 10 (n/2) = 0 ∨ q 10 (n/2) = 11), False :=
  @Direct196Overflow.AZeroComplementaryActualCenter.actual_complementary_R_center_impossible

example : ∀
    (n j : Nat) (q : Nat → Nat → Nat)
    (_ha : ∀ r, r < 11 → Admissible (rowWidth n r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < rowWidth n (r+1) →
      q (r+1) i = nextColumns (q r) (rowWidth n r) i)
    (_hj : j ≤ n/2)
    (_hp : ComplementaryFamily
      (fun r => actualState (rowWidth n r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11), j < n/2 :=
  @Direct196Overflow.AZeroComplementaryActualCenter.actual_complementary_before_R_center

#print axioms Direct196Overflow.AZeroComplementaryActualCenter.actual_complementary_R_center_impossible
#print axioms Direct196Overflow.AZeroComplementaryActualCenter.actual_complementary_before_R_center
