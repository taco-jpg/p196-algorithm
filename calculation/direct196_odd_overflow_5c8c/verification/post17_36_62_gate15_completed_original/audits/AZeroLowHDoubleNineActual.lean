import P196.Direct196Overflow.AZeroLowHDoubleNineActual

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHUpperNine
open Direct196Overflow.AZeroLowHDoubleNine
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (_hp : FifthPorts (fun r => actualState (W (r+1)) (q (r+1)) j))
    (_hg : ∀ c, c < 2 → q 7 (j+c) = 9)
    (_hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11), (actualState (W 6) (q 6) j).high = 1 ∧
      (UpperNine (fun r => actualState (W (r+1)) (q (r+1)) (j+2)) ∨
       UpperOne (fun r => actualState (W (r+1)) (q (r+1)) (j+2))) :=
  @Direct196Overflow.AZeroLowHDoubleNineActual.physical_fifth_two_nines_upper_cases

#print axioms Direct196Overflow.AZeroLowHDoubleNineActual.physical_fifth_two_nines_upper_cases
