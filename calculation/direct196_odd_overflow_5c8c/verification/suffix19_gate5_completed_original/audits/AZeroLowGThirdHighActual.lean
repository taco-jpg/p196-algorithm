import P196.Direct196Overflow.AZeroLowGThirdHighActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdHighActual
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, r < 11 → j+1 < W r)
    (_hp : ThirdPorts (fun r => actualState (W r) (q r) j))
    (_hH : (actualState (W 6) (q 6) j).high = 1)
    (_haBinary : q 10 j = 0 ∨ q 10 j = 11)
    (_hbBinary : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11), False :=
  @Direct196Overflow.AZeroLowGThirdHighActual.physical_third_ports_high_H_two_columns_impossible

#print axioms Direct196Overflow.AZeroLowGThirdHighActual.physical_third_ports_high_H_two_columns_impossible
