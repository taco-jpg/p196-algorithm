import P196.Direct196Overflow.AZeroSavedExitActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroSavedExitTwoColumn
open Direct196Overflow.AZeroSavedExitActual
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hp : ExitFamily (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11), False :=
  @Direct196Overflow.AZeroSavedExitActual.physical_exit_two_columns_impossible

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hw : ∀ r, 1 ≤ r → r < 11 → W 0 < W r)
    (_hj : j ≤ W 0 / 2)
    (_hp : ExitFamily (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11), False :=
  @Direct196Overflow.AZeroSavedExitActual.physical_exit_through_root_center_impossible

#print axioms Direct196Overflow.AZeroSavedExitActual.physical_exit_two_columns_impossible
#print axioms Direct196Overflow.AZeroSavedExitActual.physical_exit_through_root_center_impossible

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, r < 11 → j < W r)
    (_hr : DecimalDigits.carry (q 0) (W 0) = 1)
    (_hd : 7 ≤ (actualState (W 0) (q 0) j).delay.toNat)
    (_hp : Port (actualState (W 1) (q 1) j) 1 1 0 1)
    (_hTail : TailFamily (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11), False :=
  @Direct196Overflow.AZeroSavedExitActual.physical_root_delay_one_column_impossible

#print axioms Direct196Overflow.AZeroSavedExitActual.physical_root_delay_one_column_impossible
