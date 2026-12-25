import P196.Direct196Overflow.AZeroLowGThirdFourteenActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdFourteenActual
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, r < 11 → j+2 < W r)
    (_hp : ThirdPorts (fun r => actualState (W r) (q r) j))
    (_hH : (actualState (W 6) (q 6) j).high = 0)
    (_hG : q 7 j = 14)
    (_hbinary : ∀ c, c < 2 →
      q 10 (j+c) = 0 ∨ q 10 (j+c) = 11) , False:=
  @Direct196Overflow.AZeroLowGThirdFourteenActual.physical_third_ports_low_H_fourteen_three_columns_impossible

#print axioms Direct196Overflow.AZeroLowGThirdFourteenActual.physical_third_ports_low_H_fourteen_three_columns_impossible
