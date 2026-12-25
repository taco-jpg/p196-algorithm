import P196.Direct196Overflow.AZeroLowGThirdNineRootActual

open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, r < 11 → j+2 < W r)
    (_hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hp : ThirdPorts (fun r => actualState (W r) (q r) j))
    (_hH : (actualState (W 6) (q 6) j).high = 0)
    (_hG : q 7 j = 9)
    (_hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hwidth : W 6 ≤ W 7) (_hcut : 2*(j+2) ≤ W 6),
    NineSurvivor (fun r => actualState (W r) (q r) (j+2)) ∧
      RootCoupled (fun r => actualState (W r) (q r) (j+2)) :=
  @Direct196Overflow.AZeroLowGThirdNineRootActual.physical_third_ports_low_H_nine_root_survivor

#print axioms Direct196Overflow.AZeroLowGThirdNineRootActual.physical_third_ports_low_H_nine_root_survivor
