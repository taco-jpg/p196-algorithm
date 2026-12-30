import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOrbitCorollary

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourZeroThirdOrbitCorollary

set_option autoImplicit false
set_option Elab.async false

example
    (n J : Nat) (v : Nat → Nat)
    (hv : Canonical (orbit 196 n) v J)
    (hJ : 5 ≤ J)
    (h0 : columnSum v J 0 = 6)
    (h1 : columnSum v J 1 = 9)
    (h2 : columnSum v J 2 = 0) :
    backCarry (columnSum v J) J 3 ≠ 0 :=
  actual_six_nine_zero_backcarry_ne_zero n J v hv hJ h0 h1 h2

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdOrbitCorollary.actual_six_nine_zero_backcarry_ne_zero
