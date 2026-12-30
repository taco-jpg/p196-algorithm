import P196.Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierImageCore

set_option autoImplicit false
set_option Elab.async false

example
    (n J K R : Nat) (v w z : Nat → Nat)
    (hv : Canonical (orbit 196 n) v J)
    (hPrefix : EarlierPrefix v w J K)
    (hThird : CoupledEarlierThird v w z J K R) :
    7 ≤ K ∧ columnSum w K 2 = 9 ∧ columnSum v J 2 = 4 ∧
    carry (columnSum v J) 3 = 0 ∧ carry (columnSum v J) (J - 3) = 1 ∧
    w 2 = 4 ∧ w (K - 3) = 5 ∧
    carry (columnSum w K) 3 = 1 ∧ carry (columnSum w K) (K - 2) = 1 ∧
    carry (columnSum w K) (K - 3) = 1 ∧
    z 2 = 0 ∧ z (R - 3) = 9 := by
  exact Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit.actual_coupled_earlier_third_nine
    n J K R v w z hv hPrefix hThird

#print axioms Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit.actual_coupled_earlier_third_nine
