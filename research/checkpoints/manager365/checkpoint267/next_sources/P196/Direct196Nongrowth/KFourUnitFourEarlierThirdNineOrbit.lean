import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOrbitCorollary
import P196.Direct196Nongrowth.KFourUnitFourEarlierImageCore

/-! SOURCE_ONLY_UNCOMPILED. Selects the complete original nine arm on
SAME supplied rows, using the pending canonical-orbit carry corollary.
No order, first-high, departure, E1 or extra width premise is added. -/
namespace Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrbitCorollary

set_option autoImplicit false
set_option Elab.async false

/-- The full original nine alternative for any genuine canonical196
source with the original EarlierPrefix and CoupledEarlierThird data. -/
theorem actual_coupled_earlier_third_nine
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
  rcases hThird with hZero | hNine
  · have hNonzero := actual_six_nine_zero_backcarry_ne_zero
      n J v hv hPrefix.room hPrefix.outer hPrefix.second hZero.2.2.1
    exact False.elim (hNonzero hZero.2.2.2.2.1)
  · exact hNine

#print axioms actual_coupled_earlier_third_nine

end Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit
