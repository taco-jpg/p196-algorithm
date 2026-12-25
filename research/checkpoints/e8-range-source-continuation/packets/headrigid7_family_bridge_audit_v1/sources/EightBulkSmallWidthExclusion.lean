import P196.NeutralNineCap.EightBulkWidthFive
import P196.NeutralNineCap.EightBulkWidthSix

/-! Direct reuse of the accepted lower width bound and width-six exclusion.
No finite certificate, normalization law or physical acceptance proof is repeated.
-/
namespace NeutralNineCap.EightBulkSmallWidthExclusion

open NeutralNineCap.EightBulkCuts

set_option autoImplicit false
set_option Elab.async false

/-- Every positive whole-clock return of root width at most six is excluded
at each spatial cut. The complete physical return remains the premise. -/
theorem no_returning_right_caps_of_width_le_six_all_cuts
    (k r : Nat) (R : Nat → List Nat) (hk : 0<k)
    (hW : (R 0).length≤6) :
    ¬ ReturningRightCapsAt (304*k) r R := by
  intro h
  have hge := EightBulkWidthFive.returning_right_caps_root_width_ge_six_all_cuts
    k r R hk h
  exact EightBulkWidthSix.no_returning_right_caps_of_width_six_all_cuts
    k r R hk (Nat.le_antisymm hW hge) h

#print axioms no_returning_right_caps_of_width_le_six_all_cuts

end NeutralNineCap.EightBulkSmallWidthExclusion
