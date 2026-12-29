import P196.NeutralNineCap.EightBulkLateTwentyFiveUniversal
import P196.NeutralNineCap.EightBulkLateTwentyEightBoundary

/-! Uniform penultimate bound from the original late terminal constraints.
SOURCE_ONLY_UNCOMPILED; both new suppliers need native acceptance. -/
namespace NeutralNineCap.EightBulkLateTwentyEightProfile
set_option autoImplicit false
set_option Elab.async false

theorem returning_phase_twenty_five_penult_le_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2≤7 := by
  have forced := NeutralNineCap.EightBulkLateTwentyFiveUniversal.returning_late_twenty_five_profile
    k R hk h hw
  exact NeutralNineCap.EightBulkLateTwentyEightBoundary.returning_phase_twenty_five_low_zero_penult_le_seven
    k R hk h hw forced.1 forced.2.2.1

#print axioms returning_phase_twenty_five_penult_le_seven
end NeutralNineCap.EightBulkLateTwentyEightProfile
