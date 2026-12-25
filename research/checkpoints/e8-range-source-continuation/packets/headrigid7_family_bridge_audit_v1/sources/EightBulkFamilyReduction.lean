import P196.NeutralNineCap.EightBulkPrefixReturn
import P196.NeutralNineCap.EightBulkWidthDescent
import P196.NeutralNineCap.EightBulkSmallWidthExclusion

/-! The remaining finite head-rigidity obligation suffices to exclude
the complete eight-band right-return family at every finite width and cut.
Only accepted physical projection, width descent and small-width exclusion
are composed here. HeadRigid7 remains an explicit hypothesis.
-/
namespace NeutralNineCap.EightBulkFamilyReduction

open NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false

private theorem base_return_of_cut_zero (period : Nat) (R : Nat → List Nat)
    (h : ReturningRightCapsAt period 0 R) :
    EightBulkMass.ReturningRightCaps period R := by
  intro t ht
  have ha := h t ht
  simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,
    Nat.zero_mod,Nat.add_zero,existingEightCutWordNext] using ha

/-- A verified depth-seven prefix head-rigidity certificate would exclude
every complete physical return at any spatial cut, for every positive
whole-clock period304*k. No finite-graph claim is proved in this module. -/
theorem no_returning_right_caps_of_head_rigidity
    (hrigid : HeadRigid 7) (k r : Nat) (R : Nat → List Nat) (hk : 0<k) :
    ¬ ReturningRightCapsAt (304*k) r R := by
  refine EightBulkWidthDescent.no_returning_all_cuts_of_small_exclusion_and_head_rigidity
    k hk ?_ ?_ r R
  · intro S hsmall
    exact EightBulkSmallWidthExclusion.no_returning_right_caps_of_width_le_six_all_cuts
      k 0 S hk hsmall
  · intro S hS hwide t ht
    have hh := returning_heads_of_prefix_rigidity 7 (by decide) hrigid k S hk
      (base_return_of_cut_zero (304*k) S hS) hwide t ht
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hh

#print axioms no_returning_right_caps_of_head_rigidity

end NeutralNineCap.EightBulkFamilyReduction
