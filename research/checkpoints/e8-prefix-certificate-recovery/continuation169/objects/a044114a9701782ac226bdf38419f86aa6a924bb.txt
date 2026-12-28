import P196.NeutralNineCap.EightBulkUpperTailSeventhRefinement
import P196.NeutralNineCap.EightBulkUpperTailFourteenExclusion

/-! Conditional seventh-cell exclusion, using the existing correlated profile
and the width-seven sixth14 exclusion. All witnesses and suffix hypotheses
are passed unchanged. SOURCE_ONLY_UNCOMPILED: pending providers are explicit. -/
namespace NeutralNineCap.EightBulkSeventhNineExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- A phase9 seventh coefficient9 would select the excluded sixth14 arm. -/
theorem returning_phase_nine_ten_seventh_not_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    capCell k R 9 7≠9 := by
  intro hp
  have selected :=
    EightBulkUpperTailSeventhRefinement.returning_phase_nine_ten_seventh_nine
      k R hk h hw ha hb hc hd hy hp
  exact
    EightBulkUpperTailFourteenExclusion.returning_phase_nine_ten_sixth_not_fourteen
      k R hk h hw ha hb hc hd hy selected.1

end NeutralNineCap.EightBulkSeventhNineExclusion

#print axioms NeutralNineCap.EightBulkSeventhNineExclusion.returning_phase_nine_ten_seventh_not_nine
