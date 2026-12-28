import P196.NeutralNineCap.EightBulkUpperTailTenRefinement
import P196.NeutralNineCap.EightBulkFourteenSeventhBoundary

/-! Two surviving sixth-cell arms for the SAME positive return.
This is a thin composition of the exact UpperTail supplier and the explicit
fourteen zero/one-inlet obstruction. No independent cap, carry or trace is used.
SOURCE_ONLY_UNCOMPILED: both imported new providers still require verified
compilation, same-object kernel replay and imported endpoint axiom audits.
The actual accepted625 input and its105 required records remain unchanged;
this source does not create or claim a combined accepted runtime map. -/
namespace NeutralNineCap.EightBulkUpperTailFourteenExclusion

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

/-- At width at least seven, sixth13/low9=1 or sixth18/low9=0 survive.
Both arms have the actual phase11 fifth inlet equal to one. -/
theorem returning_phase_nine_ten_sixth_two_arms
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    ((capCell k R 9 6=13 ∧ sixthLastLowAtNine k R=1) ∨
     (capCell k R 9 6=18 ∧ sixthLastLowAtNine k R=0)) ∧
    fifthLastLowAtEleven k R=1 := by
  have hw6 : 6≤(R 0).length := Nat.le_trans (by decide : 6≤7) hw
  have profile :=
    EightBulkUpperTailTenRefinement.returning_phase_nine_ten_sixth_refined
      k R hk h hw6 ha hb hc hd hy
  rcases profile with h13 | h14 | h18
  · exact ⟨Or.inl ⟨h13.1,h13.2.1⟩,h13.2.2⟩
  · exact False.elim
      (EightBulkFourteenSeventhBoundary.returning_phase_nine_fourteen_inlet_pair_impossible
        k R hk h hw ha hb hc hd hy h14.1 h14.2.1 h14.2.2)
  · exact ⟨Or.inr ⟨h18.1,h18.2.1⟩,h18.2.2⟩

/-- The same suffix cannot have sixth14; the supplier provides both inlets.
The width-seven premise is retained and no width-six exclusion is asserted. -/
theorem returning_phase_nine_ten_sixth_not_fourteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    capCell k R 9 6≠14 := by
  have profile := returning_phase_nine_ten_sixth_two_arms
    k R hk h hw ha hb hc hd hy
  rcases profile.1 with h13 | h18
  · have hq := h13.1
    omega
  · have hq := h18.1
    omega

end NeutralNineCap.EightBulkUpperTailFourteenExclusion

#print axioms NeutralNineCap.EightBulkUpperTailFourteenExclusion.returning_phase_nine_ten_sixth_two_arms
#print axioms NeutralNineCap.EightBulkUpperTailFourteenExclusion.returning_phase_nine_ten_sixth_not_fourteen
