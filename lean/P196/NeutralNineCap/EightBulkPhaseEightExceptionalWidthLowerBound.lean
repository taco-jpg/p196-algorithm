import P196.NeutralNineCap.EightBulkPhaseEightSeventhPredecessor
import P196.NeutralNineCap.EightBulkSmallWidthExclusion

/-!
A corollary reusing the separately accepted all-cuts small-width theorem.
Its original object is not in the current actual622/623 context. This
separate consumer keeps that executable admission requirement explicit
and does not impose it on the new seventh-predecessor module.
No source or object of an accepted theorem is regenerated.
This corollary and its pending predecessor source have not been compiled.
-/
namespace NeutralNineCap.EightBulkPhaseEightExceptionalWidthLowerBound

open NeutralNineCap.EightBulkPhaseEightSuffixRestriction
open NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
open NeutralNineCap.EightBulkPhaseEightSeventhPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingExceptionalWidthCutZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.cut_zero_return))

/-- The accepted all-cuts small-width theorem is reused directly. The additional
conditional width7 case is supplied by the new pending predecessor module. -/
theorem returning_exceptional_fifth_ten_width_at_least_eight
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hz : capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    8≤(R 0).length := by
  have hsmall : ¬ (R 0).length≤6 := by
    intro hs
    exact EightBulkSmallWidthExclusion.no_returning_right_caps_of_width_le_six_all_cuts
      k 0 R hk hs (existingExceptionalWidthCutZero k R h)
  have hseven : (R 0).length≠7 := by
    intro hw
    exact no_returning_exceptional_fifth_ten_width_seven k R hk h hw hz ha hb hc
  omega


#print axioms returning_exceptional_fifth_ten_width_at_least_eight

end NeutralNineCap.EightBulkPhaseEightExceptionalWidthLowerBound
