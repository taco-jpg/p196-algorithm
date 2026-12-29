import P196.NeutralNineCap.EightBulkTwelveEightForwardRefinement
import P196.NeutralNineCap.EightBulkLateTwentyFiveBoundary

/-! Whole actual phase13 X8 exclusion.
The retained forward source supplies the actual phase21 pair [8,5].
The later actual phase25 boundary obstruction excludes that pair on the
SAME returning cap.  No cap occurrence or P196 verdict is inferred.

SOURCE_ONLY_UNCOMPILED.  Native verification and axiom audits pending.
-/
namespace NeutralNineCap.EightBulkTwelveEightExclusion

open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkTwelveEightForwardRefinement
open NeutralNineCap.EightBulkLateTwentyFiveBoundary

set_option autoImplicit false
set_option Elab.async false

theorem returning_phase_thirteen_eight_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h0 : capCell k R 13 6=8) (h1 : capCell k R 13 5=15)
    (h2 : capCell k R 13 4=3) (h3 : capCell k R 13 3=7)
    (h4 : capCell k R 13 2=7) (h5 : capCell k R 13 1=5) : False := by
  have pair := returning_phase_thirteen_eight_terminal_pair
    k R hk h hw h0 h1 h2 h3 h4 h5
  exact returning_phase_twenty_one_eight_five_impossible
    k R hk h hw pair.1 pair.2

theorem returning_phase_thirteen_sixth_not_eight
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : capCell k R 13 5=15) (h2 : capCell k R 13 4=3)
    (h3 : capCell k R 13 3=7) (h4 : capCell k R 13 2=7)
    (h5 : capCell k R 13 1=5) : capCell k R 13 6≠8 := by
  intro h0
  exact returning_phase_thirteen_eight_impossible k R hk h hw h0 h1 h2 h3 h4 h5

#print axioms returning_phase_thirteen_eight_impossible
#print axioms returning_phase_thirteen_sixth_not_eight
end NeutralNineCap.EightBulkTwelveEightExclusion
