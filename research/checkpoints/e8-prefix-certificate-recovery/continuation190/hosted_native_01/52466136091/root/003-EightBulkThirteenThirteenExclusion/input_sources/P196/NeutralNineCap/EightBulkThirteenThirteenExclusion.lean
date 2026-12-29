import P196.NeutralNineCap.EightBulkThirteenThirteenLatePair
import P196.NeutralNineCap.EightBulkLateTwentyEightBoundary

/-! Whole original X13 branch exclusion through the actual phase28
boundary. All earlier/later profiles concern the SAME returning rows.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenThirteenExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkThirteenUpperTerminalProfile
open NeutralNineCap.EightBulkThirteenThirteenLatePair
open NeutralNineCap.EightBulkLateTwentyEightBoundary

set_option autoImplicit false
set_option Elab.async false

/-- The SAME original return cannot contain phase13 [13,15,3,7,7,5]. -/
theorem returning_phase_thirteen_thirteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (h0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=13) : False := by
  have late := returning_phase_thirteen_thirteen_late_pair k R hk h hw h1 h2 h3 h4 h5 h0
  have profile := returning_phase_thirteen_upper_terminal_two_profile
    k R hk h hw h1 h2 h3 h4 h5 (by omega)
  rcases profile with ⟨_,_,_,_,_,_,_,_,_,_,_,_,low25⟩
  have bound := returning_phase_twenty_five_low_zero_penult_le_seven
    k R hk h hw late.2 low25
  omega

theorem returning_phase_thirteen_sixth_not_thirteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6≠13 := by
  intro h0
  exact returning_phase_thirteen_thirteen_impossible k R hk h hw h1 h2 h3 h4 h5 h0

#print axioms returning_phase_thirteen_thirteen_impossible
#print axioms returning_phase_thirteen_sixth_not_thirteen
end NeutralNineCap.EightBulkThirteenThirteenExclusion
