import P196.NeutralNineCap.EightBulkTwelveGeneralSeventhTransport
import P196.NeutralNineCap.EightBulkThirteenThirteenExclusion
import P196.NeutralNineCap.EightBulkTwelveCornerUpperInletRestriction

/-! New original C12 predecessor exclusions induced by whole X13.
The general actual transport is reused; no new row-index proof or
phase13 hypothesis is added. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkTwelveCornerThirteenEighteenExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkTwelveGeneralSeventhTransport
open NeutralNineCap.EightBulkThirteenThirteenExclusion
open NeutralNineCap.EightBulkTwelveCornerUpperInletRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem thirteen_arithmetic (z c b B x : Nat)
    (hb : b≤1)
    (pair : (z=13 ∧ c=1) ∨ (z=18 ∧ c=0))
    (hB : B=(z+c)%10+(z+1)%10)
    (hx : x=(5+(B+b)/10)%10+B%10) : x=13 := by
  have bc : b=0 ∨ b=1 := by omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases bc with rfl | rfl
  all_goals simp_all

theorem returning_phase_eleven_twelve_thirteen_eighteen_corners_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (pair :
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=13 ∧ seventhLow k R 11=1) ∨
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=18 ∧ seventhLow k R 11=0)) : False := by
  have lower : 10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+seventhLow k R 11 := by
    omega
  have data := returning_phase_eleven_twelve_seventh_transport
    k R hk h hw a0 a1 a2 a3 a4 a5 lower
  rcases data with ⟨Bstep,firstStep,out1,out2,out3,out4,out5⟩
  have bit : seventhLow k R 12≤1 :=
    existingPhaseElevenLowBound (fullRow k R 12)
      (existingPhaseElevenEdge k R hk h 12).1 (rightFrameAt 12).lowIn
      (1+(R 0).length) (low_in_le 12)
  have selected := thirteen_arithmetic
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7)
    (seventhLow k R 11) (seventhLow k R 12)
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7)
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6)
    bit pair Bstep firstStep
  exact returning_phase_thirteen_thirteen_impossible
    k R hk h (Nat.le_trans (by decide : 6≤7) hw) out1 out2 out3 out4 out5 selected

/-- The original seventh13 forces incoming0; the original seventh18 is excluded entirely. -/
theorem returning_phase_eleven_twelve_thirteen_eighteen_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=13 → seventhLow k R 11=0) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7≠18 := by
  have bit : seventhLow k R 11≤1 :=
    existingPhaseElevenLowBound (fullRow k R 11)
      (existingPhaseElevenEdge k R hk h 11).1 (rightFrameAt 11).lowIn
      (1+(R 0).length) (low_in_le 11)
  have alternatives : seventhLow k R 11=0 ∨ seventhLow k R 11=1 := by omega
  constructor
  · intro thirteen
    rcases alternatives with zero | one
    · exact zero
    · exact False.elim (returning_phase_eleven_twelve_thirteen_eighteen_corners_impossible
        k R hk h hw a0 a1 a2 a3 a4 a5 (Or.inl ⟨thirteen,one⟩))
  · intro eighteen
    rcases alternatives with zero | one
    · exact returning_phase_eleven_twelve_thirteen_eighteen_corners_impossible
        k R hk h hw a0 a1 a2 a3 a4 a5 (Or.inr ⟨eighteen,zero⟩)
    · exact returning_phase_eleven_twelve_upper_inlets_impossible
        k R hk h hw a0 a1 a2 a3 a4 a5 (Or.inl ⟨eighteen,one⟩)

#print axioms returning_phase_eleven_twelve_thirteen_eighteen_corners_impossible
#print axioms returning_phase_eleven_twelve_thirteen_eighteen_profile
end NeutralNineCap.EightBulkTwelveCornerThirteenEighteenExclusion
