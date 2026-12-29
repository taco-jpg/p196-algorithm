import P196.NeutralNineCap.EightBulkTwelveFinalSixthRestriction
import P196.NeutralNineCap.EightBulkTwelveGeneralSeventhTransport

/-! Exact original C12 seventh-column predecessors.
The same actual low scan establishes the incoming lower bound; existing
general11→13 transport and the four-sixth restriction are then composed.
SOURCE_ONLY_UNCOMPILED. These are necessary alternatives, not occurrences. -/
namespace NeutralNineCap.EightBulkTwelveSevenCaseProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkTwelveFinalSixthRestriction
open NeutralNineCap.EightBulkTwelveGeneralSeventhTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- z,c are actual seventh11/carry11; d is carry12; x is actual sixth13. -/
def C12SevenProfile (z c d x : Nat) : Prop :=
    (z=12 ∧ c=0 ∧ x=10) ∨
    (z=12 ∧ c=1 ∧ x=11) ∨
    (z=13 ∧ c=0 ∧ x=12) ∨
    (z=14 ∧ c=0 ∧ d=1 ∧ x=15) ∨
    (z=16 ∧ c=1 ∧ x=10) ∨
    (z=17 ∧ c=0 ∧ x=11) ∨
    (z=17 ∧ c=1 ∧ x=12)

private theorem seven_case_arithmetic (z c d B x : Nat)
    (hz : z≤18) (hc : c≤1) (hd : d≤1) (lower : 10≤z+c)
    (step12 : B=(z+c)%10+(z+1)%10)
    (step13 : x=(5+(B+d)/10)%10+B%10)
    (values : x=10 ∨ x=11 ∨ x=12 ∨ x=15) :
    C12SevenProfile z c d x := by
  have low : 9≤z := by omega
  have candidates : z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨
      z=14 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by omega
  rcases candidates with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    rcases existingCarry06BitCases c hc with rfl | rfl <;>
    rcases existingCarry06BitCases d hd with rfl | rfl <;>
    simp_all [C12SevenProfile]

/-- The original phase11 C12 branch retains exactly these correlated seventh cases. -/
theorem returning_phase_eleven_twelve_seventh_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (incoming : tailLow k R 11 0=1) :
    C12SevenProfile
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7)
      (seventhLow k R 11) (seventhLow k R 12)
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6) := by
  have hw6 : 6≤(R 0).length := by omega
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+7 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have zBound : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7≤18 := by
    have bound := existingPhaseElevenCellBound (Q 11) (edge 11).1 j
    simpa only [Q,j,existingC12PairLeftCap k R hw 11] using bound
  have cBound : seventhLow k R 11≤1 :=
    existingPhaseElevenLowBound (Q 11) (edge 11).1 (rightFrameAt 11).lowIn j (low_in_le 11)
  have dBound : seventhLow k R 12≤1 :=
    existingPhaseElevenLowBound (Q 12) (edge 12).1 (rightFrameAt 12).lowIn j (low_in_le 12)
  have hj : 1+(R 0).length+1=2+(R 0).length := by omega
  have scan : tailLow k R 11 0=
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+seventhLow k R 11)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 11) (rightFrameAt 11).lowIn j
      (by rw [hlen]; omega)
    simpa only [Q,j,hj,tailLow,seventhLow,Nat.add_zero,
      existingC12PairLeftCap k R hw 11] using hs
  have lower : 10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+
      seventhLow k R 11 := by omega
  have transport := returning_phase_eleven_twelve_seventh_transport
    k R hk h hw a0 a1 a2 a3 a4 a5 lower
  have values := returning_phase_eleven_twelve_four_sixth_values
    k R hk h hw6 a0 a1 a2 a3 a4 a5 incoming
  exact seven_case_arithmetic
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7)
    (seventhLow k R 11) (seventhLow k R 12)
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7)
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6)
    zBound cBound dBound lower transport.1 transport.2.1 values.1

#print axioms returning_phase_eleven_twelve_seventh_profile
end NeutralNineCap.EightBulkTwelveSevenCaseProfile
