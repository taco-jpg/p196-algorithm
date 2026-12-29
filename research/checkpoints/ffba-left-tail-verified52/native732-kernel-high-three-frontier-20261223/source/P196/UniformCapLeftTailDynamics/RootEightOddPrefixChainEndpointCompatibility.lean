import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeFiveEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSevenEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNineEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenEndpointCompatibility

/-! A common-cut endpoint chain under the unchanged actual Q/B/n parent.
The established one-three-five composition is retained as a whole.
Every later data record retains its complete residual map and all boundary fields.
The seventh row is the established Q7 extension with its original shifted carry.
The sole caller guard is k <= (Q 1).length; all later guards come from the
preceding actual data record. No independently chosen endpoint row is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse
open ClosingOpeningSameWordPredecessor ClosingOriginalOneEndpointCompatibility
open PhaseOneThreeEndpointCompatibility PhaseThreeFiveEndpointCompatibility
open PhaseOneThreeFiveEndpointCompatibility
open PhaseFiveSevenEndpointCompatibility PhaseSevenNineEndpointCompatibility
open PhaseNineElevenEndpointCompatibility PhaseElevenThirteenEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace OddPrefixChainEndpointCompatibility

theorem same_phase9_endpoint (Q : Nat → List Nat) (k : Nat) :
    PhaseNineTargetEndpoint Q k=PhaseNineSourceEndpoint Q k := by
  rfl

theorem same_phase11_endpoint (Q : Nat → List Nat) (k : Nat) :
    PhaseElevenTargetEndpoint Q k=PhaseElevenSourceEndpoint Q k := by
  rfl

abbrev OddPrefixChainEndpointCompatible
    (one three five seven nine eleven thirteen : EndpointRow) : Prop :=
  AdjacentOneThreeFiveEndpointCompatible one three five ∧
    PhaseFiveSevenEndpointCompatible five seven ∧
    PhaseSevenNineEndpointCompatible seven nine ∧
    PhaseNineElevenEndpointCompatible nine eleven ∧
    PhaseElevenThirteenEndpointCompatible eleven thirteen

def oddPrefixChainEndpointPossible
    (one three five seven nine eleven thirteen : EndpointRow) : Bool :=
  decide (OddPrefixChainEndpointCompatible one three five seven nine eleven thirteen)

structure OddPrefixChainEndpointData (Q : Nat → List Nat) (k : Nat) : Prop where
  one_three_five :
    PhaseOneThreeEndpointData Q k ∧
      PhaseThreeFiveEndpointData Q k ∧
      AdjacentOneThreeFiveEndpointCompatible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k) ∧
      adjacentOneThreeFiveEndpointPossible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k)=true
  five_seven : PhaseFiveSevenEndpointData Q k
  seven_nine : PhaseSevenNineEndpointData Q k
  nine_eleven : PhaseNineElevenEndpointData Q k
  eleven_thirteen : PhaseElevenThirteenEndpointData Q k
  same_three : OriginalThreeEndpoint Q k=PhaseThreeSourceEndpoint Q k
  same_nine : PhaseNineTargetEndpoint Q k=PhaseNineSourceEndpoint Q k
  same_eleven : PhaseElevenTargetEndpoint Q k=PhaseElevenSourceEndpoint Q k
  compatible :
    OddPrefixChainEndpointCompatible
      (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
      (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
      (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
      (PhaseThirteenTargetEndpoint Q k)
  possible :
    oddPrefixChainEndpointPossible
      (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
      (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
      (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
      (PhaseThirteenTargetEndpoint Q k)=true

theorem closing_odd_prefix_chain_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hk : k≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧ OddPrefixChainEndpointData Q k := by
  have h135 := closing_phase1_phase3_phase5_endpoint_path Q B n k hWhole hk
  have h57 :=
    (closing_phase5_phase7_endpoint_compatibility
      Q B n k hWhole h135.2.2.1.target_length).2
  have h79 :=
    (closing_phase7_phase9_endpoint_compatibility
      Q B n k hWhole h57.extended_target_length).2
  have h911 :=
    (closing_phase9_phase11_endpoint_compatibility
      Q B n k hWhole h79.target_length).2
  have h1113 :=
    (closing_phase11_phase13_endpoint_compatibility
      Q B n k hWhole h911.target_length).2
  have h911Compatible :
      PhaseNineElevenEndpointCompatible
        (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k) := by
    simpa only [same_phase9_endpoint,same_phase11_endpoint] using h911.compatible
  have hCompatible :
      OddPrefixChainEndpointCompatible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
        (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
        (PhaseThirteenTargetEndpoint Q k) :=
    ⟨h135.2.2.2.1,h57.compatible,h79.compatible,h911Compatible,h1113.compatible⟩
  have hPossible :
      oddPrefixChainEndpointPossible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
        (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
        (PhaseThirteenTargetEndpoint Q k)=true := by
    exact decide_eq_true hCompatible
  exact ⟨hWhole,
    { one_three_five := h135.2
      five_seven := h57
      seven_nine := h79
      nine_eleven := h911
      eleven_thirteen := h1113
      same_three := same_middle_endpoint Q k
      same_nine := same_phase9_endpoint Q k
      same_eleven := same_phase11_endpoint Q k
      compatible := hCompatible
      possible := hPossible }⟩

#print axioms same_phase9_endpoint
#print axioms same_phase11_endpoint
#print axioms closing_odd_prefix_chain_endpoint_compatibility
end OddPrefixChainEndpointCompatibility
end UniformCapLeftTailDynamics
