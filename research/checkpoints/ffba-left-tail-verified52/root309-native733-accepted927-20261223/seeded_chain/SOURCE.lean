import P196.UniformCapLeftTailDynamics.RootEightOddPrefixChainEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenEndpointCompatibility

/-! Complete actual common-cut chain from Q1 through the seeded target11::B.
The original whole parent Q/B/n remains unchanged, and n is independent of k/m.
All preceding records and the complete final residual/boundary record are retained.
Only the original Q1 length guard is required; later guards are derived.
The final target is its actual reverse-one scalar, without an invented image port.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation CarryAnnotatedPrefixInverse
open ClosingOpeningSameWordPredecessor ClosingOriginalOneEndpointCompatibility
open PhaseOneThreeEndpointCompatibility PhaseThreeFiveEndpointCompatibility
open PhaseOneThreeFiveEndpointCompatibility
open PhaseFiveSevenEndpointCompatibility PhaseSevenNineEndpointCompatibility
open PhaseNineElevenEndpointCompatibility PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
open PhaseThirteenFifteenSeededCarryAnnotatedPredecessor
open TerminalSixteenExactReversePrefixBounds
open OddPrefixChainEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace OddPrefixSeededChainEndpointCompatibility

abbrev OddPrefixSeededChainEndpointCompatible
    (one three five seven nine eleven thirteen : EndpointRow)
    (targetReverse : Nat) : Prop :=
  OddPrefixChainEndpointCompatible one three five seven nine eleven thirteen ∧
    PhaseThirteenFifteenEndpointCompatible thirteen targetReverse

def oddPrefixSeededChainEndpointPossible
    (one three five seven nine eleven thirteen : EndpointRow)
    (targetReverse : Nat) : Bool :=
  decide (OddPrefixSeededChainEndpointCompatible
    one three five seven nine eleven thirteen targetReverse)

structure OddPrefixSeededChainEndpointData
    (Q : Nat → List Nat) (B : List Nat) (k : Nat) : Prop where
  prefix_chain : OddPrefixChainEndpointData Q k
  seeded_return : PhaseThirteenFifteenEndpointData Q B k
  compatible :
    OddPrefixSeededChainEndpointCompatible
      (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
      (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
      (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
      (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k)
  possible :
    oddPrefixSeededChainEndpointPossible
      (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
      (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
      (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
      (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k)=true

theorem closing_odd_prefix_seeded_chain_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hk : k≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧ OddPrefixSeededChainEndpointData Q B k := by
  have hPrefix := (closing_odd_prefix_chain_endpoint_compatibility Q B n k hWhole hk).2
  have hFinal :=
    (closing_phase13_seeded_phase15_endpoint_compatibility
      Q B n k hWhole hPrefix.eleven_thirteen.target_length).2
  have hCompatible :
      OddPrefixSeededChainEndpointCompatible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
        (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
        (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k) :=
    ⟨hPrefix.compatible,hFinal.compatible⟩
  have hPossible :
      oddPrefixSeededChainEndpointPossible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k) (PhaseSevenExtendedEndpoint Q k)
        (PhaseNineTargetEndpoint Q k) (PhaseElevenSourceEndpoint Q k)
        (PhaseThirteenTargetEndpoint Q k) (phaseFifteenSeededReverseEndpoint B k)=true :=
    decide_eq_true hCompatible
  exact ⟨hWhole,
    { prefix_chain := hPrefix
      seeded_return := hFinal
      compatible := hCompatible
      possible := hPossible }⟩

theorem closing_odd_prefix_seeded_chain_annotated_endpoint_path
    (Q : Nat → List Nat) (B : List Nat) (n m : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hk : m+1≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧
      OddPrefixSeededChainEndpointData Q B (m+1) ∧
      PhaseThirteenFifteenSeededCarryAnnotatedPrefix Q B m ∧
      PhaseThirteenTargetEndpoint Q (m+1)∈
        (invWithPorts (11::B.take m) [2] 0 0 7 ++
          invWithPorts (11::B.take m) [6] 0 0 7).filter
            (fun row => terminal16ExactPrefixPossible row.1 2 row.2.1) := by
  have hChain :=
    (closing_odd_prefix_seeded_chain_endpoint_compatibility Q B n (m+1) hWhole hk).2
  have hm : m≤B.length := (hChain.seeded_return.seed_offset m rfl).1
  have hAnnotated :=
    closing_phase13_seeded_phase15_annotated_endpoint_compatibility Q B n m hWhole hm
  exact ⟨hWhole,hChain,hAnnotated.2.1,hAnnotated.2.2.2⟩

#print axioms UniformCapLeftTailDynamics.OddPrefixSeededChainEndpointCompatibility.closing_odd_prefix_seeded_chain_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.OddPrefixSeededChainEndpointCompatibility.closing_odd_prefix_seeded_chain_annotated_endpoint_path
end OddPrefixSeededChainEndpointCompatibility
end UniformCapLeftTailDynamics
