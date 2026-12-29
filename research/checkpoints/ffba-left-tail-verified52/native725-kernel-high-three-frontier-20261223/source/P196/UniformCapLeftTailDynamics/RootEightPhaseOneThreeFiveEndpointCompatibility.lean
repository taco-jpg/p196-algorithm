import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeEndpointCompatibility
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveEndpointCompatibility

/-! SAME-Q1/Q3/Q5 endpoint path. The middle triple is shared literally.
Both complete residual maps and the whole closing parent are retained.
The two necessary pair conditions are conjoined without equating carries
belonging to different words or reflected inlets.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse
open ClosingOpeningSameWordPredecessor ClosingOriginalOneEndpointCompatibility
open EarlyOddCarryAnnotatedPredecessors
open PhaseOneThreeEndpointCompatibility PhaseThreeFiveEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeFiveEndpointCompatibility

theorem same_middle_endpoint (Q : Nat → List Nat) (k : Nat) :
    OriginalThreeEndpoint Q k=PhaseThreeSourceEndpoint Q k := by
  rfl

abbrev AdjacentOneThreeFiveEndpointCompatible
    (one three five : EndpointRow) : Prop :=
  PhaseOneThreeEndpointCompatible one three ∧
    PhaseThreeFiveEndpointCompatible three five

def adjacentOneThreeFiveEndpointPossible
    (one three five : EndpointRow) : Bool :=
  decide (AdjacentOneThreeFiveEndpointCompatible one three five)

theorem closing_phase1_phase3_phase5_endpoint_path
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧
      PhaseOneThreeEndpointData Q k ∧
      PhaseThreeFiveEndpointData Q k ∧
      AdjacentOneThreeFiveEndpointCompatible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k) ∧
      adjacentOneThreeFiveEndpointPossible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k)=true := by
  have h13 := (closing_phase1_phase3_endpoint_compatibility Q B n k hWhole hk).2
  have h35 := (closing_phase3_phase5_endpoint_compatibility
    Q B n k hWhole h13.target_length).2
  have hMiddle :
      PhaseThreeFiveEndpointCompatible
        (OriginalThreeEndpoint Q k) (PhaseFiveTargetEndpoint Q k) := by
    rw [same_middle_endpoint]
    exact h35.compatible
  have hJoint :
      AdjacentOneThreeFiveEndpointCompatible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k) := ⟨h13.compatible,hMiddle⟩
  have hPossible :
      adjacentOneThreeFiveEndpointPossible
        (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
        (PhaseFiveTargetEndpoint Q k)=true := by
    change decide (AdjacentOneThreeFiveEndpointCompatible
      (OriginalOneEndpoint Q k) (OriginalThreeEndpoint Q k)
      (PhaseFiveTargetEndpoint Q k))=true
    exact decide_eq_true hJoint
  exact ⟨hWhole,h13,h35,hJoint,hPossible⟩

theorem closing_phase1_phase3_phase5_annotated_endpoint_path
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hn : n≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧
      PhaseOneAnnotatedTerminalPrefix Q B n ∧
      PhaseThreeAnnotatedTerminalPrefix Q B n ∧
      PhaseFiveAnnotatedTerminalPrefix Q B n ∧
      PhaseOneThreeEndpointData Q n ∧
      PhaseThreeFiveEndpointData Q n ∧
      AdjacentOneThreeFiveEndpointCompatible
        (OriginalOneEndpoint Q n) (OriginalThreeEndpoint Q n)
        (PhaseFiveTargetEndpoint Q n) ∧
      adjacentOneThreeFiveEndpointPossible
        (OriginalOneEndpoint Q n) (OriginalThreeEndpoint Q n)
        (PhaseFiveTargetEndpoint Q n)=true := by
  have hPath := closing_phase1_phase3_phase5_endpoint_path Q B n n hWhole hn
  have hOne := phase1_annotated_terminal_prefix Q B n hWhole.1.1 hn
  have hThree := phase3_annotated_terminal_prefix
    Q B n hWhole.1.1.1 hPath.2.1.target_length
  have hFive := phase5_annotated_terminal_prefix
    Q B n hWhole.1.1.1 hPath.2.2.1.target_length
  exact ⟨hWhole,hOne,hThree,hFive,hPath.2⟩

#print axioms UniformCapLeftTailDynamics.PhaseOneThreeFiveEndpointCompatibility.same_middle_endpoint
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeFiveEndpointCompatibility.closing_phase1_phase3_phase5_endpoint_path
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeFiveEndpointCompatibility.closing_phase1_phase3_phase5_annotated_endpoint_path
end PhaseOneThreeFiveEndpointCompatibility
end UniformCapLeftTailDynamics
