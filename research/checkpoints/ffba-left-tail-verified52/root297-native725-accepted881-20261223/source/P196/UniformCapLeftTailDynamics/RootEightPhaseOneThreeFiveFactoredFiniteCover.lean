import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeFiveEndpointCompatibility

/-! Finite factored coverage at the SAME Q1/Q3/Q5 cut.
The complete imported endpoint path is retained first. The Q1 cover is
selected by the middle row's own prefix. Complete Q3 and Q5 covers are
required for the actual target prefixes. A certified cover of supported
middle rows then transfers to the actual Q3 row without a triple product.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingOriginalOneEndpointCompatibility
open EarlyOddCarryAnnotatedPredecessors
open PhaseOneThreeEndpointCompatibility PhaseThreeFiveEndpointCompatibility
open PhaseOneThreeFiveEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeFiveFactoredFiniteCover

abbrev OneFilteredRows (middle : List Nat) : List EndpointRow :=
  (prefixPreimagesWithPorts middle [] 1 0 1 0 4).filter
    (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)

abbrev ThreeFilteredRows (target : List Nat) : List EndpointRow :=
  (invWithPorts target [] 1 1 1).filter
    (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)

abbrev FiveFilteredRows (target : List Nat) : List EndpointRow :=
  (invWithPorts target [] 1 0 1).filter
    (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)

abbrev EndpointRowsCover (candidates rows : List EndpointRow) : Prop :=
  ∀ row : EndpointRow, row∈candidates → row∈rows

abbrev FactoredMiddleSupport
    (oneRows : List Nat → List EndpointRow)
    (fiveRows : List EndpointRow) (middle : EndpointRow) : Prop :=
  (∃ one : EndpointRow, one∈oneRows middle.1 ∧
    PhaseOneThreeEndpointCompatible one middle) ∧
  (∃ five : EndpointRow, five∈fiveRows ∧
    PhaseThreeFiveEndpointCompatible middle five)

abbrev FactoredMiddleCover
    (oneRows : List Nat → List EndpointRow)
    (threeRows fiveRows retainedMiddleRows : List EndpointRow) : Prop :=
  ∀ middle : EndpointRow, middle∈threeRows →
    FactoredMiddleSupport oneRows fiveRows middle →
      middle∈retainedMiddleRows

abbrev WholeEndpointPath
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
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
      (PhaseFiveTargetEndpoint Q n)=true

abbrev FactoredEndpointPath
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (oneRows : List Nat → List EndpointRow)
    (threeRows fiveRows : List EndpointRow) : Prop :=
  WholeEndpointPath Q B n ∧
    OriginalOneEndpoint Q n∈oneRows ((Q 3).take n) ∧
    OriginalThreeEndpoint Q n∈threeRows ∧
    PhaseFiveTargetEndpoint Q n∈fiveRows ∧
    FactoredMiddleSupport oneRows fiveRows (OriginalThreeEndpoint Q n)

theorem closing_factored_middle_support
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (oneRows : List Nat → List EndpointRow)
    (threeRows fiveRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hn : n≤(Q 1).length)
    (hThreeCover :
      EndpointRowsCover (ThreeFilteredRows ((Q 5).take n)) threeRows)
    (hFiveCover :
      EndpointRowsCover (FiveFilteredRows ((Q 7).take n)) fiveRows)
    (hOneCover :
      ∀ middle : EndpointRow, middle∈threeRows →
        EndpointRowsCover (OneFilteredRows middle.1) (oneRows middle.1)) :
    FactoredEndpointPath Q B n oneRows threeRows fiveRows := by
  have hPath : WholeEndpointPath Q B n :=
    closing_phase1_phase3_phase5_annotated_endpoint_path Q B n hWhole hn
  have hOne : PhaseOneAnnotatedTerminalPrefix Q B n := hPath.2.1
  have hThree : PhaseThreeAnnotatedTerminalPrefix Q B n := hPath.2.2.1
  have hFive : PhaseFiveAnnotatedTerminalPrefix Q B n := hPath.2.2.2.1
  have hJoint :
      AdjacentOneThreeFiveEndpointCompatible
        (OriginalOneEndpoint Q n) (OriginalThreeEndpoint Q n)
        (PhaseFiveTargetEndpoint Q n) := hPath.2.2.2.2.2.2.1
  have hOneRaw :
      OriginalOneEndpoint Q n∈OneFilteredRows ((Q 3).take n) :=
    hOne.2.2.2.2.2.1
  have hThreeRaw :
      OriginalThreeEndpoint Q n∈ThreeFilteredRows ((Q 5).take n) :=
    hThree.2.2.2.2.1
  have hFiveRaw :
      PhaseFiveTargetEndpoint Q n∈FiveFilteredRows ((Q 7).take n) :=
    hFive.2.2.2.2.2.1
  have hThreeMember : OriginalThreeEndpoint Q n∈threeRows :=
    hThreeCover (OriginalThreeEndpoint Q n) hThreeRaw
  have hFiveMember : PhaseFiveTargetEndpoint Q n∈fiveRows :=
    hFiveCover (PhaseFiveTargetEndpoint Q n) hFiveRaw
  have hOneMember :
      OriginalOneEndpoint Q n∈oneRows ((OriginalThreeEndpoint Q n).1) :=
    hOneCover (OriginalThreeEndpoint Q n) hThreeMember
      (OriginalOneEndpoint Q n) hOneRaw
  have hSupport :
      FactoredMiddleSupport oneRows fiveRows (OriginalThreeEndpoint Q n) :=
    ⟨⟨OriginalOneEndpoint Q n,hOneMember,hJoint.1⟩,
      ⟨PhaseFiveTargetEndpoint Q n,hFiveMember,hJoint.2⟩⟩
  exact ⟨hPath,hOneMember,hThreeMember,hFiveMember,hSupport⟩

theorem closing_factored_middle_cover
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (oneRows : List Nat → List EndpointRow)
    (threeRows fiveRows retainedMiddleRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hn : n≤(Q 1).length)
    (hThreeCover :
      EndpointRowsCover (ThreeFilteredRows ((Q 5).take n)) threeRows)
    (hFiveCover :
      EndpointRowsCover (FiveFilteredRows ((Q 7).take n)) fiveRows)
    (hOneCover :
      ∀ middle : EndpointRow, middle∈threeRows →
        EndpointRowsCover (OneFilteredRows middle.1) (oneRows middle.1))
    (hFactored : FactoredMiddleCover oneRows threeRows fiveRows retainedMiddleRows) :
    FactoredEndpointPath Q B n oneRows threeRows fiveRows ∧
      OriginalThreeEndpoint Q n∈retainedMiddleRows := by
  have hPath := closing_factored_middle_support
    Q B n oneRows threeRows fiveRows hWhole hn hThreeCover hFiveCover hOneCover
  have hRetained : OriginalThreeEndpoint Q n∈retainedMiddleRows :=
    hFactored (OriginalThreeEndpoint Q n) hPath.2.2.1 hPath.2.2.2.2
  exact ⟨hPath,hRetained⟩

theorem closing_factored_middle_empty_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (oneRows : List Nat → List EndpointRow)
    (threeRows fiveRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hn : n≤(Q 1).length)
    (hThreeCover :
      EndpointRowsCover (ThreeFilteredRows ((Q 5).take n)) threeRows)
    (hFiveCover :
      EndpointRowsCover (FiveFilteredRows ((Q 7).take n)) fiveRows)
    (hOneCover :
      ∀ middle : EndpointRow, middle∈threeRows →
        EndpointRowsCover (OneFilteredRows middle.1) (oneRows middle.1))
    (hEmpty : FactoredMiddleCover oneRows threeRows fiveRows []) :
    False := by
  have hPath := closing_factored_middle_cover
    Q B n oneRows threeRows fiveRows [] hWhole hn hThreeCover hFiveCover hOneCover hEmpty
  have hNil : OriginalThreeEndpoint Q n∈([] : List EndpointRow) := hPath.2
  cases hNil

#print axioms UniformCapLeftTailDynamics.PhaseOneThreeFiveFactoredFiniteCover.closing_factored_middle_support
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeFiveFactoredFiniteCover.closing_factored_middle_cover
#print axioms UniformCapLeftTailDynamics.PhaseOneThreeFiveFactoredFiniteCover.closing_factored_middle_empty_impossible
end PhaseOneThreeFiveFactoredFiniteCover
end UniformCapLeftTailDynamics
