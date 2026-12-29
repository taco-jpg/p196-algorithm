import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part09

/-! Arbitrary-suffix coverage for the fixed leading eight cells [12,12,10,15,16,14,17,9].
The suffix covers are hypotheses until instantiated with recorded two-cell DAGs.
Actual conclusions preserve the whole original parent and leave its image endpoint unrestricted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover
open ClosingTerminalFilteredCoverage ClosingSavedEndpointRestrictionShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedEndpointRestrictionFamily01

def stemRows_072 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_068 outputs).map (prependEndpoint 4)) ++ ((stemRows_069 outputs).map (prependEndpoint 4))

theorem stemCover_072
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,12,10,15,16,14,17,9]++tail) [] 0 1 0 0 3
      (stemRows_072 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(4,0,0),(4,0,1)] →
        PrefixTransitionCover ([12,10,15,16,14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_072 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_068 outputs) := stemCover_068 tail outputs hTail row hRow
      have hLift : prependEndpoint 4 row∈(stemRows_068 outputs).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((stemRows_068 outputs).map (prependEndpoint 4)) ++ ((stemRows_069 outputs).map (prependEndpoint 4))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_069 outputs) := stemCover_069 tail outputs hTail row hRow
      have hLift : prependEndpoint 4 row∈(stemRows_069 outputs).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((stemRows_068 outputs).map (prependEndpoint 4)) ++ ((stemRows_069 outputs).map (prependEndpoint 4))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([12,12,10,15,16,14,17,9]++tail)=(12::([12,10,15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (12::([12,10,15,16,14,17,9]++tail)) [] 0 1 0 0 3 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 0 3)
      hInput) hResult
  exact prefix_cons_cover_of_edges 12 ([12,10,15,16,14,17,9]++tail) []
    0 1 0 0 3 [(4,0,0),(4,0,1)]
    (fun row => row∈stemRows_072 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1273
    hChildren result hStart

def stemRows_073 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_070 outputs).map (prependEndpoint 8)) ++ ((stemRows_071 outputs).map (prependEndpoint 8))

theorem stemCover_073
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,12,10,15,16,14,17,9]++tail) [] 0 1 0 1 4
      (stemRows_073 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
        PrefixTransitionCover ([12,10,15,16,14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_073 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_070 outputs) := stemCover_070 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_070 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_070 outputs).map (prependEndpoint 8)) ++ ((stemRows_071 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_071 outputs) := stemCover_071 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_071 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_070 outputs).map (prependEndpoint 8)) ++ ((stemRows_071 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([12,12,10,15,16,14,17,9]++tail)=(12::([12,10,15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (12::([12,10,15,16,14,17,9]++tail)) [] 0 1 0 1 4 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 1 4)
      hInput) hResult
  exact prefix_cons_cover_of_edges 12 ([12,10,15,16,14,17,9]++tail) []
    0 1 0 1 4 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_073 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1289
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_072
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_073
