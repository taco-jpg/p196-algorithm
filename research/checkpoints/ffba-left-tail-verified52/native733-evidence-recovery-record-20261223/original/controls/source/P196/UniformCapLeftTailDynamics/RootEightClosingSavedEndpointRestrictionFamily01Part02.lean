import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part01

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

def stemRows_008 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_008
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 1 0 0 6
      (stemRows_008 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 1 0 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 0 6)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 0 1 0 0 6
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0310 result hStart

def stemRows_009 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_009
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 1 0 1 7
      (stemRows_009 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 1 0 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 1 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 0 1 0 1 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0312 result hStart

def stemRows_010 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_010
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 1 1 0 6
      (stemRows_010 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 1 1 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 0 6)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 0 1 1 0 6
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0313 result hStart

def stemRows_011 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_011
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 1 1 1 7
      (stemRows_011 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 1 1 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 1 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 0 1 1 1 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0315 result hStart

def stemRows_012 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_012
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 0 0 0 7
      (stemRows_012 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 0 0 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 0 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 1 0 0 0 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0316 result hStart

def stemRows_013 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 4)) ++ ((stemRows_002 outputs).map (prependEndpoint 9))

theorem stemCover_013
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 0 0 1 8
      (stemRows_013 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(4,0,1),(9,0,1)] →
        PrefixTransitionCover ([9]++tail) [] 1 0
          (fun row => row∈stemRows_013 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_000 outputs) := stemCover_000 tail outputs hTail row hRow
      have hLift : prependEndpoint 4 row∈(stemRows_000 outputs).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((stemRows_000 outputs).map (prependEndpoint 4)) ++ ((stemRows_002 outputs).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
      have hLift : prependEndpoint 9 row∈(stemRows_002 outputs).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((stemRows_000 outputs).map (prependEndpoint 4)) ++ ((stemRows_002 outputs).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 0 0 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 17 ([9]++tail) []
    1 0 0 1 8 [(4,0,1),(9,0,1)]
    (fun row => row∈stemRows_013 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0317
    hChildren result hStart

def stemRows_014 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_014
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 0 1 0 7
      (stemRows_014 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 0 1 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 0 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 1 0 1 0 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0318 result hStart

def stemRows_015 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 14))

theorem stemCover_015
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 0 1 1 8
      (stemRows_015 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(14,0,1)] →
        PrefixTransitionCover ([9]++tail) [] 1 0
          (fun row => row∈stemRows_015 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    · intro row hRow
      have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
      have hLift : prependEndpoint 14 row∈(stemRows_002 outputs).map (prependEndpoint 14) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 14 row∈((stemRows_002 outputs).map (prependEndpoint 14))
      exact hLift
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 0 1 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 17 ([9]++tail) []
    1 0 1 1 8 [(14,0,1)]
    (fun row => row∈stemRows_015 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0319
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_015
