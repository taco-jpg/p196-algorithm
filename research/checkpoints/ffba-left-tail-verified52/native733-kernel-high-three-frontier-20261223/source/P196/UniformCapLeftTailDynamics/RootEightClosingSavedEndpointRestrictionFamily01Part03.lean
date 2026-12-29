import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part02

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

def stemRows_016 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_016
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 1 0 0 6
      (stemRows_016 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 1 0 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 0 0 6)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 1 1 0 0 6
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0320 result hStart

def stemRows_017 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_017
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 1 0 1 7
      (stemRows_017 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 1 0 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 0 1 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 1 1 0 1 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0322 result hStart

def stemRows_018 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_018
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 1 1 0 6
      (stemRows_018 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 1 1 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 0 6)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 1 1 1 0 6
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0323 result hStart

def stemRows_019 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_019
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 1 1 1 1 7
      (stemRows_019 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 1 1 1 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 1 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 1 1 1 1 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0325 result hStart

def stemRows_020 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 3)) ++ ((stemRows_007 outputs).map (prependEndpoint 3))

theorem stemCover_020
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 0 0 0 0 7
      (stemRows_020 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,1,0),(3,1,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 0 0
          (fun row => row∈stemRows_020 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_006 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_006 outputs).map (prependEndpoint 3)) ++ ((stemRows_007 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_007 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_006 outputs).map (prependEndpoint 3)) ++ ((stemRows_007 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 0 0 0 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 0 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    0 0 0 0 7 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_020 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0233
    hChildren result hStart

def stemRows_021 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 8)) ++ ((stemRows_009 outputs).map (prependEndpoint 8))

theorem stemCover_021
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 0 0 0 1 8
      (stemRows_021 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(8,0,0),(8,0,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 0 0
          (fun row => row∈stemRows_021 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_008 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_008 outputs).map (prependEndpoint 8)) ++ ((stemRows_009 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_009 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_008 outputs).map (prependEndpoint 8)) ++ ((stemRows_009 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 0 0 0 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    0 0 0 1 8 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_021 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0235
    hChildren result hStart

def stemRows_022 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 13)) ++ ((stemRows_015 outputs).map (prependEndpoint 13))

theorem stemCover_022
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 0 0 1 0 7
      (stemRows_022 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,1,0),(13,1,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 0 0
          (fun row => row∈stemRows_022 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_014 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_014 outputs).map (prependEndpoint 13)) ++ ((stemRows_015 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_015 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_014 outputs).map (prependEndpoint 13)) ++ ((stemRows_015 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 0 0 1 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 0 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    0 0 1 0 7 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_022 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0237
    hChildren result hStart

def stemRows_023 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 18)) ++ ((stemRows_017 outputs).map (prependEndpoint 18))

theorem stemCover_023
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 0 0 1 1 8
      (stemRows_023 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(18,0,0),(18,0,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 0 0
          (fun row => row∈stemRows_023 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
      have hLift : prependEndpoint 18 row∈(stemRows_016 outputs).map (prependEndpoint 18) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 18 row∈((stemRows_016 outputs).map (prependEndpoint 18)) ++ ((stemRows_017 outputs).map (prependEndpoint 18))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
      have hLift : prependEndpoint 18 row∈(stemRows_017 outputs).map (prependEndpoint 18) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 18 row∈((stemRows_016 outputs).map (prependEndpoint 18)) ++ ((stemRows_017 outputs).map (prependEndpoint 18))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 0 0 1 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    0 0 1 1 8 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_023 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0239
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_023
