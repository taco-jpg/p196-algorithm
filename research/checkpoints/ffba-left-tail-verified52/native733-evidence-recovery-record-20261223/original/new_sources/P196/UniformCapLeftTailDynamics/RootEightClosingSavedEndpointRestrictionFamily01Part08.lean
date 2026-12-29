import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part07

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

def stemRows_056 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_056
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 1 0 0 5
      (stemRows_056 outputs) := by
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 1 0 0 5 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 0 0 5)
      hInput) hResult
  exact empty_plain_node_coverage 15 ([16,14,17,9]++tail) [] 1 1 0 0 5
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1285 result hStart

def stemRows_057 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 8)) ++ ((stemRows_039 outputs).map (prependEndpoint 8))

theorem stemCover_057
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 1 0 1 6
      (stemRows_057 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 1 1
          (fun row => row∈stemRows_057 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_038 outputs) := stemCover_038 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_038 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_038 outputs).map (prependEndpoint 8)) ++ ((stemRows_039 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_039 outputs) := stemCover_039 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_039 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_038 outputs).map (prependEndpoint 8)) ++ ((stemRows_039 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 1 0 1 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 0 1 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    1 1 0 1 6 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_057 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1286
    hChildren result hStart

def stemRows_058 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_058
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 1 1 0 5
      (stemRows_058 outputs) := by
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 1 1 0 5 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 0 5)
      hInput) hResult
  exact empty_plain_node_coverage 15 ([16,14,17,9]++tail) [] 1 1 1 0 5
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1263 result hStart

def stemRows_059 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 18)) ++ ((stemRows_043 outputs).map (prependEndpoint 18))

theorem stemCover_059
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 1 1 1 6
      (stemRows_059 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 1 1
          (fun row => row∈stemRows_059 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_042 outputs) := stemCover_042 tail outputs hTail row hRow
      have hLift : prependEndpoint 18 row∈(stemRows_042 outputs).map (prependEndpoint 18) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 18 row∈((stemRows_042 outputs).map (prependEndpoint 18)) ++ ((stemRows_043 outputs).map (prependEndpoint 18))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_043 outputs) := stemCover_043 tail outputs hTail row hRow
      have hLift : prependEndpoint 18 row∈(stemRows_043 outputs).map (prependEndpoint 18) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 18 row∈((stemRows_042 outputs).map (prependEndpoint 18)) ++ ((stemRows_043 outputs).map (prependEndpoint 18))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 1 1 1 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 1 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    1 1 1 1 6 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_059 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1270
    hChildren result hStart

def stemRows_060 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_044 outputs).map (prependEndpoint 3)) ++ ((stemRows_045 outputs).map (prependEndpoint 3))

theorem stemCover_060
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 0 0 0 0 4
      (stemRows_060 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,0,0),(3,0,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_060 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_044 outputs) := stemCover_044 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_044 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_044 outputs).map (prependEndpoint 3)) ++ ((stemRows_045 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_045 outputs) := stemCover_045 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_045 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_044 outputs).map (prependEndpoint 3)) ++ ((stemRows_045 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 0 0 0 0 4 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 0 4)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    0 0 0 0 4 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_060 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1242
    hChildren result hStart

def stemRows_061 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_050 outputs).map (prependEndpoint 7)) ++ ((stemRows_051 outputs).map (prependEndpoint 7))

theorem stemCover_061
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 0 0 0 1 5
      (stemRows_061 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_061 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_050 outputs) := stemCover_050 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_050 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_050 outputs).map (prependEndpoint 7)) ++ ((stemRows_051 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_051 outputs) := stemCover_051 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_051 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_050 outputs).map (prependEndpoint 7)) ++ ((stemRows_051 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 0 0 0 1 5 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 1 5)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    0 0 0 1 5 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_061 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1245
    hChildren result hStart

def stemRows_062 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_052 outputs).map (prependEndpoint 13)) ++ ((stemRows_053 outputs).map (prependEndpoint 13))

theorem stemCover_062
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 0 1 1 0 3
      (stemRows_062 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_062 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_052 outputs) := stemCover_052 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_052 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_052 outputs).map (prependEndpoint 13)) ++ ((stemRows_053 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_053 outputs) := stemCover_053 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_053 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_052 outputs).map (prependEndpoint 13)) ++ ((stemRows_053 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 0 1 1 0 3 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 0 3)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    0 1 1 0 3 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_062 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1262
    hChildren result hStart

def stemRows_063 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_058 outputs).map (prependEndpoint 17)) ++ ((stemRows_059 outputs).map (prependEndpoint 17))

theorem stemCover_063
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 0 1 1 1 4
      (stemRows_063 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_063 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_058 outputs) := stemCover_058 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_058 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_058 outputs).map (prependEndpoint 17)) ++ ((stemRows_059 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_059 outputs) := stemCover_059 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_059 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_058 outputs).map (prependEndpoint 17)) ++ ((stemRows_059 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 0 1 1 1 4 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 1 4)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    0 1 1 1 4 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_063 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1271
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_057
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_058
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_059
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_060
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_061
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_062
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_063
