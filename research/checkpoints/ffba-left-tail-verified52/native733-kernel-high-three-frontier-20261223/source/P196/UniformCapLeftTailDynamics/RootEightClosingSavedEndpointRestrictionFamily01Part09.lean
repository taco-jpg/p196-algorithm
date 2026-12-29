import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part08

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

def stemRows_064 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_046 outputs).map (prependEndpoint 2)) ++ ((stemRows_047 outputs).map (prependEndpoint 2))

theorem stemCover_064
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 1 0 0 0 4
      (stemRows_064 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_064 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_046 outputs) := stemCover_046 tail outputs hTail row hRow
      have hLift : prependEndpoint 2 row∈(stemRows_046 outputs).map (prependEndpoint 2) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 2 row∈((stemRows_046 outputs).map (prependEndpoint 2)) ++ ((stemRows_047 outputs).map (prependEndpoint 2))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_047 outputs) := stemCover_047 tail outputs hTail row hRow
      have hLift : prependEndpoint 2 row∈(stemRows_047 outputs).map (prependEndpoint 2) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 2 row∈((stemRows_046 outputs).map (prependEndpoint 2)) ++ ((stemRows_047 outputs).map (prependEndpoint 2))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 1 0 0 0 4 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 0 4)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    1 0 0 0 4 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_064 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1277
    hChildren result hStart

def stemRows_065 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_048 outputs).map (prependEndpoint 7)) ++ ((stemRows_049 outputs).map (prependEndpoint 7))

theorem stemCover_065
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 1 0 0 1 5
      (stemRows_065 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_065 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_048 outputs) := stemCover_048 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_048 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_048 outputs).map (prependEndpoint 7)) ++ ((stemRows_049 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_049 outputs) := stemCover_049 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_049 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_048 outputs).map (prependEndpoint 7)) ++ ((stemRows_049 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 1 0 0 1 5 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 1 5)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    1 0 0 1 5 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_065 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1280
    hChildren result hStart

def stemRows_066 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_054 outputs).map (prependEndpoint 12)) ++ ((stemRows_055 outputs).map (prependEndpoint 12))

theorem stemCover_066
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 1 1 1 0 3
      (stemRows_066 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 1 1
          (fun row => row∈stemRows_066 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_054 outputs) := stemCover_054 tail outputs hTail row hRow
      have hLift : prependEndpoint 12 row∈(stemRows_054 outputs).map (prependEndpoint 12) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 12 row∈((stemRows_054 outputs).map (prependEndpoint 12)) ++ ((stemRows_055 outputs).map (prependEndpoint 12))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_055 outputs) := stemCover_055 tail outputs hTail row hRow
      have hLift : prependEndpoint 12 row∈(stemRows_055 outputs).map (prependEndpoint 12) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 12 row∈((stemRows_054 outputs).map (prependEndpoint 12)) ++ ((stemRows_055 outputs).map (prependEndpoint 12))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 1 1 1 0 3 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 0 3)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    1 1 1 0 3 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_066 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1284
    hChildren result hStart

def stemRows_067 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_056 outputs).map (prependEndpoint 17)) ++ ((stemRows_057 outputs).map (prependEndpoint 17))

theorem stemCover_067
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,14,17,9]++tail) [] 1 1 1 1 4
      (stemRows_067 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
        PrefixTransitionCover ([15,16,14,17,9]++tail) [] 1 1
          (fun row => row∈stemRows_067 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_056 outputs) := stemCover_056 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_056 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_056 outputs).map (prependEndpoint 17)) ++ ((stemRows_057 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_057 outputs) := stemCover_057 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_057 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_056 outputs).map (prependEndpoint 17)) ++ ((stemRows_057 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([10,15,16,14,17,9]++tail)=(10::([15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (10::([15,16,14,17,9]++tail)) [] 1 1 1 1 4 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 1 4)
      hInput) hResult
  exact prefix_cons_cover_of_edges 10 ([15,16,14,17,9]++tail) []
    1 1 1 1 4 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_067 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1287
    hChildren result hStart

def stemRows_068 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_060 outputs).map (prependEndpoint 2)) ++ ((stemRows_061 outputs).map (prependEndpoint 2))

theorem stemCover_068
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,14,17,9]++tail) [] 0 0 0 0 8
      (stemRows_068 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(2,0,0),(2,0,1)] →
        PrefixTransitionCover ([10,15,16,14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_068 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_060 outputs) := stemCover_060 tail outputs hTail row hRow
      have hLift : prependEndpoint 2 row∈(stemRows_060 outputs).map (prependEndpoint 2) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 2 row∈((stemRows_060 outputs).map (prependEndpoint 2)) ++ ((stemRows_061 outputs).map (prependEndpoint 2))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_061 outputs) := stemCover_061 tail outputs hTail row hRow
      have hLift : prependEndpoint 2 row∈(stemRows_061 outputs).map (prependEndpoint 2) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 2 row∈((stemRows_060 outputs).map (prependEndpoint 2)) ++ ((stemRows_061 outputs).map (prependEndpoint 2))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([12,10,15,16,14,17,9]++tail)=(12::([10,15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (12::([10,15,16,14,17,9]++tail)) [] 0 0 0 0 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 0 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 12 ([10,15,16,14,17,9]++tail) []
    0 0 0 0 8 [(2,0,0),(2,0,1)]
    (fun row => row∈stemRows_068 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1246
    hChildren result hStart

def stemRows_069 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_062 outputs).map (prependEndpoint 6)) ++ ((stemRows_063 outputs).map (prependEndpoint 6))

theorem stemCover_069
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,14,17,9]++tail) [] 0 0 0 1 9
      (stemRows_069 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(6,1,0),(6,1,1)] →
        PrefixTransitionCover ([10,15,16,14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_069 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_062 outputs) := stemCover_062 tail outputs hTail row hRow
      have hLift : prependEndpoint 6 row∈(stemRows_062 outputs).map (prependEndpoint 6) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 6 row∈((stemRows_062 outputs).map (prependEndpoint 6)) ++ ((stemRows_063 outputs).map (prependEndpoint 6))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_063 outputs) := stemCover_063 tail outputs hTail row hRow
      have hLift : prependEndpoint 6 row∈(stemRows_063 outputs).map (prependEndpoint 6) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 6 row∈((stemRows_062 outputs).map (prependEndpoint 6)) ++ ((stemRows_063 outputs).map (prependEndpoint 6))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([12,10,15,16,14,17,9]++tail)=(12::([10,15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (12::([10,15,16,14,17,9]++tail)) [] 0 0 0 1 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 1 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 12 ([10,15,16,14,17,9]++tail) []
    0 0 0 1 9 [(6,1,0),(6,1,1)]
    (fun row => row∈stemRows_069 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1272
    hChildren result hStart

def stemRows_070 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_064 outputs).map (prependEndpoint 12)) ++ ((stemRows_065 outputs).map (prependEndpoint 12))

theorem stemCover_070
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,14,17,9]++tail) [] 0 1 1 0 7
      (stemRows_070 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
        PrefixTransitionCover ([10,15,16,14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_070 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_064 outputs) := stemCover_064 tail outputs hTail row hRow
      have hLift : prependEndpoint 12 row∈(stemRows_064 outputs).map (prependEndpoint 12) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 12 row∈((stemRows_064 outputs).map (prependEndpoint 12)) ++ ((stemRows_065 outputs).map (prependEndpoint 12))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_065 outputs) := stemCover_065 tail outputs hTail row hRow
      have hLift : prependEndpoint 12 row∈(stemRows_065 outputs).map (prependEndpoint 12) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 12 row∈((stemRows_064 outputs).map (prependEndpoint 12)) ++ ((stemRows_065 outputs).map (prependEndpoint 12))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([12,10,15,16,14,17,9]++tail)=(12::([10,15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (12::([10,15,16,14,17,9]++tail)) [] 0 1 1 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 0 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 12 ([10,15,16,14,17,9]++tail) []
    0 1 1 0 7 [(12,0,0),(12,0,1)]
    (fun row => row∈stemRows_070 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1281
    hChildren result hStart

def stemRows_071 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_066 outputs).map (prependEndpoint 16)) ++ ((stemRows_067 outputs).map (prependEndpoint 16))

theorem stemCover_071
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,14,17,9]++tail) [] 0 1 1 1 8
      (stemRows_071 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
        PrefixTransitionCover ([10,15,16,14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_071 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_066 outputs) := stemCover_066 tail outputs hTail row hRow
      have hLift : prependEndpoint 16 row∈(stemRows_066 outputs).map (prependEndpoint 16) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 16 row∈((stemRows_066 outputs).map (prependEndpoint 16)) ++ ((stemRows_067 outputs).map (prependEndpoint 16))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_067 outputs) := stemCover_067 tail outputs hTail row hRow
      have hLift : prependEndpoint 16 row∈(stemRows_067 outputs).map (prependEndpoint 16) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 16 row∈((stemRows_066 outputs).map (prependEndpoint 16)) ++ ((stemRows_067 outputs).map (prependEndpoint 16))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([12,10,15,16,14,17,9]++tail)=(12::([10,15,16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (12::([10,15,16,14,17,9]++tail)) [] 0 1 1 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 12 ([10,15,16,14,17,9]++tail) []
    0 1 1 1 8 [(16,1,0),(16,1,1)]
    (fun row => row∈stemRows_071 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1288
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_064
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_065
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_066
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_067
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_068
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_069
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_070
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_071
