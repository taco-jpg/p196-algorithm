import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part06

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

def stemRows_048 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_048
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 1 0 0 5
      (stemRows_048 outputs) := by
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 1 0 0 5 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 0 5)
      hInput) hResult
  exact empty_plain_node_coverage 15 ([16,14,17,9]++tail) [] 0 1 0 0 5
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1278 result hStart

def stemRows_049 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 9)) ++ ((stemRows_037 outputs).map (prependEndpoint 9))

theorem stemCover_049
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 1 0 1 6
      (stemRows_049 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_049 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_036 outputs) := stemCover_036 tail outputs hTail row hRow
      have hLift : prependEndpoint 9 row∈(stemRows_036 outputs).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((stemRows_036 outputs).map (prependEndpoint 9)) ++ ((stemRows_037 outputs).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_037 outputs) := stemCover_037 tail outputs hTail row hRow
      have hLift : prependEndpoint 9 row∈(stemRows_037 outputs).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((stemRows_036 outputs).map (prependEndpoint 9)) ++ ((stemRows_037 outputs).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 1 0 1 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 1 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    0 1 0 1 6 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_049 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1279
    hChildren result hStart

def stemRows_050 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_050
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 1 1 0 5
      (stemRows_050 outputs) := by
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 1 1 0 5 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 0 5)
      hInput) hResult
  exact empty_plain_node_coverage 15 ([16,14,17,9]++tail) [] 0 1 1 0 5
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1243 result hStart

def stemRows_051 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_051
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 1 1 1 6
      (stemRows_051 outputs) := by
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 1 1 1 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 1 6)
      hInput) hResult
  exact empty_plain_node_coverage 15 ([16,14,17,9]++tail) [] 0 1 1 1 6
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1244 result hStart

def stemRows_052 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 4)) ++ ((stemRows_040 outputs).map (prependEndpoint 9))

theorem stemCover_052
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 0 0 0 6
      (stemRows_052 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_052 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
      have hLift : prependEndpoint 4 row∈(stemRows_034 outputs).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((stemRows_034 outputs).map (prependEndpoint 4)) ++ ((stemRows_040 outputs).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
      have hLift : prependEndpoint 9 row∈(stemRows_040 outputs).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((stemRows_034 outputs).map (prependEndpoint 4)) ++ ((stemRows_040 outputs).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 0 0 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 0 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    1 0 0 0 6 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_052 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1251
    hChildren result hStart

def stemRows_053 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 8)) ++ ((stemRows_039 outputs).map (prependEndpoint 8))

theorem stemCover_053
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 0 0 1 7
      (stemRows_053 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_053 outputs) edge := by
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
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 0 0 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 1 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    1 0 0 1 7 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_053 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1261
    hChildren result hStart

def stemRows_054 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 14))

theorem stemCover_054
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 0 1 0 6
      (stemRows_054 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_054 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    · intro row hRow
      have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
      have hLift : prependEndpoint 14 row∈(stemRows_040 outputs).map (prependEndpoint 14) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 14 row∈((stemRows_040 outputs).map (prependEndpoint 14))
      exact hLift
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 0 1 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 0 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    1 0 1 0 6 [(14,0,0)]
    (fun row => row∈stemRows_054 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1282
    hChildren result hStart

def stemRows_055 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 18)) ++ ((stemRows_043 outputs).map (prependEndpoint 18))

theorem stemCover_055
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 1 0 1 1 7
      (stemRows_055 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_055 outputs) edge := by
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
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 1 0 1 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 1 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    1 0 1 1 7 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_055 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1283
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_055
