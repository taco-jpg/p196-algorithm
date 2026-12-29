import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part05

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

def stemRows_040 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 3)) ++ ((stemRows_021 outputs).map (prependEndpoint 3))

theorem stemCover_040
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 1 0 0 0 9
      (stemRows_040 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,0,0),(3,0,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_040 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_020 outputs) := stemCover_020 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_020 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_020 outputs).map (prependEndpoint 3)) ++ ((stemRows_021 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_021 outputs) := stemCover_021 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_021 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_020 outputs).map (prependEndpoint 3)) ++ ((stemRows_021 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 1 0 0 0 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 0 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    1 0 0 0 9 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_040 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1250
    hChildren result hStart

def stemRows_041 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))

theorem stemCover_041
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 1 0 1 0 9
      (stemRows_041 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 1 0
          (fun row => row∈stemRows_041 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_026 outputs) := stemCover_026 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_026 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_027 outputs) := stemCover_027 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_027 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 1 0 1 0 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 0 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    1 0 1 0 9 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_041 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1274
    hChildren result hStart

def stemRows_042 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))

theorem stemCover_042
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 1 1 1 0 8
      (stemRows_042 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 1 1
          (fun row => row∈stemRows_042 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_026 outputs) := stemCover_026 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_026 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_027 outputs) := stemCover_027 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_027 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 1 1 1 0 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 0 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    1 1 1 0 8 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_042 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1266
    hChildren result hStart

def stemRows_043 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 17)) ++ ((stemRows_033 outputs).map (prependEndpoint 17))

theorem stemCover_043
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 1 1 1 1 9
      (stemRows_043 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 1 1
          (fun row => row∈stemRows_043 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_032 outputs) := stemCover_032 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_032 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_032 outputs).map (prependEndpoint 17)) ++ ((stemRows_033 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_033 outputs) := stemCover_033 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_033 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_032 outputs).map (prependEndpoint 17)) ++ ((stemRows_033 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 1 1 1 1 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 1 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    1 1 1 1 9 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_043 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1269
    hChildren result hStart

def stemRows_044 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_035 outputs).map (prependEndpoint 4))

theorem stemCover_044
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 0 0 0 6
      (stemRows_044 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_044 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    · intro row hRow
      have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
      have hLift : prependEndpoint 4 row∈(stemRows_035 outputs).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((stemRows_035 outputs).map (prependEndpoint 4))
      exact hLift
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 0 0 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 0 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    0 0 0 0 6 [(4,1,0)]
    (fun row => row∈stemRows_044 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1224
    hChildren result hStart

def stemRows_045 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 9)) ++ ((stemRows_037 outputs).map (prependEndpoint 9))

theorem stemCover_045
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 0 0 1 7
      (stemRows_045 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_045 outputs) edge := by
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
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 0 0 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 1 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    0 0 0 1 7 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_045 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1241
    hChildren result hStart

def stemRows_046 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_035 outputs).map (prependEndpoint 9)) ++ ((stemRows_041 outputs).map (prependEndpoint 14))

theorem stemCover_046
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 0 1 0 6
      (stemRows_046 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
        PrefixTransitionCover ([16,14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_046 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
      have hLift : prependEndpoint 9 row∈(stemRows_035 outputs).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((stemRows_035 outputs).map (prependEndpoint 9)) ++ ((stemRows_041 outputs).map (prependEndpoint 14))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
      have hLift : prependEndpoint 14 row∈(stemRows_041 outputs).map (prependEndpoint 14) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 14 row∈((stemRows_035 outputs).map (prependEndpoint 9)) ++ ((stemRows_041 outputs).map (prependEndpoint 14))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 0 1 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 0 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 15 ([16,14,17,9]++tail) []
    0 0 1 0 6 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_046 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1275
    hChildren result hStart

def stemRows_047 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_047
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,14,17,9]++tail) [] 0 0 1 1 7
      (stemRows_047 outputs) := by
  intro result hResult
  have hInput : ([15,16,14,17,9]++tail)=(15::([16,14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (15::([16,14,17,9]++tail)) [] 0 0 1 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 1 7)
      hInput) hResult
  exact empty_plain_node_coverage 15 ([16,14,17,9]++tail) [] 0 0 1 1 7
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1276 result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_047
