import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part04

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

def stemRows_032 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 13)) ++ ((stemRows_013 outputs).map (prependEndpoint 13))

theorem stemCover_032
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 1 1 0 6
      (stemRows_032 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 1
          (fun row => row∈stemRows_032 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_012 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_012 outputs).map (prependEndpoint 13)) ++ ((stemRows_013 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_013 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_012 outputs).map (prependEndpoint 13)) ++ ((stemRows_013 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 1 1 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 0 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 1 1 0 6 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_032 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0257
    hChildren result hStart

def stemRows_033 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 17)) ++ ((stemRows_019 outputs).map (prependEndpoint 17))

theorem stemCover_033
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 1 1 1 7
      (stemRows_033 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 1
          (fun row => row∈stemRows_033 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_018 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_018 outputs).map (prependEndpoint 17)) ++ ((stemRows_019 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
      have hLift : prependEndpoint 17 row∈(stemRows_019 outputs).map (prependEndpoint 17) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 17 row∈((stemRows_018 outputs).map (prependEndpoint 17)) ++ ((stemRows_019 outputs).map (prependEndpoint 17))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 1 1 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 1 1 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 1 1 1 7 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_033 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0259
    hChildren result hStart

def stemRows_034 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))

theorem stemCover_034
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 0 0 0 0 9
      (stemRows_034 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,1,0),(3,1,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_034 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_022 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_023 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 0 0 0 0 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 0 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    0 0 0 0 9 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_034 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1247
    hChildren result hStart

def stemRows_035 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))

theorem stemCover_035
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 0 0 1 0 9
      (stemRows_035 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,1,0),(13,1,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 0 0
          (fun row => row∈stemRows_035 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_028 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_029 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 0 0 1 0 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 0 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    0 0 1 0 9 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_035 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1223
    hChildren result hStart

def stemRows_036 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))

theorem stemCover_036
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 0 1 0 0 8
      (stemRows_036 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,1,0),(3,1,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_036 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_022 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_023 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 0 1 0 0 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 0 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    0 1 0 0 8 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_036 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1232
    hChildren result hStart

def stemRows_037 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 8)) ++ ((stemRows_025 outputs).map (prependEndpoint 8))

theorem stemCover_037
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 0 1 0 1 9
      (stemRows_037 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(8,0,0),(8,0,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_037 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_024 outputs) := stemCover_024 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_024 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_024 outputs).map (prependEndpoint 8)) ++ ((stemRows_025 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_025 outputs) := stemCover_025 tail outputs hTail row hRow
      have hLift : prependEndpoint 8 row∈(stemRows_025 outputs).map (prependEndpoint 8) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 8 row∈((stemRows_024 outputs).map (prependEndpoint 8)) ++ ((stemRows_025 outputs).map (prependEndpoint 8))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 0 1 0 1 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 1 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    0 1 0 1 9 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_037 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1240
    hChildren result hStart

def stemRows_038 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))

theorem stemCover_038
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 0 1 1 0 8
      (stemRows_038 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,1,0),(13,1,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_038 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_028 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
      have hLift : prependEndpoint 13 row∈(stemRows_029 outputs).map (prependEndpoint 13) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 13 row∈((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 0 1 1 0 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 0 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    0 1 1 0 8 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_038 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1252
    hChildren result hStart

def stemRows_039 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 18)) ++ ((stemRows_031 outputs).map (prependEndpoint 18))

theorem stemCover_039
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,14,17,9]++tail) [] 0 1 1 1 9
      (stemRows_039 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(18,0,0),(18,0,1)] →
        PrefixTransitionCover ([14,17,9]++tail) [] 0 1
          (fun row => row∈stemRows_039 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_030 outputs) := stemCover_030 tail outputs hTail row hRow
      have hLift : prependEndpoint 18 row∈(stemRows_030 outputs).map (prependEndpoint 18) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 18 row∈((stemRows_030 outputs).map (prependEndpoint 18)) ++ ((stemRows_031 outputs).map (prependEndpoint 18))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_031 outputs) := stemCover_031 tail outputs hTail row hRow
      have hLift : prependEndpoint 18 row∈(stemRows_031 outputs).map (prependEndpoint 18) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 18 row∈((stemRows_030 outputs).map (prependEndpoint 18)) ++ ((stemRows_031 outputs).map (prependEndpoint 18))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([16,14,17,9]++tail)=(16::([14,17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (16::([14,17,9]++tail)) [] 0 1 1 1 9 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 1 1 9)
      hInput) hResult
  exact prefix_cons_cover_of_edges 16 ([14,17,9]++tail) []
    0 1 1 1 9 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_039 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1260
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_039
