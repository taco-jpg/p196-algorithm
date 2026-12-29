import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part03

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

def stemRows_024 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 3)) ++ ((stemRows_007 outputs).map (prependEndpoint 3))

theorem stemCover_024
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 0 1 0 0 6
      (stemRows_024 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,1,0),(3,1,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 0 1
          (fun row => row∈stemRows_024 outputs) edge := by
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
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 0 1 0 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 0 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    0 1 0 0 6 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_024 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0240
    hChildren result hStart

def stemRows_025 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 8)) ++ ((stemRows_009 outputs).map (prependEndpoint 8))

theorem stemCover_025
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 0 1 0 1 7
      (stemRows_025 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(8,0,0),(8,0,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 0 1
          (fun row => row∈stemRows_025 outputs) edge := by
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
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 0 1 0 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 1 0 1 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    0 1 0 1 7 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_025 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0242
    hChildren result hStart

def stemRows_026 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 3)) ++ ((stemRows_005 outputs).map (prependEndpoint 3))

theorem stemCover_026
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 0 0 0 7
      (stemRows_026 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,0,0),(3,0,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 0
          (fun row => row∈stemRows_026 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_004 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_004 outputs).map (prependEndpoint 3)) ++ ((stemRows_005 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_005 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_004 outputs).map (prependEndpoint 3)) ++ ((stemRows_005 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 0 0 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 0 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 0 0 0 7 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_026 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0247
    hChildren result hStart

def stemRows_027 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 7)) ++ ((stemRows_011 outputs).map (prependEndpoint 7))

theorem stemCover_027
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 0 0 1 8
      (stemRows_027 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 0
          (fun row => row∈stemRows_027 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_010 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_010 outputs).map (prependEndpoint 7)) ++ ((stemRows_011 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_011 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_010 outputs).map (prependEndpoint 7)) ++ ((stemRows_011 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 0 0 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 0 0 1 8 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_027 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0249
    hChildren result hStart

def stemRows_028 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 13)) ++ ((stemRows_013 outputs).map (prependEndpoint 13))

theorem stemCover_028
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 0 1 0 7
      (stemRows_028 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 0
          (fun row => row∈stemRows_028 outputs) edge := by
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
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 0 1 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 0 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 0 1 0 7 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_028 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0251
    hChildren result hStart

def stemRows_029 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 17)) ++ ((stemRows_019 outputs).map (prependEndpoint 17))

theorem stemCover_029
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 0 1 1 8
      (stemRows_029 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 0
          (fun row => row∈stemRows_029 outputs) edge := by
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
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 0 1 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 0 1 1 8 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_029 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0253
    hChildren result hStart

def stemRows_030 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 3)) ++ ((stemRows_005 outputs).map (prependEndpoint 3))

theorem stemCover_030
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 1 0 0 6
      (stemRows_030 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(3,0,0),(3,0,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 1
          (fun row => row∈stemRows_030 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_004 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_004 outputs).map (prependEndpoint 3)) ++ ((stemRows_005 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
      have hLift : prependEndpoint 3 row∈(stemRows_005 outputs).map (prependEndpoint 3) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 3 row∈((stemRows_004 outputs).map (prependEndpoint 3)) ++ ((stemRows_005 outputs).map (prependEndpoint 3))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 1 0 0 6 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 0 0 6)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 1 0 0 6 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_030 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0254
    hChildren result hStart

def stemRows_031 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 7)) ++ ((stemRows_011 outputs).map (prependEndpoint 7))

theorem stemCover_031
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,17,9]++tail) [] 1 1 0 1 7
      (stemRows_031 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
        PrefixTransitionCover ([17,9]++tail) [] 1 1
          (fun row => row∈stemRows_031 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_010 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_010 outputs).map (prependEndpoint 7)) ++ ((stemRows_011 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
      have hLift : prependEndpoint 7 row∈(stemRows_011 outputs).map (prependEndpoint 7) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 7 row∈((stemRows_010 outputs).map (prependEndpoint 7)) ++ ((stemRows_011 outputs).map (prependEndpoint 7))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([14,17,9]++tail)=(14::([17,9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (14::([17,9]++tail)) [] 1 1 0 1 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 1 0 1 7)
      hInput) hResult
  exact prefix_cons_cover_of_edges 14 ([17,9]++tail) []
    1 1 0 1 7 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_031 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0256
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_031
