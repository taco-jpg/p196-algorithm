import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail03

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

def familyTailStates : List TailPortState := [(0,0,0,1,0),(0,0,1,1,0),(1,0,0,1,0),(1,0,1,1,0)]

def stemRows_000 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,0,1,1,0)).map (prependEndpoint 4))

theorem stemCover_000
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([9]++tail) [] 0 0 0 1 0
      (stemRows_000 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
        PrefixTransitionCover tail [] 0 0
          (fun row => row∈stemRows_000 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    · intro row hRow
      have hChild : row∈(outputs (0,0,1,1,0)) := hTail (0,0,1,1,0) (by decide) row hRow
      have hLift : prependEndpoint 4 row∈(outputs (0,0,1,1,0)).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((outputs (0,0,1,1,0)).map (prependEndpoint 4))
      exact hLift
  intro result hResult
  have hInput : ([9]++tail)=(9::tail) := rfl
  have hStart : result∈prefixPreimagesWithPorts (9::tail) [] 0 0 0 1 0 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 1 0)
      hInput) hResult
  exact prefix_cons_cover_of_edges 9 tail []
    0 0 0 1 0 [(4,1,1)]
    (fun row => row∈stemRows_000 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0541
    hChildren result hStart

def stemRows_001 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,0,1,1,0)).map (prependEndpoint 9)) ++ ((outputs (1,0,1,1,0)).map (prependEndpoint 14))

theorem stemCover_001
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([9]++tail) [] 0 0 1 1 0
      (stemRows_001 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(9,1,1),(14,1,1)] →
        PrefixTransitionCover tail [] 0 0
          (fun row => row∈stemRows_001 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(outputs (0,0,1,1,0)) := hTail (0,0,1,1,0) (by decide) row hRow
      have hLift : prependEndpoint 9 row∈(outputs (0,0,1,1,0)).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((outputs (0,0,1,1,0)).map (prependEndpoint 9)) ++ ((outputs (1,0,1,1,0)).map (prependEndpoint 14))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(outputs (1,0,1,1,0)) := hTail (1,0,1,1,0) (by decide) row hRow
      have hLift : prependEndpoint 14 row∈(outputs (1,0,1,1,0)).map (prependEndpoint 14) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 14 row∈((outputs (0,0,1,1,0)).map (prependEndpoint 9)) ++ ((outputs (1,0,1,1,0)).map (prependEndpoint 14))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([9]++tail)=(9::tail) := rfl
  have hStart : result∈prefixPreimagesWithPorts (9::tail) [] 0 0 1 1 0 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 1 0)
      hInput) hResult
  exact prefix_cons_cover_of_edges 9 tail []
    0 0 1 1 0 [(9,1,1),(14,1,1)]
    (fun row => row∈stemRows_001 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0544
    hChildren result hStart

def stemRows_002 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,0,0,1,0)).map (prependEndpoint 4)) ++ ((outputs (1,0,0,1,0)).map (prependEndpoint 9))

theorem stemCover_002
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([9]++tail) [] 1 0 0 1 0
      (stemRows_002 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(4,0,1),(9,0,1)] →
        PrefixTransitionCover tail [] 1 0
          (fun row => row∈stemRows_002 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(outputs (0,0,0,1,0)) := hTail (0,0,0,1,0) (by decide) row hRow
      have hLift : prependEndpoint 4 row∈(outputs (0,0,0,1,0)).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((outputs (0,0,0,1,0)).map (prependEndpoint 4)) ++ ((outputs (1,0,0,1,0)).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(outputs (1,0,0,1,0)) := hTail (1,0,0,1,0) (by decide) row hRow
      have hLift : prependEndpoint 9 row∈(outputs (1,0,0,1,0)).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((outputs (0,0,0,1,0)).map (prependEndpoint 4)) ++ ((outputs (1,0,0,1,0)).map (prependEndpoint 9))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([9]++tail)=(9::tail) := rfl
  have hStart : result∈prefixPreimagesWithPorts (9::tail) [] 1 0 0 1 0 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 0 1 0)
      hInput) hResult
  exact prefix_cons_cover_of_edges 9 tail []
    1 0 0 1 0 [(4,0,1),(9,0,1)]
    (fun row => row∈stemRows_002 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0553
    hChildren result hStart

def stemRows_003 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,0,0,1,0)).map (prependEndpoint 14))

theorem stemCover_003
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([9]++tail) [] 1 0 1 1 0
      (stemRows_003 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(14,0,1)] →
        PrefixTransitionCover tail [] 1 0
          (fun row => row∈stemRows_003 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    · intro row hRow
      have hChild : row∈(outputs (1,0,0,1,0)) := hTail (1,0,0,1,0) (by decide) row hRow
      have hLift : prependEndpoint 14 row∈(outputs (1,0,0,1,0)).map (prependEndpoint 14) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 14 row∈((outputs (1,0,0,1,0)).map (prependEndpoint 14))
      exact hLift
  intro result hResult
  have hInput : ([9]++tail)=(9::tail) := rfl
  have hStart : result∈prefixPreimagesWithPorts (9::tail) [] 1 0 1 1 0 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 1 0 1 1 0)
      hInput) hResult
  exact prefix_cons_cover_of_edges 9 tail []
    1 0 1 1 0 [(14,0,1)]
    (fun row => row∈stemRows_003 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0556
    hChildren result hStart

def stemRows_004 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_004
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 0 0 0 7
      (stemRows_004 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 0 0 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 0 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 0 0 0 0 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0306 result hStart

def stemRows_005 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_001 outputs).map (prependEndpoint 4))

theorem stemCover_005
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 0 0 1 8
      (stemRows_005 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
        PrefixTransitionCover ([9]++tail) [] 0 0
          (fun row => row∈stemRows_005 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    · intro row hRow
      have hChild : row∈(stemRows_001 outputs) := stemCover_001 tail outputs hTail row hRow
      have hLift : prependEndpoint 4 row∈(stemRows_001 outputs).map (prependEndpoint 4) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 4 row∈((stemRows_001 outputs).map (prependEndpoint 4))
      exact hLift
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 0 0 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 0 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 17 ([9]++tail) []
    0 0 0 1 8 [(4,1,1)]
    (fun row => row∈stemRows_005 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0307
    hChildren result hStart

def stemRows_006 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_006
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 0 1 0 7
      (stemRows_006 outputs) := by
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 0 1 0 7 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 0 7)
      hInput) hResult
  exact empty_plain_node_coverage 17 ([9]++tail) [] 0 0 1 0 7
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0308 result hStart

def stemRows_007 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_001 outputs).map (prependEndpoint 9)) ++ ((stemRows_003 outputs).map (prependEndpoint 14))

theorem stemCover_007
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([17,9]++tail) [] 0 0 1 1 8
      (stemRows_007 outputs) := by
  have hChildren :
      ∀ edge : PrefixTransition, edge∈[(9,1,1),(14,1,1)] →
        PrefixTransitionCover ([9]++tail) [] 0 0
          (fun row => row∈stemRows_007 outputs) edge := by
    intro edge hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro row hRow
      have hChild : row∈(stemRows_001 outputs) := stemCover_001 tail outputs hTail row hRow
      have hLift : prependEndpoint 9 row∈(stemRows_001 outputs).map (prependEndpoint 9) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 9 row∈((stemRows_001 outputs).map (prependEndpoint 9)) ++ ((stemRows_003 outputs).map (prependEndpoint 14))
      exact List.mem_append.mpr (Or.inl hLift)
    · intro row hRow
      have hChild : row∈(stemRows_003 outputs) := stemCover_003 tail outputs hTail row hRow
      have hLift : prependEndpoint 14 row∈(stemRows_003 outputs).map (prependEndpoint 14) :=
        List.mem_map.mpr ⟨row,hChild,rfl⟩
      change prependEndpoint 14 row∈((stemRows_001 outputs).map (prependEndpoint 9)) ++ ((stemRows_003 outputs).map (prependEndpoint 14))
      exact List.mem_append.mpr (Or.inr (hLift))
  intro result hResult
  have hInput : ([17,9]++tail)=(17::([9]++tail)) := rfl
  have hStart : result∈prefixPreimagesWithPorts (17::([9]++tail)) [] 0 0 1 1 8 :=
    Eq.mp (congrArg
      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] 0 0 1 1 8)
      hInput) hResult
  exact prefix_cons_cover_of_edges 17 ([9]++tail) []
    0 0 1 1 8 [(9,1,1),(14,1,1)]
    (fun row => row∈stemRows_007 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0309
    hChildren result hStart

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.stemCover_007
