import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail03

/-! Arbitrary-suffix coverage for the fixed leading eight cells [12,13,11,13,12,4,13,6].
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
namespace ClosingSavedEndpointRestrictionFamily05

def familyTailStates : List TailPortState := [(0,0,0,0,3),(0,0,0,1,4),(0,0,1,0,3),(0,0,1,1,4),(0,1,0,0,2),(0,1,0,1,3),(0,1,1,0,2),(0,1,1,1,3),(1,0,0,0,3),(1,0,0,1,4),(1,0,1,0,3),(1,0,1,1,4),(1,1,0,0,2),(1,1,0,1,3),(1,1,1,0,2),(1,1,1,1,3)]

def stemRows_000 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,0,1,0,3)).map (prependEndpoint 1)) ++ ((outputs (0,0,1,1,4)).map (prependEndpoint 1))

theorem stemCover_000
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 0 0 3
      (stemRows_000 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    0 0 0 0 3 [(1,1,0),(1,1,1)]
    (fun row => row∈stemRows_000 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0437
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (0,0,1,0,3)) := hTail (0,0,1,0,3) (by decide) row hRow
    have hLift : prependEndpoint 1 row∈(outputs (0,0,1,0,3)).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((outputs (0,0,1,0,3)).map (prependEndpoint 1)) ++ ((outputs (0,0,1,1,4)).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (0,0,1,1,4)) := hTail (0,0,1,1,4) (by decide) row hRow
    have hLift : prependEndpoint 1 row∈(outputs (0,0,1,1,4)).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((outputs (0,0,1,0,3)).map (prependEndpoint 1)) ++ ((outputs (0,0,1,1,4)).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_001 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,0,0,2)).map (prependEndpoint 6)) ++ ((outputs (0,1,0,1,3)).map (prependEndpoint 6))

theorem stemCover_001
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 0 1 4
      (stemRows_001 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    0 0 0 1 4 [(6,0,0),(6,0,1)]
    (fun row => row∈stemRows_001 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0441
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (0,1,0,0,2)) := hTail (0,1,0,0,2) (by decide) row hRow
    have hLift : prependEndpoint 6 row∈(outputs (0,1,0,0,2)).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((outputs (0,1,0,0,2)).map (prependEndpoint 6)) ++ ((outputs (0,1,0,1,3)).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (0,1,0,1,3)) := hTail (0,1,0,1,3) (by decide) row hRow
    have hLift : prependEndpoint 6 row∈(outputs (0,1,0,1,3)).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((outputs (0,1,0,0,2)).map (prependEndpoint 6)) ++ ((outputs (0,1,0,1,3)).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_002 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,0,1,0,3)).map (prependEndpoint 11)) ++ ((outputs (1,0,1,1,4)).map (prependEndpoint 11))

theorem stemCover_002
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 1 0 3
      (stemRows_002 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    0 0 1 0 3 [(11,1,0),(11,1,1)]
    (fun row => row∈stemRows_002 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0444
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (1,0,1,0,3)) := hTail (1,0,1,0,3) (by decide) row hRow
    have hLift : prependEndpoint 11 row∈(outputs (1,0,1,0,3)).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((outputs (1,0,1,0,3)).map (prependEndpoint 11)) ++ ((outputs (1,0,1,1,4)).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,0,1,1,4)) := hTail (1,0,1,1,4) (by decide) row hRow
    have hLift : prependEndpoint 11 row∈(outputs (1,0,1,1,4)).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((outputs (1,0,1,0,3)).map (prependEndpoint 11)) ++ ((outputs (1,0,1,1,4)).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_003 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,1,0,0,2)).map (prependEndpoint 16)) ++ ((outputs (1,1,0,1,3)).map (prependEndpoint 16))

theorem stemCover_003
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 1 1 4
      (stemRows_003 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    0 0 1 1 4 [(16,0,0),(16,0,1)]
    (fun row => row∈stemRows_003 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0447
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (1,1,0,0,2)) := hTail (1,1,0,0,2) (by decide) row hRow
    have hLift : prependEndpoint 16 row∈(outputs (1,1,0,0,2)).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((outputs (1,1,0,0,2)).map (prependEndpoint 16)) ++ ((outputs (1,1,0,1,3)).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,1,0,1,3)) := hTail (1,1,0,1,3) (by decide) row hRow
    have hLift : prependEndpoint 16 row∈(outputs (1,1,0,1,3)).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((outputs (1,1,0,0,2)).map (prependEndpoint 16)) ++ ((outputs (1,1,0,1,3)).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_004 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,0,0,0,3)).map (prependEndpoint 1)) ++ ((outputs (0,0,0,1,4)).map (prependEndpoint 1))

theorem stemCover_004
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 0 0 3
      (stemRows_004 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 0 0 0 3 [(1,0,0),(1,0,1)]
    (fun row => row∈stemRows_004 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0464
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (0,0,0,0,3)) := hTail (0,0,0,0,3) (by decide) row hRow
    have hLift : prependEndpoint 1 row∈(outputs (0,0,0,0,3)).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((outputs (0,0,0,0,3)).map (prependEndpoint 1)) ++ ((outputs (0,0,0,1,4)).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (0,0,0,1,4)) := hTail (0,0,0,1,4) (by decide) row hRow
    have hLift : prependEndpoint 1 row∈(outputs (0,0,0,1,4)).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((outputs (0,0,0,0,3)).map (prependEndpoint 1)) ++ ((outputs (0,0,0,1,4)).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_005 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,1,0,2)).map (prependEndpoint 5)) ++ ((outputs (0,1,1,1,3)).map (prependEndpoint 5))

theorem stemCover_005
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 0 1 4
      (stemRows_005 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 0 0 1 4 [(5,1,0),(5,1,1)]
    (fun row => row∈stemRows_005 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0468
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (0,1,1,0,2)) := hTail (0,1,1,0,2) (by decide) row hRow
    have hLift : prependEndpoint 5 row∈(outputs (0,1,1,0,2)).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((outputs (0,1,1,0,2)).map (prependEndpoint 5)) ++ ((outputs (0,1,1,1,3)).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (0,1,1,1,3)) := hTail (0,1,1,1,3) (by decide) row hRow
    have hLift : prependEndpoint 5 row∈(outputs (0,1,1,1,3)).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((outputs (0,1,1,0,2)).map (prependEndpoint 5)) ++ ((outputs (0,1,1,1,3)).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_006 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,0,0,0,3)).map (prependEndpoint 11)) ++ ((outputs (1,0,0,1,4)).map (prependEndpoint 11))

theorem stemCover_006
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 1 0 3
      (stemRows_006 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 0 1 0 3 [(11,0,0),(11,0,1)]
    (fun row => row∈stemRows_006 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0472
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (1,0,0,0,3)) := hTail (1,0,0,0,3) (by decide) row hRow
    have hLift : prependEndpoint 11 row∈(outputs (1,0,0,0,3)).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((outputs (1,0,0,0,3)).map (prependEndpoint 11)) ++ ((outputs (1,0,0,1,4)).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,0,0,1,4)) := hTail (1,0,0,1,4) (by decide) row hRow
    have hLift : prependEndpoint 11 row∈(outputs (1,0,0,1,4)).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((outputs (1,0,0,0,3)).map (prependEndpoint 11)) ++ ((outputs (1,0,0,1,4)).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_007 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,1,1,0,2)).map (prependEndpoint 15)) ++ ((outputs (1,1,1,1,3)).map (prependEndpoint 15))

theorem stemCover_007
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 1 1 4
      (stemRows_007 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 0 1 1 4 [(15,1,0),(15,1,1)]
    (fun row => row∈stemRows_007 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0476
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (1,1,1,0,2)) := hTail (1,1,1,0,2) (by decide) row hRow
    have hLift : prependEndpoint 15 row∈(outputs (1,1,1,0,2)).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((outputs (1,1,1,0,2)).map (prependEndpoint 15)) ++ ((outputs (1,1,1,1,3)).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,1,1,1,3)) := hTail (1,1,1,1,3) (by decide) row hRow
    have hLift : prependEndpoint 15 row∈(outputs (1,1,1,1,3)).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((outputs (1,1,1,0,2)).map (prependEndpoint 15)) ++ ((outputs (1,1,1,1,3)).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_008 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 1)) ++ ((stemRows_003 outputs).map (prependEndpoint 1))

theorem stemCover_008
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,6]++tail) [] 0 1 0 0 9
      (stemRows_008 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([6]++tail) []
    0 1 0 0 9 [(1,1,0),(1,1,1)]
    (fun row => row∈stemRows_008 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0205
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_002 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_002 outputs).map (prependEndpoint 1)) ++ ((stemRows_003 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_003 outputs) := stemCover_003 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_003 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_002 outputs).map (prependEndpoint 1)) ++ ((stemRows_003 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_009 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 11)) ++ ((stemRows_007 outputs).map (prependEndpoint 11))

theorem stemCover_009
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,6]++tail) [] 0 1 1 0 9
      (stemRows_009 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([6]++tail) []
    0 1 1 0 9 [(11,1,0),(11,1,1)]
    (fun row => row∈stemRows_009 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0212
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_006 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_006 outputs).map (prependEndpoint 11)) ++ ((stemRows_007 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_007 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_006 outputs).map (prependEndpoint 11)) ++ ((stemRows_007 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_010 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 1)) ++ ((stemRows_001 outputs).map (prependEndpoint 1))

theorem stemCover_010
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,6]++tail) [] 1 1 0 0 9
      (stemRows_010 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([6]++tail) []
    1 1 0 0 9 [(1,0,0),(1,0,1)]
    (fun row => row∈stemRows_010 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0225
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_000 outputs) := stemCover_000 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_000 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_000 outputs).map (prependEndpoint 1)) ++ ((stemRows_001 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_001 outputs) := stemCover_001 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_001 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_000 outputs).map (prependEndpoint 1)) ++ ((stemRows_001 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_011 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 11)) ++ ((stemRows_005 outputs).map (prependEndpoint 11))

theorem stemCover_011
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,6]++tail) [] 1 1 1 0 9
      (stemRows_011 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([6]++tail) []
    1 1 1 0 9 [(11,0,0),(11,0,1)]
    (fun row => row∈stemRows_011 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0229
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_004 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_004 outputs).map (prependEndpoint 11)) ++ ((stemRows_005 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_005 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_004 outputs).map (prependEndpoint 11)) ++ ((stemRows_005 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_012 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_012
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 0 0 0 5
      (stemRows_012 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 0 0 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0391

def stemRows_013 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_013
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 0 0 1 6
      (stemRows_013 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 0 0 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0393

def stemRows_014 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_014
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 0 1 0 5
      (stemRows_014 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 0 0 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0395

def stemRows_015 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_015
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 0 1 1 6
      (stemRows_015 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 0 0 1 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0397

def stemRows_016 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_009 outputs).map (prependEndpoint 4))

theorem stemCover_016
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 1 0 0 4
      (stemRows_016 outputs) := by
  apply prefix_cons_cover_of_edges 4 ([13,6]++tail) []
    0 1 0 0 4 [(4,1,0)]
    (fun row => row∈stemRows_016 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0399
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_009 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_009 outputs).map (prependEndpoint 4))
    exact hLift

def stemRows_017 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_017
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 1 0 1 5
      (stemRows_017 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 0 1 0 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0401

def stemRows_018 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_009 outputs).map (prependEndpoint 9)) ++ ((stemRows_011 outputs).map (prependEndpoint 14))

theorem stemCover_018
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 1 1 0 4
      (stemRows_018 outputs) := by
  apply prefix_cons_cover_of_edges 4 ([13,6]++tail) []
    0 1 1 0 4 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_018 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0402
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_009 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_009 outputs).map (prependEndpoint 9)) ++ ((stemRows_011 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_011 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_009 outputs).map (prependEndpoint 9)) ++ ((stemRows_011 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_019 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_019
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 0 1 1 1 5
      (stemRows_019 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 0 1 1 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0403

def stemRows_020 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_020
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 0 0 0 5
      (stemRows_020 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 1 0 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0405

def stemRows_021 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_021
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 0 0 1 6
      (stemRows_021 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 1 0 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0407

def stemRows_022 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_022
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 0 1 0 5
      (stemRows_022 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 1 0 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0409

def stemRows_023 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_023
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 0 1 1 6
      (stemRows_023 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 1 0 1 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0411

def stemRows_024 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 4)) ++ ((stemRows_010 outputs).map (prependEndpoint 9))

theorem stemCover_024
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 1 0 0 4
      (stemRows_024 outputs) := by
  apply prefix_cons_cover_of_edges 4 ([13,6]++tail) []
    1 1 0 0 4 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_024 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0413
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_008 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_008 outputs).map (prependEndpoint 4)) ++ ((stemRows_010 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_010 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_008 outputs).map (prependEndpoint 4)) ++ ((stemRows_010 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_025 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_025
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 1 0 1 5
      (stemRows_025 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 1 1 0 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0415

def stemRows_026 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 14))

theorem stemCover_026
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 1 1 0 4
      (stemRows_026 outputs) := by
  apply prefix_cons_cover_of_edges 4 ([13,6]++tail) []
    1 1 1 0 4 [(14,0,0)]
    (fun row => row∈stemRows_026 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0417
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_010 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_010 outputs).map (prependEndpoint 14))
    exact hLift

def stemRows_027 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_027
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([4,13,6]++tail) [] 1 1 1 1 5
      (stemRows_027 outputs) := by
  exact empty_plain_node_coverage 4 ([13,6]++tail) [] 1 1 1 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0419

def stemRows_028 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 2)) ++ ((stemRows_015 outputs).map (prependEndpoint 2))

theorem stemCover_028
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 0 0 0 7
      (stemRows_028 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 0 0 0 7 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_028 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0130
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_014 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_014 outputs).map (prependEndpoint 2)) ++ ((stemRows_015 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_015 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_014 outputs).map (prependEndpoint 2)) ++ ((stemRows_015 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_029 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 7)) ++ ((stemRows_017 outputs).map (prependEndpoint 7))

theorem stemCover_029
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 0 0 1 8
      (stemRows_029 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 0 0 1 8 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_029 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0134
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_016 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_016 outputs).map (prependEndpoint 7)) ++ ((stemRows_017 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_017 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_016 outputs).map (prependEndpoint 7)) ++ ((stemRows_017 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_030 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 12)) ++ ((stemRows_023 outputs).map (prependEndpoint 12))

theorem stemCover_030
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 0 1 0 7
      (stemRows_030 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 0 1 0 7 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_030 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0137
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_022 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_022 outputs).map (prependEndpoint 12)) ++ ((stemRows_023 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_023 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_022 outputs).map (prependEndpoint 12)) ++ ((stemRows_023 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_031 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 17)) ++ ((stemRows_025 outputs).map (prependEndpoint 17))

theorem stemCover_031
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 0 1 1 8
      (stemRows_031 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 0 1 1 8 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_031 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0142
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_024 outputs) := stemCover_024 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_024 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_024 outputs).map (prependEndpoint 17)) ++ ((stemRows_025 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_025 outputs) := stemCover_025 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_025 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_024 outputs).map (prependEndpoint 17)) ++ ((stemRows_025 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_032 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 2)) ++ ((stemRows_015 outputs).map (prependEndpoint 2))

theorem stemCover_032
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 1 0 0 6
      (stemRows_032 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 1 0 0 6 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_032 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0145
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_014 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_014 outputs).map (prependEndpoint 2)) ++ ((stemRows_015 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_015 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_014 outputs).map (prependEndpoint 2)) ++ ((stemRows_015 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_033 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 7)) ++ ((stemRows_017 outputs).map (prependEndpoint 7))

theorem stemCover_033
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 1 0 1 7
      (stemRows_033 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 1 0 1 7 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_033 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0150
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_016 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_016 outputs).map (prependEndpoint 7)) ++ ((stemRows_017 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_017 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_016 outputs).map (prependEndpoint 7)) ++ ((stemRows_017 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_034 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 12)) ++ ((stemRows_023 outputs).map (prependEndpoint 12))

theorem stemCover_034
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 1 1 0 6
      (stemRows_034 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 1 1 0 6 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_034 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0154
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_022 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_022 outputs).map (prependEndpoint 12)) ++ ((stemRows_023 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_023 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_022 outputs).map (prependEndpoint 12)) ++ ((stemRows_023 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_035 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 17)) ++ ((stemRows_025 outputs).map (prependEndpoint 17))

theorem stemCover_035
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 0 1 1 1 7
      (stemRows_035 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    0 1 1 1 7 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_035 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0158
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_024 outputs) := stemCover_024 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_024 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_024 outputs).map (prependEndpoint 17)) ++ ((stemRows_025 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_025 outputs) := stemCover_025 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_025 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_024 outputs).map (prependEndpoint 17)) ++ ((stemRows_025 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_036 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 2)) ++ ((stemRows_013 outputs).map (prependEndpoint 2))

theorem stemCover_036
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 0 0 0 7
      (stemRows_036 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 0 0 0 7 [(2,0,0),(2,0,1)]
    (fun row => row∈stemRows_036 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0161
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_012 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_012 outputs).map (prependEndpoint 2)) ++ ((stemRows_013 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_013 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_012 outputs).map (prependEndpoint 2)) ++ ((stemRows_013 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_037 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 6)) ++ ((stemRows_019 outputs).map (prependEndpoint 6))

theorem stemCover_037
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 0 0 1 8
      (stemRows_037 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 0 0 1 8 [(6,1,0),(6,1,1)]
    (fun row => row∈stemRows_037 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0165
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_018 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_018 outputs).map (prependEndpoint 6)) ++ ((stemRows_019 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_019 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_018 outputs).map (prependEndpoint 6)) ++ ((stemRows_019 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_038 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 12)) ++ ((stemRows_021 outputs).map (prependEndpoint 12))

theorem stemCover_038
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 0 1 0 7
      (stemRows_038 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 0 1 0 7 [(12,0,0),(12,0,1)]
    (fun row => row∈stemRows_038 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0169
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_020 outputs) := stemCover_020 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_020 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_020 outputs).map (prependEndpoint 12)) ++ ((stemRows_021 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_021 outputs) := stemCover_021 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_021 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_020 outputs).map (prependEndpoint 12)) ++ ((stemRows_021 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_039 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 16)) ++ ((stemRows_027 outputs).map (prependEndpoint 16))

theorem stemCover_039
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 0 1 1 8
      (stemRows_039 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 0 1 1 8 [(16,1,0),(16,1,1)]
    (fun row => row∈stemRows_039 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0174
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_026 outputs) := stemCover_026 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_026 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_026 outputs).map (prependEndpoint 16)) ++ ((stemRows_027 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_027 outputs) := stemCover_027 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_027 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_026 outputs).map (prependEndpoint 16)) ++ ((stemRows_027 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_040 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 2)) ++ ((stemRows_013 outputs).map (prependEndpoint 2))

theorem stemCover_040
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 1 0 0 6
      (stemRows_040 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 1 0 0 6 [(2,0,0),(2,0,1)]
    (fun row => row∈stemRows_040 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0177
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_012 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_012 outputs).map (prependEndpoint 2)) ++ ((stemRows_013 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_013 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_012 outputs).map (prependEndpoint 2)) ++ ((stemRows_013 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_041 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 6)) ++ ((stemRows_019 outputs).map (prependEndpoint 6))

theorem stemCover_041
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 1 0 1 7
      (stemRows_041 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 1 0 1 7 [(6,1,0),(6,1,1)]
    (fun row => row∈stemRows_041 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0181
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_018 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_018 outputs).map (prependEndpoint 6)) ++ ((stemRows_019 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_019 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_018 outputs).map (prependEndpoint 6)) ++ ((stemRows_019 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_042 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 12)) ++ ((stemRows_021 outputs).map (prependEndpoint 12))

theorem stemCover_042
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 1 1 0 6
      (stemRows_042 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 1 1 0 6 [(12,0,0),(12,0,1)]
    (fun row => row∈stemRows_042 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0184
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_020 outputs) := stemCover_020 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_020 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_020 outputs).map (prependEndpoint 12)) ++ ((stemRows_021 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_021 outputs) := stemCover_021 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_021 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_020 outputs).map (prependEndpoint 12)) ++ ((stemRows_021 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_043 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 16)) ++ ((stemRows_027 outputs).map (prependEndpoint 16))

theorem stemCover_043
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,4,13,6]++tail) [] 1 1 1 1 7
      (stemRows_043 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([4,13,6]++tail) []
    1 1 1 1 7 [(16,1,0),(16,1,1)]
    (fun row => row∈stemRows_043 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0189
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_026 outputs) := stemCover_026 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_026 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_026 outputs).map (prependEndpoint 16)) ++ ((stemRows_027 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_027 outputs) := stemCover_027 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_027 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_026 outputs).map (prependEndpoint 16)) ++ ((stemRows_027 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_044 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 3)) ++ ((stemRows_031 outputs).map (prependEndpoint 3))

theorem stemCover_044
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 0 0 0 6
      (stemRows_044 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 0 0 0 6 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_044 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0193
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_030 outputs) := stemCover_030 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_030 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_030 outputs).map (prependEndpoint 3)) ++ ((stemRows_031 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_031 outputs) := stemCover_031 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_031 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_030 outputs).map (prependEndpoint 3)) ++ ((stemRows_031 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_045 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 8)) ++ ((stemRows_033 outputs).map (prependEndpoint 8))

theorem stemCover_045
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 0 0 1 7
      (stemRows_045 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 0 0 1 7 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_045 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0196
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_032 outputs) := stemCover_032 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_032 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_032 outputs).map (prependEndpoint 8)) ++ ((stemRows_033 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_033 outputs) := stemCover_033 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_033 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_032 outputs).map (prependEndpoint 8)) ++ ((stemRows_033 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_046 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))

theorem stemCover_046
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 0 1 0 6
      (stemRows_046 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 0 1 0 6 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_046 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0199
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_038 outputs) := stemCover_038 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_038 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_039 outputs) := stemCover_039 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_039 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_047 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 18)) ++ ((stemRows_041 outputs).map (prependEndpoint 18))

theorem stemCover_047
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 0 1 1 7
      (stemRows_047 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 0 1 1 7 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_047 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0201
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_040 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_040 outputs).map (prependEndpoint 18)) ++ ((stemRows_041 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_041 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_040 outputs).map (prependEndpoint 18)) ++ ((stemRows_041 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_048 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 3)) ++ ((stemRows_031 outputs).map (prependEndpoint 3))

theorem stemCover_048
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 1 0 0 5
      (stemRows_048 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 1 0 0 5 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_048 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0204
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_030 outputs) := stemCover_030 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_030 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_030 outputs).map (prependEndpoint 3)) ++ ((stemRows_031 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_031 outputs) := stemCover_031 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_031 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_030 outputs).map (prependEndpoint 3)) ++ ((stemRows_031 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_049 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 8)) ++ ((stemRows_033 outputs).map (prependEndpoint 8))

theorem stemCover_049
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 1 0 1 6
      (stemRows_049 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 1 0 1 6 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_049 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0208
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_032 outputs) := stemCover_032 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_032 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_032 outputs).map (prependEndpoint 8)) ++ ((stemRows_033 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_033 outputs) := stemCover_033 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_033 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_032 outputs).map (prependEndpoint 8)) ++ ((stemRows_033 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_050 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))

theorem stemCover_050
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 1 1 0 5
      (stemRows_050 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 1 1 0 5 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_050 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0210
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_038 outputs) := stemCover_038 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_038 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_039 outputs) := stemCover_039 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_039 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_051 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 18)) ++ ((stemRows_041 outputs).map (prependEndpoint 18))

theorem stemCover_051
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 0 1 1 1 6
      (stemRows_051 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    0 1 1 1 6 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_051 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0214
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_040 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_040 outputs).map (prependEndpoint 18)) ++ ((stemRows_041 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_041 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_040 outputs).map (prependEndpoint 18)) ++ ((stemRows_041 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_052 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 3)) ++ ((stemRows_029 outputs).map (prependEndpoint 3))

theorem stemCover_052
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 0 0 0 6
      (stemRows_052 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 0 0 0 6 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_052 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0217
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_028 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_028 outputs).map (prependEndpoint 3)) ++ ((stemRows_029 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_029 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_028 outputs).map (prependEndpoint 3)) ++ ((stemRows_029 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_053 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 7)) ++ ((stemRows_035 outputs).map (prependEndpoint 7))

theorem stemCover_053
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 0 0 1 7
      (stemRows_053 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 0 0 1 7 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_053 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0219
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_034 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_034 outputs).map (prependEndpoint 7)) ++ ((stemRows_035 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_035 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_034 outputs).map (prependEndpoint 7)) ++ ((stemRows_035 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_054 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 13)) ++ ((stemRows_037 outputs).map (prependEndpoint 13))

theorem stemCover_054
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 0 1 0 6
      (stemRows_054 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 0 1 0 6 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_054 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0221
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_036 outputs) := stemCover_036 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_036 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_036 outputs).map (prependEndpoint 13)) ++ ((stemRows_037 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_037 outputs) := stemCover_037 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_037 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_036 outputs).map (prependEndpoint 13)) ++ ((stemRows_037 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_055 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 17)) ++ ((stemRows_043 outputs).map (prependEndpoint 17))

theorem stemCover_055
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 0 1 1 7
      (stemRows_055 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 0 1 1 7 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_055 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0223
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_042 outputs) := stemCover_042 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_042 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_042 outputs).map (prependEndpoint 17)) ++ ((stemRows_043 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_043 outputs) := stemCover_043 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_043 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_042 outputs).map (prependEndpoint 17)) ++ ((stemRows_043 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_056 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 3)) ++ ((stemRows_029 outputs).map (prependEndpoint 3))

theorem stemCover_056
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 1 0 0 5
      (stemRows_056 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 1 0 0 5 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_056 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0224
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_028 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_028 outputs).map (prependEndpoint 3)) ++ ((stemRows_029 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_029 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_028 outputs).map (prependEndpoint 3)) ++ ((stemRows_029 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_057 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 7)) ++ ((stemRows_035 outputs).map (prependEndpoint 7))

theorem stemCover_057
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 1 0 1 6
      (stemRows_057 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 1 0 1 6 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_057 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0226
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_034 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_034 outputs).map (prependEndpoint 7)) ++ ((stemRows_035 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_035 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_034 outputs).map (prependEndpoint 7)) ++ ((stemRows_035 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_058 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 13)) ++ ((stemRows_037 outputs).map (prependEndpoint 13))

theorem stemCover_058
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 1 1 0 5
      (stemRows_058 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 1 1 0 5 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_058 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0228
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_036 outputs) := stemCover_036 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_036 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_036 outputs).map (prependEndpoint 13)) ++ ((stemRows_037 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_037 outputs) := stemCover_037 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_037 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_036 outputs).map (prependEndpoint 13)) ++ ((stemRows_037 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_059 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 17)) ++ ((stemRows_043 outputs).map (prependEndpoint 17))

theorem stemCover_059
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,12,4,13,6]++tail) [] 1 1 1 1 6
      (stemRows_059 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([12,4,13,6]++tail) []
    1 1 1 1 6 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_059 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0231
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_042 outputs) := stemCover_042 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_042 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_042 outputs).map (prependEndpoint 17)) ++ ((stemRows_043 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_043 outputs) := stemCover_043 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_043 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_042 outputs).map (prependEndpoint 17)) ++ ((stemRows_043 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_060 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_052 outputs).map (prependEndpoint 13)) ++ ((stemRows_053 outputs).map (prependEndpoint 13))

theorem stemCover_060
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 0 0 1 0 5
      (stemRows_060 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    0 0 1 0 5 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_060 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0095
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

def stemRows_061 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_058 outputs).map (prependEndpoint 17)) ++ ((stemRows_059 outputs).map (prependEndpoint 17))

theorem stemCover_061
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 0 0 1 1 6
      (stemRows_061 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    0 0 1 1 6 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_061 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0098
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

def stemRows_062 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_044 outputs).map (prependEndpoint 3)) ++ ((stemRows_045 outputs).map (prependEndpoint 3))

theorem stemCover_062
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 0 1 0 0 4
      (stemRows_062 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    0 1 0 0 4 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_062 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0100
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

def stemRows_063 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_050 outputs).map (prependEndpoint 7)) ++ ((stemRows_051 outputs).map (prependEndpoint 7))

theorem stemCover_063
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 0 1 0 1 5
      (stemRows_063 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    0 1 0 1 5 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_063 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0103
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

def stemRows_064 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_054 outputs).map (prependEndpoint 12)) ++ ((stemRows_055 outputs).map (prependEndpoint 12))

theorem stemCover_064
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 1 0 1 0 5
      (stemRows_064 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    1 0 1 0 5 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_064 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0115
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

def stemRows_065 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_056 outputs).map (prependEndpoint 17)) ++ ((stemRows_057 outputs).map (prependEndpoint 17))

theorem stemCover_065
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 1 0 1 1 6
      (stemRows_065 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    1 0 1 1 6 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_065 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0118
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

def stemRows_066 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_046 outputs).map (prependEndpoint 2)) ++ ((stemRows_047 outputs).map (prependEndpoint 2))

theorem stemCover_066
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 1 1 0 0 4
      (stemRows_066 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    1 1 0 0 4 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_066 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0120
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

def stemRows_067 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_048 outputs).map (prependEndpoint 7)) ++ ((stemRows_049 outputs).map (prependEndpoint 7))

theorem stemCover_067
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,13,12,4,13,6]++tail) [] 1 1 0 1 5
      (stemRows_067 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([13,12,4,13,6]++tail) []
    1 1 0 1 5 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_067 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0123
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

def stemRows_068 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_060 outputs).map (prependEndpoint 2)) ++ ((stemRows_061 outputs).map (prependEndpoint 2))

theorem stemCover_068
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,11,13,12,4,13,6]++tail) [] 0 0 0 0 8
      (stemRows_068 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([11,13,12,4,13,6]++tail) []
    0 0 0 0 8 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_068 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0194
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

def stemRows_069 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_062 outputs).map (prependEndpoint 7)) ++ ((stemRows_063 outputs).map (prependEndpoint 7))

theorem stemCover_069
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,11,13,12,4,13,6]++tail) [] 0 0 0 1 9
      (stemRows_069 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([11,13,12,4,13,6]++tail) []
    0 0 0 1 9 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_069 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0197
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_062 outputs) := stemCover_062 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_062 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_062 outputs).map (prependEndpoint 7)) ++ ((stemRows_063 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_063 outputs) := stemCover_063 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_063 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_062 outputs).map (prependEndpoint 7)) ++ ((stemRows_063 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_070 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_064 outputs).map (prependEndpoint 12)) ++ ((stemRows_065 outputs).map (prependEndpoint 12))

theorem stemCover_070
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,11,13,12,4,13,6]++tail) [] 0 1 1 0 7
      (stemRows_070 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([11,13,12,4,13,6]++tail) []
    0 1 1 0 7 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_070 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0211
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

def stemRows_071 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_066 outputs).map (prependEndpoint 17)) ++ ((stemRows_067 outputs).map (prependEndpoint 17))

theorem stemCover_071
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,11,13,12,4,13,6]++tail) [] 0 1 1 1 8
      (stemRows_071 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([11,13,12,4,13,6]++tail) []
    0 1 1 1 8 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_071 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0215
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_066 outputs) := stemCover_066 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_066 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_066 outputs).map (prependEndpoint 17)) ++ ((stemRows_067 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_067 outputs) := stemCover_067 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_067 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_066 outputs).map (prependEndpoint 17)) ++ ((stemRows_067 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_072 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_068 outputs).map (prependEndpoint 4)) ++ ((stemRows_069 outputs).map (prependEndpoint 4))

theorem stemCover_072
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,13,11,13,12,4,13,6]++tail) [] 0 1 0 0 3
      (stemRows_072 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([13,11,13,12,4,13,6]++tail) []
    0 1 0 0 3 [(4,0,0),(4,0,1)]
    (fun row => row∈stemRows_072 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1273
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

def stemRows_073 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_070 outputs).map (prependEndpoint 8)) ++ ((stemRows_071 outputs).map (prependEndpoint 8))

theorem stemCover_073
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,13,11,13,12,4,13,6]++tail) [] 0 1 0 1 4
      (stemRows_073 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([13,11,13,12,4,13,6]++tail) []
    0 1 0 1 4 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_073 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1289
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

def case3417Word : List Nat := [12,13,11,13,12,4,13,6,10,6]
def case3417TerminalRows : List EndpointRow := [([4,2,13,3,7,4,11,11,7,9],1,0),([4,2,13,3,7,4,11,11,7,14],1,0),([4,2,13,3,7,4,11,15,17,14],0,0),([4,2,13,7,17,4,1,11,17,14],0,0),([4,2,13,7,17,4,1,16,7,9],1,0),([4,2,13,7,17,4,1,16,7,14],1,0),([4,2,13,7,17,9,1,1,18,4],0,0),([4,2,13,7,17,9,1,1,18,9],0,0),([4,2,13,7,17,9,1,6,8,4],1,0),([4,2,17,13,6,9,11,11,7,9],1,0),([4,2,17,13,6,9,11,11,7,14],1,0),([4,2,17,13,6,9,11,15,17,14],0,0),([4,2,17,13,6,14,11,1,8,4],1,0),([4,2,17,13,6,14,11,5,18,4],0,0),([4,2,17,13,6,14,11,5,18,9],0,0),([4,2,17,17,16,14,1,1,18,4],0,0),([4,2,17,17,16,14,1,1,18,9],0,0),([4,2,17,17,16,14,1,6,8,4],1,0)]

def case3417TailRows : TailPortState → List EndpointRow
  | (0,0,0,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0187
  | (0,0,0,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0188
  | (0,0,1,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0189
  | (0,0,1,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0190
  | (0,1,0,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0191
  | (0,1,0,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0192
  | (0,1,1,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0193
  | (0,1,1,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0194
  | (1,0,0,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0195
  | (1,0,0,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0196
  | (1,0,1,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0197
  | (1,0,1,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0198
  | (1,1,0,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0199
  | (1,1,0,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0200
  | (1,1,1,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0201
  | (1,1,1,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0202
  | _ => []

theorem case3417_tail_coverage :
    SavedTailCoverage [10,6] familyTailStates case3417TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0187
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0188
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0189
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0190
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0191
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0192
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0193
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0194
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0195
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0196
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0197
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0198
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0199
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0200
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0201
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0202

def case3417RawRows : List EndpointRow :=
  stemRows_072 case3417TailRows++stemRows_073 case3417TailRows

theorem case3417_saved_terminal_filter :
    case3417RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case3417TerminalRows := by
  decide

theorem case3417_terminal_cover :
    ClosingTerminalCover case3417Word [] case3417TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case3417Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case3417Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case3417Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case3417RawRows := by
    change row∈stemRows_072 case3417TailRows++stemRows_073 case3417TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [10,6] case3417TailRows case3417_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [10,6] case3417TailRows case3417_tail_coverage row hOne))
  have hKeep : row∈case3417RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case3417_saved_terminal_filter] at hKeep
  exact hKeep

theorem case3417_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case3417TerminalRows) :
    ClosingRowForcesSource row 1 := by
  simp only [case3417TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem case3417_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case3417Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  exact closing_ten_original_source_from_finite_rows Q B case3417Word n 1
    case3417TerminalRows hWhole (by decide) hTake
    case3417_terminal_cover case3417_terminal_rows_force_source

theorem case3417_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case3417Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case3417Word,0,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case3417Word n
    1 0 image case3417TerminalRows hWhole (by decide) hTake
    case3417_terminal_cover case3417_terminal_rows_force_source hOriginal (by decide)

def case11196Word : List Nat := [12,13,11,13,12,4,13,6,9,16]
def case11196TerminalRows : List EndpointRow := [([4,2,13,3,7,4,11,11,2,9],1,1),([4,2,13,3,7,4,11,11,2,14],1,1),([4,2,13,3,7,4,11,15,12,14],0,1),([4,2,13,7,17,4,1,11,12,14],0,1),([4,2,13,7,17,4,1,16,2,9],1,1),([4,2,13,7,17,4,1,16,2,14],1,1),([4,2,13,7,17,9,1,1,13,4],0,1),([4,2,13,7,17,9,1,1,13,9],0,1),([4,2,13,7,17,9,1,6,3,4],1,1),([4,2,17,13,6,9,11,11,2,9],1,1),([4,2,17,13,6,9,11,11,2,14],1,1),([4,2,17,13,6,9,11,15,12,14],0,1),([4,2,17,13,6,14,11,1,3,4],1,1),([4,2,17,13,6,14,11,5,13,4],0,1),([4,2,17,13,6,14,11,5,13,9],0,1),([4,2,17,17,16,14,1,1,13,4],0,1),([4,2,17,17,16,14,1,1,13,9],0,1),([4,2,17,17,16,14,1,6,3,4],1,1)]

def case11196TailRows : TailPortState → List EndpointRow
  | (0,0,0,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0289
  | (0,0,0,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0290
  | (0,0,1,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0291
  | (0,0,1,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0292
  | (0,1,0,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0293
  | (0,1,0,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0294
  | (0,1,1,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0295
  | (0,1,1,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0296
  | (1,0,0,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0297
  | (1,0,0,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0298
  | (1,0,1,0,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0299
  | (1,0,1,1,4) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0300
  | (1,1,0,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0301
  | (1,1,0,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0302
  | (1,1,1,0,2) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0303
  | (1,1,1,1,3) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0304
  | _ => []

theorem case11196_tail_coverage :
    SavedTailCoverage [9,16] familyTailStates case11196TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0289
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0290
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0291
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0292
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0293
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0294
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0295
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0296
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0297
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0298
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0299
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0300
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0301
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0302
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0303
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0304

def case11196RawRows : List EndpointRow :=
  stemRows_072 case11196TailRows++stemRows_073 case11196TailRows

theorem case11196_saved_terminal_filter :
    case11196RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case11196TerminalRows := by
  decide

theorem case11196_terminal_cover :
    ClosingTerminalCover case11196Word [] case11196TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case11196Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case11196Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case11196Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case11196RawRows := by
    change row∈stemRows_072 case11196TailRows++stemRows_073 case11196TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [9,16] case11196TailRows case11196_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [9,16] case11196TailRows case11196_tail_coverage row hOne))
  have hKeep : row∈case11196RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case11196_saved_terminal_filter] at hKeep
  exact hKeep

theorem case11196_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case11196TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case11196TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem case11196_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11196Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case11196Word n 0
    case11196TerminalRows hWhole (by decide) hTake
    case11196_terminal_cover case11196_terminal_rows_force_source

theorem case11196_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11196Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case11196Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case11196Word n
    0 1 image case11196TerminalRows hWhole (by decide) hTake
    case11196_terminal_cover case11196_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily05
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_007
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_015
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_023
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_031
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_039
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_047
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_055
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_057
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_058
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_059
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_060
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_061
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_062
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_063
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_064
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_065
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_066
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_067
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_068
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_069
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_070
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_071
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_072
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.stemCover_073
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case3417_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case3417_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case3417_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case3417_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case3417_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case3417_actual_original_forbidden_row
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case11196_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case11196_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case11196_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case11196_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case11196_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily05.case11196_actual_original_forbidden_row
