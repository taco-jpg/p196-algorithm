import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail03

/-! Arbitrary-suffix coverage for the fixed leading eight cells [12,12,10,15,16,10,2,10].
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
namespace ClosingSavedEndpointRestrictionFamily04

def familyTailStates : List TailPortState := [(0,0,0,0,0),(0,0,0,1,1),(1,0,0,0,0),(1,0,0,1,1),(1,0,1,0,0),(1,0,1,1,1)]

def stemRows_000 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,0,0,0,0)).map (prependEndpoint 0)) ++ ((outputs (0,0,0,1,1)).map (prependEndpoint 0))

theorem stemCover_000
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10]++tail) [] 0 1 0 0 9
      (stemRows_000 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([]++tail) []
    0 1 0 0 9 [(0,0,0),(0,0,1)]
    (fun row => row∈stemRows_000 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1228
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (0,0,0,0,0)) := hTail (0,0,0,0,0) (by decide) row hRow
    have hLift : prependEndpoint 0 row∈(outputs (0,0,0,0,0)).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((outputs (0,0,0,0,0)).map (prependEndpoint 0)) ++ ((outputs (0,0,0,1,1)).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (0,0,0,1,1)) := hTail (0,0,0,1,1) (by decide) row hRow
    have hLift : prependEndpoint 0 row∈(outputs (0,0,0,1,1)).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((outputs (0,0,0,0,0)).map (prependEndpoint 0)) ++ ((outputs (0,0,0,1,1)).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_001 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,0,0,0,0)).map (prependEndpoint 10)) ++ ((outputs (1,0,0,1,1)).map (prependEndpoint 10))

theorem stemCover_001
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10]++tail) [] 0 1 1 0 9
      (stemRows_001 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([]++tail) []
    0 1 1 0 9 [(10,0,0),(10,0,1)]
    (fun row => row∈stemRows_001 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1236
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (1,0,0,0,0)) := hTail (1,0,0,0,0) (by decide) row hRow
    have hLift : prependEndpoint 10 row∈(outputs (1,0,0,0,0)).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((outputs (1,0,0,0,0)).map (prependEndpoint 10)) ++ ((outputs (1,0,0,1,1)).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,0,0,1,1)) := hTail (1,0,0,1,1) (by decide) row hRow
    have hLift : prependEndpoint 10 row∈(outputs (1,0,0,1,1)).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((outputs (1,0,0,0,0)).map (prependEndpoint 10)) ++ ((outputs (1,0,0,1,1)).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_002 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_002
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10]++tail) [] 1 1 0 0 9
      (stemRows_002 outputs) := by
  exact empty_plain_node_coverage 10 ([]++tail) [] 1 1 0 0 9 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1219

def stemRows_003 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,0,1,0,0)).map (prependEndpoint 9)) ++ ((outputs (1,0,1,1,1)).map (prependEndpoint 9))

theorem stemCover_003
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10]++tail) [] 1 1 1 0 9
      (stemRows_003 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([]++tail) []
    1 1 1 0 9 [(9,1,0),(9,1,1)]
    (fun row => row∈stemRows_003 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1256
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (1,0,1,0,0)) := hTail (1,0,1,0,0) (by decide) row hRow
    have hLift : prependEndpoint 9 row∈(outputs (1,0,1,0,0)).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((outputs (1,0,1,0,0)).map (prependEndpoint 9)) ++ ((outputs (1,0,1,1,1)).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,0,1,1,1)) := hTail (1,0,1,1,1) (by decide) row hRow
    have hLift : prependEndpoint 9 row∈(outputs (1,0,1,1,1)).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((outputs (1,0,1,0,0)).map (prependEndpoint 9)) ++ ((outputs (1,0,1,1,1)).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_004 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_004
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 0 0 0 3
      (stemRows_004 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 0 0 0 0 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1253

def stemRows_005 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_005
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 0 0 1 4
      (stemRows_005 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 0 0 0 1 4 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1254

def stemRows_006 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_006
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 0 1 0 3
      (stemRows_006 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 0 0 1 0 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1233

def stemRows_007 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_007
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 0 1 1 4
      (stemRows_007 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 0 0 1 1 4 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1234

def stemRows_008 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_001 outputs).map (prependEndpoint 4))

theorem stemCover_008
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 1 0 0 2
      (stemRows_008 outputs) := by
  apply prefix_cons_cover_of_edges 2 ([10]++tail) []
    0 1 0 0 2 [(4,1,0)]
    (fun row => row∈stemRows_008 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1237
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_001 outputs) := stemCover_001 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_001 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_001 outputs).map (prependEndpoint 4))
    exact hLift

def stemRows_009 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_009
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 1 0 1 3
      (stemRows_009 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 0 1 0 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1238

def stemRows_010 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_001 outputs).map (prependEndpoint 9)) ++ ((stemRows_003 outputs).map (prependEndpoint 14))

theorem stemCover_010
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 1 1 0 2
      (stemRows_010 outputs) := by
  apply prefix_cons_cover_of_edges 2 ([10]++tail) []
    0 1 1 0 2 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_010 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1257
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

def stemRows_011 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_011
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 0 1 1 1 3
      (stemRows_011 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 0 1 1 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1258

def stemRows_012 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_012
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 0 0 0 3
      (stemRows_012 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 1 0 0 0 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1216

def stemRows_013 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_013
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 0 0 1 4
      (stemRows_013 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 1 0 0 1 4 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1217

def stemRows_014 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_014
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 0 1 0 3
      (stemRows_014 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 1 0 1 0 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1225

def stemRows_015 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_015
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 0 1 1 4
      (stemRows_015 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 1 0 1 1 4 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1226

def stemRows_016 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 4)) ++ ((stemRows_002 outputs).map (prependEndpoint 9))

theorem stemCover_016
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 1 0 0 2
      (stemRows_016 outputs) := by
  apply prefix_cons_cover_of_edges 2 ([10]++tail) []
    1 1 0 0 2 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_016 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1229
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

def stemRows_017 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_017
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 1 0 1 3
      (stemRows_017 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 1 1 0 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1230

def stemRows_018 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 14))

theorem stemCover_018
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 1 1 0 2
      (stemRows_018 outputs) := by
  apply prefix_cons_cover_of_edges 2 ([10]++tail) []
    1 1 1 0 2 [(14,0,0)]
    (fun row => row∈stemRows_018 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1220
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_002 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_002 outputs).map (prependEndpoint 14))
    exact hLift

def stemRows_019 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_019
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([2,10]++tail) [] 1 1 1 1 3
      (stemRows_019 outputs) := by
  exact empty_plain_node_coverage 2 ([10]++tail) [] 1 1 1 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1221

def stemRows_020 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 1)) ++ ((stemRows_007 outputs).map (prependEndpoint 1))

theorem stemCover_020
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 0 0 0 0 7
      (stemRows_020 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    0 0 0 0 7 [(1,1,0),(1,1,1)]
    (fun row => row∈stemRows_020 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1248
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_006 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_006 outputs).map (prependEndpoint 1)) ++ ((stemRows_007 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_007 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_006 outputs).map (prependEndpoint 1)) ++ ((stemRows_007 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_021 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 6)) ++ ((stemRows_009 outputs).map (prependEndpoint 6))

theorem stemCover_021
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 0 0 0 1 8
      (stemRows_021 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    0 0 0 1 8 [(6,0,0),(6,0,1)]
    (fun row => row∈stemRows_021 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1249
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_008 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_008 outputs).map (prependEndpoint 6)) ++ ((stemRows_009 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_009 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_008 outputs).map (prependEndpoint 6)) ++ ((stemRows_009 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_022 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 11)) ++ ((stemRows_015 outputs).map (prependEndpoint 11))

theorem stemCover_022
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 0 0 1 0 7
      (stemRows_022 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    0 0 1 0 7 [(11,1,0),(11,1,1)]
    (fun row => row∈stemRows_022 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1227
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_014 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_014 outputs).map (prependEndpoint 11)) ++ ((stemRows_015 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_015 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_014 outputs).map (prependEndpoint 11)) ++ ((stemRows_015 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_023 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 16)) ++ ((stemRows_017 outputs).map (prependEndpoint 16))

theorem stemCover_023
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 0 0 1 1 8
      (stemRows_023 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    0 0 1 1 8 [(16,0,0),(16,0,1)]
    (fun row => row∈stemRows_023 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1231
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_016 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_016 outputs).map (prependEndpoint 16)) ++ ((stemRows_017 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_017 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_016 outputs).map (prependEndpoint 16)) ++ ((stemRows_017 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_024 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 1)) ++ ((stemRows_007 outputs).map (prependEndpoint 1))

theorem stemCover_024
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 0 1 0 0 6
      (stemRows_024 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    0 1 0 0 6 [(1,1,0),(1,1,1)]
    (fun row => row∈stemRows_024 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1235
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_006 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_006 outputs).map (prependEndpoint 1)) ++ ((stemRows_007 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_007 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_006 outputs).map (prependEndpoint 1)) ++ ((stemRows_007 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_025 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 6)) ++ ((stemRows_009 outputs).map (prependEndpoint 6))

theorem stemCover_025
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 0 1 0 1 7
      (stemRows_025 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    0 1 0 1 7 [(6,0,0),(6,0,1)]
    (fun row => row∈stemRows_025 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1239
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_008 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_008 outputs).map (prependEndpoint 6)) ++ ((stemRows_009 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_009 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_008 outputs).map (prependEndpoint 6)) ++ ((stemRows_009 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_026 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 1)) ++ ((stemRows_005 outputs).map (prependEndpoint 1))

theorem stemCover_026
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 0 0 0 7
      (stemRows_026 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 0 0 0 7 [(1,0,0),(1,0,1)]
    (fun row => row∈stemRows_026 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1264
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_004 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_004 outputs).map (prependEndpoint 1)) ++ ((stemRows_005 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_005 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_004 outputs).map (prependEndpoint 1)) ++ ((stemRows_005 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_027 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 5)) ++ ((stemRows_011 outputs).map (prependEndpoint 5))

theorem stemCover_027
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 0 0 1 8
      (stemRows_027 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 0 0 1 8 [(5,1,0),(5,1,1)]
    (fun row => row∈stemRows_027 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1265
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_010 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_010 outputs).map (prependEndpoint 5)) ++ ((stemRows_011 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_011 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_010 outputs).map (prependEndpoint 5)) ++ ((stemRows_011 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_028 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 11)) ++ ((stemRows_013 outputs).map (prependEndpoint 11))

theorem stemCover_028
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 0 1 0 7
      (stemRows_028 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 0 1 0 7 [(11,0,0),(11,0,1)]
    (fun row => row∈stemRows_028 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1218
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_012 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_012 outputs).map (prependEndpoint 11)) ++ ((stemRows_013 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_013 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_012 outputs).map (prependEndpoint 11)) ++ ((stemRows_013 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_029 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 15)) ++ ((stemRows_019 outputs).map (prependEndpoint 15))

theorem stemCover_029
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 0 1 1 8
      (stemRows_029 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 0 1 1 8 [(15,1,0),(15,1,1)]
    (fun row => row∈stemRows_029 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1222
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_018 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_018 outputs).map (prependEndpoint 15)) ++ ((stemRows_019 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_019 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_018 outputs).map (prependEndpoint 15)) ++ ((stemRows_019 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_030 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 1)) ++ ((stemRows_005 outputs).map (prependEndpoint 1))

theorem stemCover_030
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 1 0 0 6
      (stemRows_030 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 1 0 0 6 [(1,0,0),(1,0,1)]
    (fun row => row∈stemRows_030 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1255
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_004 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_004 outputs).map (prependEndpoint 1)) ++ ((stemRows_005 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
    have hLift : prependEndpoint 1 row∈(stemRows_005 outputs).map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈((stemRows_004 outputs).map (prependEndpoint 1)) ++ ((stemRows_005 outputs).map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_031 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 5)) ++ ((stemRows_011 outputs).map (prependEndpoint 5))

theorem stemCover_031
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 1 0 1 7
      (stemRows_031 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 1 0 1 7 [(5,1,0),(5,1,1)]
    (fun row => row∈stemRows_031 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1259
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_010 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_010 outputs).map (prependEndpoint 5)) ++ ((stemRows_011 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_011 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_010 outputs).map (prependEndpoint 5)) ++ ((stemRows_011 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_032 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 11)) ++ ((stemRows_013 outputs).map (prependEndpoint 11))

theorem stemCover_032
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 1 1 0 6
      (stemRows_032 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 1 1 0 6 [(11,0,0),(11,0,1)]
    (fun row => row∈stemRows_032 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1267
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_012 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_012 outputs).map (prependEndpoint 11)) ++ ((stemRows_013 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_013 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_012 outputs).map (prependEndpoint 11)) ++ ((stemRows_013 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_033 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 15)) ++ ((stemRows_019 outputs).map (prependEndpoint 15))

theorem stemCover_033
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,2,10]++tail) [] 1 1 1 1 7
      (stemRows_033 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([2,10]++tail) []
    1 1 1 1 7 [(15,1,0),(15,1,1)]
    (fun row => row∈stemRows_033 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1268
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_018 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_018 outputs).map (prependEndpoint 15)) ++ ((stemRows_019 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_019 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_018 outputs).map (prependEndpoint 15)) ++ ((stemRows_019 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_034 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))

theorem stemCover_034
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 0 0 0 0 9
      (stemRows_034 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    0 0 0 0 9 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_034 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1247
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

def stemRows_035 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))

theorem stemCover_035
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 0 0 1 0 9
      (stemRows_035 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    0 0 1 0 9 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_035 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1223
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

def stemRows_036 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 3)) ++ ((stemRows_023 outputs).map (prependEndpoint 3))

theorem stemCover_036
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 0 1 0 0 8
      (stemRows_036 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    0 1 0 0 8 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_036 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1232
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

def stemRows_037 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 8)) ++ ((stemRows_025 outputs).map (prependEndpoint 8))

theorem stemCover_037
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 0 1 0 1 9
      (stemRows_037 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    0 1 0 1 9 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_037 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1240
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

def stemRows_038 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 13)) ++ ((stemRows_029 outputs).map (prependEndpoint 13))

theorem stemCover_038
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 0 1 1 0 8
      (stemRows_038 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    0 1 1 0 8 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_038 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1252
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

def stemRows_039 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 18)) ++ ((stemRows_031 outputs).map (prependEndpoint 18))

theorem stemCover_039
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 0 1 1 1 9
      (stemRows_039 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    0 1 1 1 9 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_039 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1260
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

def stemRows_040 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 3)) ++ ((stemRows_021 outputs).map (prependEndpoint 3))

theorem stemCover_040
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 1 0 0 0 9
      (stemRows_040 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    1 0 0 0 9 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_040 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1250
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

def stemRows_041 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))

theorem stemCover_041
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 1 0 1 0 9
      (stemRows_041 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    1 0 1 0 9 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_041 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1274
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

def stemRows_042 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))

theorem stemCover_042
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 1 1 1 0 8
      (stemRows_042 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    1 1 1 0 8 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_042 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1266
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

def stemRows_043 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 17)) ++ ((stemRows_033 outputs).map (prependEndpoint 17))

theorem stemCover_043
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,10,2,10]++tail) [] 1 1 1 1 9
      (stemRows_043 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([10,2,10]++tail) []
    1 1 1 1 9 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_043 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1269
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

def stemRows_044 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_035 outputs).map (prependEndpoint 4))

theorem stemCover_044
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 0 0 0 6
      (stemRows_044 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    0 0 0 0 6 [(4,1,0)]
    (fun row => row∈stemRows_044 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1224
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_035 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_035 outputs).map (prependEndpoint 4))
    exact hLift

def stemRows_045 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 9)) ++ ((stemRows_037 outputs).map (prependEndpoint 9))

theorem stemCover_045
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 0 0 1 7
      (stemRows_045 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    0 0 0 1 7 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_045 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1241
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

def stemRows_046 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_035 outputs).map (prependEndpoint 9)) ++ ((stemRows_041 outputs).map (prependEndpoint 14))

theorem stemCover_046
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 0 1 0 6
      (stemRows_046 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    0 0 1 0 6 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_046 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1275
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

def stemRows_047 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_047
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 0 1 1 7
      (stemRows_047 outputs) := by
  exact empty_plain_node_coverage 15 ([16,10,2,10]++tail) [] 0 0 1 1 7 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1276

def stemRows_048 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_048
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 1 0 0 5
      (stemRows_048 outputs) := by
  exact empty_plain_node_coverage 15 ([16,10,2,10]++tail) [] 0 1 0 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1278

def stemRows_049 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 9)) ++ ((stemRows_037 outputs).map (prependEndpoint 9))

theorem stemCover_049
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 1 0 1 6
      (stemRows_049 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    0 1 0 1 6 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_049 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1279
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

def stemRows_050 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_050
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 1 1 0 5
      (stemRows_050 outputs) := by
  exact empty_plain_node_coverage 15 ([16,10,2,10]++tail) [] 0 1 1 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1243

def stemRows_051 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_051
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 0 1 1 1 6
      (stemRows_051 outputs) := by
  exact empty_plain_node_coverage 15 ([16,10,2,10]++tail) [] 0 1 1 1 6 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1244

def stemRows_052 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 4)) ++ ((stemRows_040 outputs).map (prependEndpoint 9))

theorem stemCover_052
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 0 0 0 6
      (stemRows_052 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    1 0 0 0 6 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_052 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1251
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

def stemRows_053 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 8)) ++ ((stemRows_039 outputs).map (prependEndpoint 8))

theorem stemCover_053
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 0 0 1 7
      (stemRows_053 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    1 0 0 1 7 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_053 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1261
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

def stemRows_054 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 14))

theorem stemCover_054
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 0 1 0 6
      (stemRows_054 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    1 0 1 0 6 [(14,0,0)]
    (fun row => row∈stemRows_054 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1282
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_040 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_040 outputs).map (prependEndpoint 14))
    exact hLift

def stemRows_055 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 18)) ++ ((stemRows_043 outputs).map (prependEndpoint 18))

theorem stemCover_055
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 0 1 1 7
      (stemRows_055 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    1 0 1 1 7 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_055 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1283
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

def stemRows_056 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_056
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 1 0 0 5
      (stemRows_056 outputs) := by
  exact empty_plain_node_coverage 15 ([16,10,2,10]++tail) [] 1 1 0 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1285

def stemRows_057 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 8)) ++ ((stemRows_039 outputs).map (prependEndpoint 8))

theorem stemCover_057
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 1 0 1 6
      (stemRows_057 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    1 1 0 1 6 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_057 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1286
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

def stemRows_058 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_058
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 1 1 0 5
      (stemRows_058 outputs) := by
  exact empty_plain_node_coverage 15 ([16,10,2,10]++tail) [] 1 1 1 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1263

def stemRows_059 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 18)) ++ ((stemRows_043 outputs).map (prependEndpoint 18))

theorem stemCover_059
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,10,2,10]++tail) [] 1 1 1 1 6
      (stemRows_059 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,10,2,10]++tail) []
    1 1 1 1 6 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_059 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1270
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

def stemRows_060 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_044 outputs).map (prependEndpoint 3)) ++ ((stemRows_045 outputs).map (prependEndpoint 3))

theorem stemCover_060
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 0 0 0 0 4
      (stemRows_060 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    0 0 0 0 4 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_060 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1242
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

def stemRows_061 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_050 outputs).map (prependEndpoint 7)) ++ ((stemRows_051 outputs).map (prependEndpoint 7))

theorem stemCover_061
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 0 0 0 1 5
      (stemRows_061 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    0 0 0 1 5 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_061 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1245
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

def stemRows_062 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_052 outputs).map (prependEndpoint 13)) ++ ((stemRows_053 outputs).map (prependEndpoint 13))

theorem stemCover_062
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 0 1 1 0 3
      (stemRows_062 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    0 1 1 0 3 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_062 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1262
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

def stemRows_063 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_058 outputs).map (prependEndpoint 17)) ++ ((stemRows_059 outputs).map (prependEndpoint 17))

theorem stemCover_063
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 0 1 1 1 4
      (stemRows_063 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    0 1 1 1 4 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_063 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1271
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

def stemRows_064 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_046 outputs).map (prependEndpoint 2)) ++ ((stemRows_047 outputs).map (prependEndpoint 2))

theorem stemCover_064
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 1 0 0 0 4
      (stemRows_064 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    1 0 0 0 4 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_064 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1277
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

def stemRows_065 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_048 outputs).map (prependEndpoint 7)) ++ ((stemRows_049 outputs).map (prependEndpoint 7))

theorem stemCover_065
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 1 0 0 1 5
      (stemRows_065 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    1 0 0 1 5 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_065 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1280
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

def stemRows_066 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_054 outputs).map (prependEndpoint 12)) ++ ((stemRows_055 outputs).map (prependEndpoint 12))

theorem stemCover_066
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 1 1 1 0 3
      (stemRows_066 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    1 1 1 0 3 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_066 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1284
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

def stemRows_067 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_056 outputs).map (prependEndpoint 17)) ++ ((stemRows_057 outputs).map (prependEndpoint 17))

theorem stemCover_067
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,10,2,10]++tail) [] 1 1 1 1 4
      (stemRows_067 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,10,2,10]++tail) []
    1 1 1 1 4 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_067 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1287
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

def stemRows_068 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_060 outputs).map (prependEndpoint 2)) ++ ((stemRows_061 outputs).map (prependEndpoint 2))

theorem stemCover_068
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,10,2,10]++tail) [] 0 0 0 0 8
      (stemRows_068 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,10,2,10]++tail) []
    0 0 0 0 8 [(2,0,0),(2,0,1)]
    (fun row => row∈stemRows_068 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1246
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
  ((stemRows_062 outputs).map (prependEndpoint 6)) ++ ((stemRows_063 outputs).map (prependEndpoint 6))

theorem stemCover_069
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,10,2,10]++tail) [] 0 0 0 1 9
      (stemRows_069 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,10,2,10]++tail) []
    0 0 0 1 9 [(6,1,0),(6,1,1)]
    (fun row => row∈stemRows_069 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1272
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

def stemRows_070 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_064 outputs).map (prependEndpoint 12)) ++ ((stemRows_065 outputs).map (prependEndpoint 12))

theorem stemCover_070
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,10,2,10]++tail) [] 0 1 1 0 7
      (stemRows_070 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,10,2,10]++tail) []
    0 1 1 0 7 [(12,0,0),(12,0,1)]
    (fun row => row∈stemRows_070 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1281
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
  ((stemRows_066 outputs).map (prependEndpoint 16)) ++ ((stemRows_067 outputs).map (prependEndpoint 16))

theorem stemCover_071
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,15,16,10,2,10]++tail) [] 0 1 1 1 8
      (stemRows_071 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,10,2,10]++tail) []
    0 1 1 1 8 [(16,1,0),(16,1,1)]
    (fun row => row∈stemRows_071 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1288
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

def stemRows_072 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_068 outputs).map (prependEndpoint 4)) ++ ((stemRows_069 outputs).map (prependEndpoint 4))

theorem stemCover_072
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,12,10,15,16,10,2,10]++tail) [] 0 1 0 0 3
      (stemRows_072 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([12,10,15,16,10,2,10]++tail) []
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
    PlainNodeCoverage ([12,12,10,15,16,10,2,10]++tail) [] 0 1 0 1 4
      (stemRows_073 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([12,10,15,16,10,2,10]++tail) []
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

def case2581Word : List Nat := [12,12,10,15,16,10,2,10,6,5]
def case2581TerminalRows : List EndpointRow := [([4,6,13,9,3,6,4,10,7,4],1,0),([8,12,7,9,8,6,4,10,7,4],1,0)]

def case2581TailRows : TailPortState → List EndpointRow
  | (0,0,0,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0273
  | (0,0,0,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0274
  | (1,0,0,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0275
  | (1,0,0,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0276
  | (1,0,1,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0277
  | (1,0,1,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0278
  | _ => []

theorem case2581_tail_coverage :
    SavedTailCoverage [6,5] familyTailStates case2581TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0273
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0274
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0275
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0276
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0277
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0278

def case2581RawRows : List EndpointRow :=
  stemRows_072 case2581TailRows++stemRows_073 case2581TailRows

theorem case2581_saved_terminal_filter :
    case2581RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case2581TerminalRows := by
  decide

theorem case2581_terminal_cover :
    ClosingTerminalCover case2581Word [] case2581TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case2581Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case2581Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case2581Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case2581RawRows := by
    change row∈stemRows_072 case2581TailRows++stemRows_073 case2581TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [6,5] case2581TailRows case2581_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [6,5] case2581TailRows case2581_tail_coverage row hOne))
  have hKeep : row∈case2581RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case2581_saved_terminal_filter] at hKeep
  exact hKeep

theorem case2581_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case2581TerminalRows) :
    ClosingRowForcesSource row 1 := by
  simp only [case2581TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl <;> decide

theorem case2581_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case2581Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  exact closing_ten_original_source_from_finite_rows Q B case2581Word n 1
    case2581TerminalRows hWhole (by decide) hTake
    case2581_terminal_cover case2581_terminal_rows_force_source

theorem case2581_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case2581Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case2581Word,0,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case2581Word n
    1 0 image case2581TerminalRows hWhole (by decide) hTake
    case2581_terminal_cover case2581_terminal_rows_force_source hOriginal (by decide)

def case9227Word : List Nat := [12,12,10,15,16,10,2,10,3,13]
def case9227TerminalRows : List EndpointRow := [([4,6,13,9,3,6,4,10,1,4],1,1),([8,12,7,9,8,6,4,10,1,4],1,1)]

def case9227TailRows : TailPortState → List EndpointRow
  | (0,0,0,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0263
  | (0,0,0,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0264
  | (1,0,0,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0265
  | (1,0,0,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0266
  | (1,0,1,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0267
  | (1,0,1,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0268
  | _ => []

theorem case9227_tail_coverage :
    SavedTailCoverage [3,13] familyTailStates case9227TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0263
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0264
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0265
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0266
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0267
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0268

def case9227RawRows : List EndpointRow :=
  stemRows_072 case9227TailRows++stemRows_073 case9227TailRows

theorem case9227_saved_terminal_filter :
    case9227RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case9227TerminalRows := by
  decide

theorem case9227_terminal_cover :
    ClosingTerminalCover case9227Word [] case9227TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case9227Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case9227Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case9227Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case9227RawRows := by
    change row∈stemRows_072 case9227TailRows++stemRows_073 case9227TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [3,13] case9227TailRows case9227_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [3,13] case9227TailRows case9227_tail_coverage row hOne))
  have hKeep : row∈case9227RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case9227_saved_terminal_filter] at hKeep
  exact hKeep

theorem case9227_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case9227TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case9227TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl <;> decide

theorem case9227_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case9227Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case9227Word n 0
    case9227TerminalRows hWhole (by decide) hTake
    case9227_terminal_cover case9227_terminal_rows_force_source

theorem case9227_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case9227Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case9227Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case9227Word n
    0 1 image case9227TerminalRows hWhole (by decide) hTake
    case9227_terminal_cover case9227_terminal_rows_force_source hOriginal (by decide)

def case11522Word : List Nat := [12,12,10,15,16,10,2,10,7,17]
def case11522TerminalRows : List EndpointRow := [([4,6,13,9,3,6,4,10,3,4],1,1),([8,12,7,9,8,6,4,10,3,4],1,1)]

def case11522TailRows : TailPortState → List EndpointRow
  | (0,0,0,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0279
  | (0,0,0,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0280
  | (1,0,0,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0281
  | (1,0,0,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0282
  | (1,0,1,0,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0283
  | (1,0,1,1,1) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0284
  | _ => []

theorem case11522_tail_coverage :
    SavedTailCoverage [7,17] familyTailStates case11522TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0279
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0280
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0281
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0282
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0283
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0284

def case11522RawRows : List EndpointRow :=
  stemRows_072 case11522TailRows++stemRows_073 case11522TailRows

theorem case11522_saved_terminal_filter :
    case11522RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case11522TerminalRows := by
  decide

theorem case11522_terminal_cover :
    ClosingTerminalCover case11522Word [] case11522TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case11522Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case11522Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case11522Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case11522RawRows := by
    change row∈stemRows_072 case11522TailRows++stemRows_073 case11522TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [7,17] case11522TailRows case11522_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [7,17] case11522TailRows case11522_tail_coverage row hOne))
  have hKeep : row∈case11522RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case11522_saved_terminal_filter] at hKeep
  exact hKeep

theorem case11522_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case11522TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case11522TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl <;> decide

theorem case11522_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11522Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case11522Word n 0
    case11522TerminalRows hWhole (by decide) hTake
    case11522_terminal_cover case11522_terminal_rows_force_source

theorem case11522_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11522Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case11522Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case11522Word n
    0 1 image case11522TerminalRows hWhole (by decide) hTake
    case11522_terminal_cover case11522_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily04
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_007
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_015
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_023
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_031
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_039
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_047
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_055
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_057
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_058
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_059
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_060
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_061
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_062
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_063
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_064
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_065
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_066
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_067
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_068
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_069
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_070
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_071
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_072
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.stemCover_073
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case2581_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case2581_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case2581_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case2581_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case2581_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case2581_actual_original_forbidden_row
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case9227_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case9227_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case9227_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case9227_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case9227_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case9227_actual_original_forbidden_row
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case11522_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case11522_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case11522_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case11522_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case11522_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily04.case11522_actual_original_forbidden_row
