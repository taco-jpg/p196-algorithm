import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail03

/-! Arbitrary-suffix coverage for the fixed leading eight cells [12,12,10,11,6,10,16,6].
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
namespace ClosingSavedEndpointRestrictionFamily11

def familyTailStates : List TailPortState := [(0,1,0,0,9),(0,1,1,0,9),(1,1,0,0,9)]

def stemRows_000 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_000
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 0 0 7
      (stemRows_000 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 0 0 0 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0439

def stemRows_001 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_001
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 0 1 8
      (stemRows_001 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 0 0 0 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0443

def stemRows_002 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_002
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 1 0 7
      (stemRows_002 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 0 0 1 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0446

def stemRows_003 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_003
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 0 1 1 8
      (stemRows_003 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 0 0 1 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0449

def stemRows_004 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,1,0,9)).map (prependEndpoint 4))

theorem stemCover_004
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 1 0 0 6
      (stemRows_004 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    0 1 0 0 6 [(4,1,0)]
    (fun row => row∈stemRows_004 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0452
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(outputs (0,1,1,0,9)) := hTail (0,1,1,0,9) (by decide) row hRow
    have hLift : prependEndpoint 4 row∈(outputs (0,1,1,0,9)).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((outputs (0,1,1,0,9)).map (prependEndpoint 4))
    exact hLift

def stemRows_005 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_005
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 1 0 1 7
      (stemRows_005 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 0 1 0 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0455

def stemRows_006 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_006
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 0 0 7
      (stemRows_006 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 0 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0466

def stemRows_007 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_007
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 0 1 8
      (stemRows_007 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 0 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0470

def stemRows_008 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_008
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 1 0 7
      (stemRows_008 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 1 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0474

def stemRows_009 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_009
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 1 1 8
      (stemRows_009 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 1 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0478

def stemRows_010 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,0,0,9)).map (prependEndpoint 4)) ++ ((outputs (1,1,0,0,9)).map (prependEndpoint 9))

theorem stemCover_010
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 0 0 6
      (stemRows_010 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 1 0 0 6 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_010 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0481
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (0,1,0,0,9)) := hTail (0,1,0,0,9) (by decide) row hRow
    have hLift : prependEndpoint 4 row∈(outputs (0,1,0,0,9)).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((outputs (0,1,0,0,9)).map (prependEndpoint 4)) ++ ((outputs (1,1,0,0,9)).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,1,0,0,9)) := hTail (1,1,0,0,9) (by decide) row hRow
    have hLift : prependEndpoint 9 row∈(outputs (1,1,0,0,9)).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((outputs (0,1,0,0,9)).map (prependEndpoint 4)) ++ ((outputs (1,1,0,0,9)).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_011 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_011
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 0 1 7
      (stemRows_011 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 1 0 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0485

def stemRows_012 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,1,0,0,9)).map (prependEndpoint 14))

theorem stemCover_012
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 1 0 6
      (stemRows_012 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 1 1 0 6 [(14,0,0)]
    (fun row => row∈stemRows_012 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0488
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(outputs (1,1,0,0,9)) := hTail (1,1,0,0,9) (by decide) row hRow
    have hLift : prependEndpoint 14 row∈(outputs (1,1,0,0,9)).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((outputs (1,1,0,0,9)).map (prependEndpoint 14))
    exact hLift

def stemRows_013 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_013
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 1 1 7
      (stemRows_013 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 1 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0492

def stemRows_014 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))

theorem stemCover_014
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 0 0 0 0 9
      (stemRows_014 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    0 0 0 0 9 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_014 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1247
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_002 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_003 outputs) := stemCover_003 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_003 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_015 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 13)) ++ ((stemRows_009 outputs).map (prependEndpoint 13))

theorem stemCover_015
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 0 0 1 0 9
      (stemRows_015 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    0 0 1 0 9 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_015 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1223
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_008 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_008 outputs).map (prependEndpoint 13)) ++ ((stemRows_009 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_009 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_008 outputs).map (prependEndpoint 13)) ++ ((stemRows_009 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_016 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))

theorem stemCover_016
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 0 1 0 0 8
      (stemRows_016 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    0 1 0 0 8 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_016 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1232
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_002 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_003 outputs) := stemCover_003 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_003 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_017 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 8)) ++ ((stemRows_005 outputs).map (prependEndpoint 8))

theorem stemCover_017
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 0 1 0 1 9
      (stemRows_017 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    0 1 0 1 9 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_017 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1240
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_004 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_004 outputs).map (prependEndpoint 8)) ++ ((stemRows_005 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_005 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_004 outputs).map (prependEndpoint 8)) ++ ((stemRows_005 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_018 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 13)) ++ ((stemRows_009 outputs).map (prependEndpoint 13))

theorem stemCover_018
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 0 1 1 0 8
      (stemRows_018 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    0 1 1 0 8 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_018 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1252
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_008 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_008 outputs).map (prependEndpoint 13)) ++ ((stemRows_009 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_009 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_008 outputs).map (prependEndpoint 13)) ++ ((stemRows_009 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_019 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 18)) ++ ((stemRows_011 outputs).map (prependEndpoint 18))

theorem stemCover_019
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 0 1 1 1 9
      (stemRows_019 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    0 1 1 1 9 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_019 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1260
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_010 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_010 outputs).map (prependEndpoint 18)) ++ ((stemRows_011 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_011 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_010 outputs).map (prependEndpoint 18)) ++ ((stemRows_011 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_020 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 3)) ++ ((stemRows_001 outputs).map (prependEndpoint 3))

theorem stemCover_020
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 1 0 0 0 9
      (stemRows_020 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    1 0 0 0 9 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_020 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1250
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_000 outputs) := stemCover_000 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_000 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_000 outputs).map (prependEndpoint 3)) ++ ((stemRows_001 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_001 outputs) := stemCover_001 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_001 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_000 outputs).map (prependEndpoint 3)) ++ ((stemRows_001 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_021 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 13)) ++ ((stemRows_007 outputs).map (prependEndpoint 13))

theorem stemCover_021
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 1 0 1 0 9
      (stemRows_021 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    1 0 1 0 9 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_021 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1274
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_006 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_006 outputs).map (prependEndpoint 13)) ++ ((stemRows_007 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_007 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_006 outputs).map (prependEndpoint 13)) ++ ((stemRows_007 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_022 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 13)) ++ ((stemRows_007 outputs).map (prependEndpoint 13))

theorem stemCover_022
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 1 1 1 0 8
      (stemRows_022 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    1 1 1 0 8 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_022 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1266
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_006 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_006 outputs).map (prependEndpoint 13)) ++ ((stemRows_007 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_007 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_006 outputs).map (prependEndpoint 13)) ++ ((stemRows_007 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_023 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 17)) ++ ((stemRows_013 outputs).map (prependEndpoint 17))

theorem stemCover_023
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,6]++tail) [] 1 1 1 1 9
      (stemRows_023 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([6]++tail) []
    1 1 1 1 9 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_023 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1269
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_012 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_012 outputs).map (prependEndpoint 17)) ++ ((stemRows_013 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_013 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_012 outputs).map (prependEndpoint 17)) ++ ((stemRows_013 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_024 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_015 outputs).map (prependEndpoint 4))

theorem stemCover_024
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 0 0 0 1
      (stemRows_024 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    0 0 0 0 1 [(4,1,0)]
    (fun row => row∈stemRows_024 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0035
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_015 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_015 outputs).map (prependEndpoint 4))
    exact hLift

def stemRows_025 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 9)) ++ ((stemRows_017 outputs).map (prependEndpoint 9))

theorem stemCover_025
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 0 0 1 2
      (stemRows_025 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    0 0 0 1 2 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_025 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0039
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_016 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_016 outputs).map (prependEndpoint 9)) ++ ((stemRows_017 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_017 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_016 outputs).map (prependEndpoint 9)) ++ ((stemRows_017 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_026 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_015 outputs).map (prependEndpoint 9)) ++ ((stemRows_021 outputs).map (prependEndpoint 14))

theorem stemCover_026
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 0 1 0 1
      (stemRows_026 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    0 0 1 0 1 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_026 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0042
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_015 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_015 outputs).map (prependEndpoint 9)) ++ ((stemRows_021 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_021 outputs) := stemCover_021 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_021 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_015 outputs).map (prependEndpoint 9)) ++ ((stemRows_021 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_027 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_027
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 0 1 1 2
      (stemRows_027 outputs) := by
  exact empty_plain_node_coverage 10 ([16,6]++tail) [] 0 0 1 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0045

def stemRows_028 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_028
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 1 0 0 0
      (stemRows_028 outputs) := by
  exact empty_plain_node_coverage 10 ([16,6]++tail) [] 0 1 0 0 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0048

def stemRows_029 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 9)) ++ ((stemRows_017 outputs).map (prependEndpoint 9))

theorem stemCover_029
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 1 0 1 1
      (stemRows_029 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    0 1 0 1 1 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_029 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0051
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_016 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_016 outputs).map (prependEndpoint 9)) ++ ((stemRows_017 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_017 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_016 outputs).map (prependEndpoint 9)) ++ ((stemRows_017 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_030 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_030
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 1 1 0 0
      (stemRows_030 outputs) := by
  exact empty_plain_node_coverage 10 ([16,6]++tail) [] 0 1 1 0 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0054

def stemRows_031 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_031
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 0 1 1 1 1
      (stemRows_031 outputs) := by
  exact empty_plain_node_coverage 10 ([16,6]++tail) [] 0 1 1 1 1 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0057

def stemRows_032 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 4)) ++ ((stemRows_020 outputs).map (prependEndpoint 9))

theorem stemCover_032
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 0 0 0 1
      (stemRows_032 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    1 0 0 0 1 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_032 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0061
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_014 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_014 outputs).map (prependEndpoint 4)) ++ ((stemRows_020 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_020 outputs) := stemCover_020 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_020 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_014 outputs).map (prependEndpoint 4)) ++ ((stemRows_020 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_033 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 8)) ++ ((stemRows_019 outputs).map (prependEndpoint 8))

theorem stemCover_033
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 0 0 1 2
      (stemRows_033 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    1 0 0 1 2 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_033 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0065
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_018 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_018 outputs).map (prependEndpoint 8)) ++ ((stemRows_019 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_019 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_018 outputs).map (prependEndpoint 8)) ++ ((stemRows_019 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_034 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 14))

theorem stemCover_034
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 0 1 0 1
      (stemRows_034 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    1 0 1 0 1 [(14,0,0)]
    (fun row => row∈stemRows_034 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0069
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_020 outputs) := stemCover_020 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_020 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_020 outputs).map (prependEndpoint 14))
    exact hLift

def stemRows_035 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 18)) ++ ((stemRows_023 outputs).map (prependEndpoint 18))

theorem stemCover_035
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 0 1 1 2
      (stemRows_035 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    1 0 1 1 2 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_035 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0073
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_022 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_022 outputs).map (prependEndpoint 18)) ++ ((stemRows_023 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_023 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_022 outputs).map (prependEndpoint 18)) ++ ((stemRows_023 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_036 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_036
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 1 0 0 0
      (stemRows_036 outputs) := by
  exact empty_plain_node_coverage 10 ([16,6]++tail) [] 1 1 0 0 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0076

def stemRows_037 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 8)) ++ ((stemRows_019 outputs).map (prependEndpoint 8))

theorem stemCover_037
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 1 0 1 1
      (stemRows_037 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    1 1 0 1 1 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_037 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0079
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_018 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_018 outputs).map (prependEndpoint 8)) ++ ((stemRows_019 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_019 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_018 outputs).map (prependEndpoint 8)) ++ ((stemRows_019 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_038 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_038
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 1 1 0 0
      (stemRows_038 outputs) := by
  exact empty_plain_node_coverage 10 ([16,6]++tail) [] 1 1 1 0 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0082

def stemRows_039 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 18)) ++ ((stemRows_023 outputs).map (prependEndpoint 18))

theorem stemCover_039
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,16,6]++tail) [] 1 1 1 1 1
      (stemRows_039 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([16,6]++tail) []
    1 1 1 1 1 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_039 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0085
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_022 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_022 outputs).map (prependEndpoint 18)) ++ ((stemRows_023 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_023 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_022 outputs).map (prependEndpoint 18)) ++ ((stemRows_023 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_040 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 0)) ++ ((stemRows_027 outputs).map (prependEndpoint 0))

theorem stemCover_040
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 0 0 0 5
      (stemRows_040 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 0 0 0 5 [(0,1,0),(0,1,1)]
    (fun row => row∈stemRows_040 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0438
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_026 outputs) := stemCover_026 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_026 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_026 outputs).map (prependEndpoint 0)) ++ ((stemRows_027 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_027 outputs) := stemCover_027 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_027 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_026 outputs).map (prependEndpoint 0)) ++ ((stemRows_027 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_041 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 5)) ++ ((stemRows_029 outputs).map (prependEndpoint 5))

theorem stemCover_041
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 0 0 1 6
      (stemRows_041 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 0 0 1 6 [(5,0,0),(5,0,1)]
    (fun row => row∈stemRows_041 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0442
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_028 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_028 outputs).map (prependEndpoint 5)) ++ ((stemRows_029 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_029 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_028 outputs).map (prependEndpoint 5)) ++ ((stemRows_029 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_042 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 10)) ++ ((stemRows_035 outputs).map (prependEndpoint 10))

theorem stemCover_042
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 0 1 0 5
      (stemRows_042 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 0 1 0 5 [(10,1,0),(10,1,1)]
    (fun row => row∈stemRows_042 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0445
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_034 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_034 outputs).map (prependEndpoint 10)) ++ ((stemRows_035 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_035 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_034 outputs).map (prependEndpoint 10)) ++ ((stemRows_035 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_043 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 15)) ++ ((stemRows_037 outputs).map (prependEndpoint 15))

theorem stemCover_043
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 0 1 1 6
      (stemRows_043 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 0 1 1 6 [(15,0,0),(15,0,1)]
    (fun row => row∈stemRows_043 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0448
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_036 outputs) := stemCover_036 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_036 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_036 outputs).map (prependEndpoint 15)) ++ ((stemRows_037 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_037 outputs) := stemCover_037 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_037 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_036 outputs).map (prependEndpoint 15)) ++ ((stemRows_037 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_044 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 0)) ++ ((stemRows_027 outputs).map (prependEndpoint 0))

theorem stemCover_044
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 1 0 0 4
      (stemRows_044 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 1 0 0 4 [(0,1,0),(0,1,1)]
    (fun row => row∈stemRows_044 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0451
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_026 outputs) := stemCover_026 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_026 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_026 outputs).map (prependEndpoint 0)) ++ ((stemRows_027 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_027 outputs) := stemCover_027 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_027 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_026 outputs).map (prependEndpoint 0)) ++ ((stemRows_027 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_045 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 5)) ++ ((stemRows_029 outputs).map (prependEndpoint 5))

theorem stemCover_045
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 1 0 1 5
      (stemRows_045 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 1 0 1 5 [(5,0,0),(5,0,1)]
    (fun row => row∈stemRows_045 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0454
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_028 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_028 outputs).map (prependEndpoint 5)) ++ ((stemRows_029 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_029 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_028 outputs).map (prependEndpoint 5)) ++ ((stemRows_029 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_046 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 10)) ++ ((stemRows_035 outputs).map (prependEndpoint 10))

theorem stemCover_046
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 1 1 0 4
      (stemRows_046 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 1 1 0 4 [(10,1,0),(10,1,1)]
    (fun row => row∈stemRows_046 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0457
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_034 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_034 outputs).map (prependEndpoint 10)) ++ ((stemRows_035 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_035 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_034 outputs).map (prependEndpoint 10)) ++ ((stemRows_035 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_047 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 15)) ++ ((stemRows_037 outputs).map (prependEndpoint 15))

theorem stemCover_047
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 0 1 1 1 5
      (stemRows_047 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    0 1 1 1 5 [(15,0,0),(15,0,1)]
    (fun row => row∈stemRows_047 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0461
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_036 outputs) := stemCover_036 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_036 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_036 outputs).map (prependEndpoint 15)) ++ ((stemRows_037 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_037 outputs) := stemCover_037 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_037 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_036 outputs).map (prependEndpoint 15)) ++ ((stemRows_037 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_048 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 0)) ++ ((stemRows_025 outputs).map (prependEndpoint 0))

theorem stemCover_048
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 0 0 0 5
      (stemRows_048 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 0 0 0 5 [(0,0,0),(0,0,1)]
    (fun row => row∈stemRows_048 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0465
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_024 outputs) := stemCover_024 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_024 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_024 outputs).map (prependEndpoint 0)) ++ ((stemRows_025 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_025 outputs) := stemCover_025 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_025 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_024 outputs).map (prependEndpoint 0)) ++ ((stemRows_025 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_049 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 4)) ++ ((stemRows_031 outputs).map (prependEndpoint 4))

theorem stemCover_049
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 0 0 1 6
      (stemRows_049 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 0 0 1 6 [(4,1,0),(4,1,1)]
    (fun row => row∈stemRows_049 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0469
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_030 outputs) := stemCover_030 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_030 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_030 outputs).map (prependEndpoint 4)) ++ ((stemRows_031 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_031 outputs) := stemCover_031 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_031 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_030 outputs).map (prependEndpoint 4)) ++ ((stemRows_031 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_050 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 10)) ++ ((stemRows_033 outputs).map (prependEndpoint 10))

theorem stemCover_050
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 0 1 0 5
      (stemRows_050 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 0 1 0 5 [(10,0,0),(10,0,1)]
    (fun row => row∈stemRows_050 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0473
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_032 outputs) := stemCover_032 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_032 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_032 outputs).map (prependEndpoint 10)) ++ ((stemRows_033 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_033 outputs) := stemCover_033 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_033 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_032 outputs).map (prependEndpoint 10)) ++ ((stemRows_033 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_051 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 14)) ++ ((stemRows_039 outputs).map (prependEndpoint 14))

theorem stemCover_051
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 0 1 1 6
      (stemRows_051 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 0 1 1 6 [(14,1,0),(14,1,1)]
    (fun row => row∈stemRows_051 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0477
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_038 outputs) := stemCover_038 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_038 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_038 outputs).map (prependEndpoint 14)) ++ ((stemRows_039 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_039 outputs) := stemCover_039 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_039 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_038 outputs).map (prependEndpoint 14)) ++ ((stemRows_039 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_052 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 0)) ++ ((stemRows_025 outputs).map (prependEndpoint 0))

theorem stemCover_052
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 1 0 0 4
      (stemRows_052 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 1 0 0 4 [(0,0,0),(0,0,1)]
    (fun row => row∈stemRows_052 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0480
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_024 outputs) := stemCover_024 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_024 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_024 outputs).map (prependEndpoint 0)) ++ ((stemRows_025 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_025 outputs) := stemCover_025 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_025 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_024 outputs).map (prependEndpoint 0)) ++ ((stemRows_025 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_053 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 4)) ++ ((stemRows_031 outputs).map (prependEndpoint 4))

theorem stemCover_053
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 1 0 1 5
      (stemRows_053 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 1 0 1 5 [(4,1,0),(4,1,1)]
    (fun row => row∈stemRows_053 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0484
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_030 outputs) := stemCover_030 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_030 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_030 outputs).map (prependEndpoint 4)) ++ ((stemRows_031 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_031 outputs) := stemCover_031 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_031 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_030 outputs).map (prependEndpoint 4)) ++ ((stemRows_031 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_054 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 10)) ++ ((stemRows_033 outputs).map (prependEndpoint 10))

theorem stemCover_054
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 1 1 0 4
      (stemRows_054 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 1 1 0 4 [(10,0,0),(10,0,1)]
    (fun row => row∈stemRows_054 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0487
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_032 outputs) := stemCover_032 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_032 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_032 outputs).map (prependEndpoint 10)) ++ ((stemRows_033 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_033 outputs) := stemCover_033 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_033 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_032 outputs).map (prependEndpoint 10)) ++ ((stemRows_033 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_055 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 14)) ++ ((stemRows_039 outputs).map (prependEndpoint 14))

theorem stemCover_055
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6,10,16,6]++tail) [] 1 1 1 1 5
      (stemRows_055 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([10,16,6]++tail) []
    1 1 1 1 5 [(14,1,0),(14,1,1)]
    (fun row => row∈stemRows_055 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0491
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_038 outputs) := stemCover_038 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_038 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_038 outputs).map (prependEndpoint 14)) ++ ((stemRows_039 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_039 outputs) := stemCover_039 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_039 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_038 outputs).map (prependEndpoint 14)) ++ ((stemRows_039 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_056 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 2)) ++ ((stemRows_043 outputs).map (prependEndpoint 2))

theorem stemCover_056
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 0 0 0 6
      (stemRows_056 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 0 0 0 6 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_056 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0089
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_042 outputs) := stemCover_042 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_042 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_042 outputs).map (prependEndpoint 2)) ++ ((stemRows_043 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_043 outputs) := stemCover_043 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_043 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_042 outputs).map (prependEndpoint 2)) ++ ((stemRows_043 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_057 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_044 outputs).map (prependEndpoint 7)) ++ ((stemRows_045 outputs).map (prependEndpoint 7))

theorem stemCover_057
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 0 0 1 7
      (stemRows_057 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 0 0 1 7 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_057 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0092
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_044 outputs) := stemCover_044 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_044 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_044 outputs).map (prependEndpoint 7)) ++ ((stemRows_045 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_045 outputs) := stemCover_045 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_045 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_044 outputs).map (prependEndpoint 7)) ++ ((stemRows_045 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_058 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_050 outputs).map (prependEndpoint 12)) ++ ((stemRows_051 outputs).map (prependEndpoint 12))

theorem stemCover_058
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 0 1 0 6
      (stemRows_058 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 0 1 0 6 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_058 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0096
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_050 outputs) := stemCover_050 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_050 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_050 outputs).map (prependEndpoint 12)) ++ ((stemRows_051 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_051 outputs) := stemCover_051 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_051 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_050 outputs).map (prependEndpoint 12)) ++ ((stemRows_051 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_059 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_052 outputs).map (prependEndpoint 17)) ++ ((stemRows_053 outputs).map (prependEndpoint 17))

theorem stemCover_059
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 0 1 1 7
      (stemRows_059 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 0 1 1 7 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_059 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0099
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_052 outputs) := stemCover_052 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_052 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_052 outputs).map (prependEndpoint 17)) ++ ((stemRows_053 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_053 outputs) := stemCover_053 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_053 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_052 outputs).map (prependEndpoint 17)) ++ ((stemRows_053 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_060 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 2)) ++ ((stemRows_043 outputs).map (prependEndpoint 2))

theorem stemCover_060
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 1 0 0 5
      (stemRows_060 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 1 0 0 5 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_060 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0101
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_042 outputs) := stemCover_042 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_042 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_042 outputs).map (prependEndpoint 2)) ++ ((stemRows_043 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_043 outputs) := stemCover_043 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_043 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_042 outputs).map (prependEndpoint 2)) ++ ((stemRows_043 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_061 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_044 outputs).map (prependEndpoint 7)) ++ ((stemRows_045 outputs).map (prependEndpoint 7))

theorem stemCover_061
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 1 0 1 6
      (stemRows_061 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 1 0 1 6 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_061 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0104
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_044 outputs) := stemCover_044 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_044 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_044 outputs).map (prependEndpoint 7)) ++ ((stemRows_045 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_045 outputs) := stemCover_045 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_045 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_044 outputs).map (prependEndpoint 7)) ++ ((stemRows_045 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_062 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_050 outputs).map (prependEndpoint 12)) ++ ((stemRows_051 outputs).map (prependEndpoint 12))

theorem stemCover_062
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 1 1 0 5
      (stemRows_062 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 1 1 0 5 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_062 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0105
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_050 outputs) := stemCover_050 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_050 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_050 outputs).map (prependEndpoint 12)) ++ ((stemRows_051 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_051 outputs) := stemCover_051 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_051 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_050 outputs).map (prependEndpoint 12)) ++ ((stemRows_051 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_063 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_052 outputs).map (prependEndpoint 17)) ++ ((stemRows_053 outputs).map (prependEndpoint 17))

theorem stemCover_063
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 0 1 1 1 6
      (stemRows_063 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    0 1 1 1 6 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_063 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0108
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_052 outputs) := stemCover_052 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_052 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_052 outputs).map (prependEndpoint 17)) ++ ((stemRows_053 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_053 outputs) := stemCover_053 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_053 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_052 outputs).map (prependEndpoint 17)) ++ ((stemRows_053 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_064 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 2)) ++ ((stemRows_041 outputs).map (prependEndpoint 2))

theorem stemCover_064
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 0 0 0 6
      (stemRows_064 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 0 0 0 6 [(2,0,0),(2,0,1)]
    (fun row => row∈stemRows_064 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0111
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_040 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_040 outputs).map (prependEndpoint 2)) ++ ((stemRows_041 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_041 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_040 outputs).map (prependEndpoint 2)) ++ ((stemRows_041 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_065 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_046 outputs).map (prependEndpoint 6)) ++ ((stemRows_047 outputs).map (prependEndpoint 6))

theorem stemCover_065
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 0 0 1 7
      (stemRows_065 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 0 0 1 7 [(6,1,0),(6,1,1)]
    (fun row => row∈stemRows_065 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0113
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_046 outputs) := stemCover_046 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_046 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_046 outputs).map (prependEndpoint 6)) ++ ((stemRows_047 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_047 outputs) := stemCover_047 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_047 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_046 outputs).map (prependEndpoint 6)) ++ ((stemRows_047 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_066 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_048 outputs).map (prependEndpoint 12)) ++ ((stemRows_049 outputs).map (prependEndpoint 12))

theorem stemCover_066
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 0 1 0 6
      (stemRows_066 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 0 1 0 6 [(12,0,0),(12,0,1)]
    (fun row => row∈stemRows_066 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0116
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_048 outputs) := stemCover_048 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_048 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_048 outputs).map (prependEndpoint 12)) ++ ((stemRows_049 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_049 outputs) := stemCover_049 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_049 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_048 outputs).map (prependEndpoint 12)) ++ ((stemRows_049 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_067 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_054 outputs).map (prependEndpoint 16)) ++ ((stemRows_055 outputs).map (prependEndpoint 16))

theorem stemCover_067
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 0 1 1 7
      (stemRows_067 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 0 1 1 7 [(16,1,0),(16,1,1)]
    (fun row => row∈stemRows_067 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_054 outputs) := stemCover_054 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_054 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_054 outputs).map (prependEndpoint 16)) ++ ((stemRows_055 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_055 outputs) := stemCover_055 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_055 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_054 outputs).map (prependEndpoint 16)) ++ ((stemRows_055 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_068 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 2)) ++ ((stemRows_041 outputs).map (prependEndpoint 2))

theorem stemCover_068
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 1 0 0 5
      (stemRows_068 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 1 0 0 5 [(2,0,0),(2,0,1)]
    (fun row => row∈stemRows_068 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0121
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_040 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_040 outputs).map (prependEndpoint 2)) ++ ((stemRows_041 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_041 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_040 outputs).map (prependEndpoint 2)) ++ ((stemRows_041 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_069 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_046 outputs).map (prependEndpoint 6)) ++ ((stemRows_047 outputs).map (prependEndpoint 6))

theorem stemCover_069
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 1 0 1 6
      (stemRows_069 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 1 0 1 6 [(6,1,0),(6,1,1)]
    (fun row => row∈stemRows_069 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0124
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_046 outputs) := stemCover_046 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_046 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_046 outputs).map (prependEndpoint 6)) ++ ((stemRows_047 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_047 outputs) := stemCover_047 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_047 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_046 outputs).map (prependEndpoint 6)) ++ ((stemRows_047 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_070 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_048 outputs).map (prependEndpoint 12)) ++ ((stemRows_049 outputs).map (prependEndpoint 12))

theorem stemCover_070
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 1 1 0 5
      (stemRows_070 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 1 1 0 5 [(12,0,0),(12,0,1)]
    (fun row => row∈stemRows_070 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0125
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_048 outputs) := stemCover_048 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_048 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_048 outputs).map (prependEndpoint 12)) ++ ((stemRows_049 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_049 outputs) := stemCover_049 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_049 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_048 outputs).map (prependEndpoint 12)) ++ ((stemRows_049 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_071 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_054 outputs).map (prependEndpoint 16)) ++ ((stemRows_055 outputs).map (prependEndpoint 16))

theorem stemCover_071
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([11,6,10,16,6]++tail) [] 1 1 1 1 6
      (stemRows_071 outputs) := by
  apply prefix_cons_cover_of_edges 11 ([6,10,16,6]++tail) []
    1 1 1 1 6 [(16,1,0),(16,1,1)]
    (fun row => row∈stemRows_071 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0127
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_054 outputs) := stemCover_054 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_054 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_054 outputs).map (prependEndpoint 16)) ++ ((stemRows_055 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_055 outputs) := stemCover_055 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_055 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_054 outputs).map (prependEndpoint 16)) ++ ((stemRows_055 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_072 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_056 outputs).map (prependEndpoint 3)) ++ ((stemRows_057 outputs).map (prependEndpoint 3))

theorem stemCover_072
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 0 0 0 0 4
      (stemRows_072 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    0 0 0 0 4 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_072 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1242
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_056 outputs) := stemCover_056 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_056 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_056 outputs).map (prependEndpoint 3)) ++ ((stemRows_057 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_057 outputs) := stemCover_057 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_057 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_056 outputs).map (prependEndpoint 3)) ++ ((stemRows_057 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_073 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_062 outputs).map (prependEndpoint 7)) ++ ((stemRows_063 outputs).map (prependEndpoint 7))

theorem stemCover_073
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 0 0 0 1 5
      (stemRows_073 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    0 0 0 1 5 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_073 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1245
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

def stemRows_074 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_064 outputs).map (prependEndpoint 13)) ++ ((stemRows_065 outputs).map (prependEndpoint 13))

theorem stemCover_074
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 0 1 1 0 3
      (stemRows_074 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    0 1 1 0 3 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_074 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1262
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_064 outputs) := stemCover_064 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_064 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_064 outputs).map (prependEndpoint 13)) ++ ((stemRows_065 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_065 outputs) := stemCover_065 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_065 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_064 outputs).map (prependEndpoint 13)) ++ ((stemRows_065 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_075 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_070 outputs).map (prependEndpoint 17)) ++ ((stemRows_071 outputs).map (prependEndpoint 17))

theorem stemCover_075
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 0 1 1 1 4
      (stemRows_075 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    0 1 1 1 4 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_075 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1271
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_070 outputs) := stemCover_070 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_070 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_070 outputs).map (prependEndpoint 17)) ++ ((stemRows_071 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_071 outputs) := stemCover_071 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_071 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_070 outputs).map (prependEndpoint 17)) ++ ((stemRows_071 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_076 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_058 outputs).map (prependEndpoint 2)) ++ ((stemRows_059 outputs).map (prependEndpoint 2))

theorem stemCover_076
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 1 0 0 0 4
      (stemRows_076 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    1 0 0 0 4 [(2,1,0),(2,1,1)]
    (fun row => row∈stemRows_076 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1277
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_058 outputs) := stemCover_058 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_058 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_058 outputs).map (prependEndpoint 2)) ++ ((stemRows_059 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_059 outputs) := stemCover_059 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_059 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_058 outputs).map (prependEndpoint 2)) ++ ((stemRows_059 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_077 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_060 outputs).map (prependEndpoint 7)) ++ ((stemRows_061 outputs).map (prependEndpoint 7))

theorem stemCover_077
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 1 0 0 1 5
      (stemRows_077 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    1 0 0 1 5 [(7,0,0),(7,0,1)]
    (fun row => row∈stemRows_077 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1280
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_060 outputs) := stemCover_060 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_060 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_060 outputs).map (prependEndpoint 7)) ++ ((stemRows_061 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_061 outputs) := stemCover_061 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_061 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_060 outputs).map (prependEndpoint 7)) ++ ((stemRows_061 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_078 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_066 outputs).map (prependEndpoint 12)) ++ ((stemRows_067 outputs).map (prependEndpoint 12))

theorem stemCover_078
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 1 1 1 0 3
      (stemRows_078 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    1 1 1 0 3 [(12,1,0),(12,1,1)]
    (fun row => row∈stemRows_078 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1284
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_066 outputs) := stemCover_066 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_066 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_066 outputs).map (prependEndpoint 12)) ++ ((stemRows_067 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_067 outputs) := stemCover_067 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_067 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_066 outputs).map (prependEndpoint 12)) ++ ((stemRows_067 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_079 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_068 outputs).map (prependEndpoint 17)) ++ ((stemRows_069 outputs).map (prependEndpoint 17))

theorem stemCover_079
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,11,6,10,16,6]++tail) [] 1 1 1 1 4
      (stemRows_079 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([11,6,10,16,6]++tail) []
    1 1 1 1 4 [(17,0,0),(17,0,1)]
    (fun row => row∈stemRows_079 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1287
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_068 outputs) := stemCover_068 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_068 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_068 outputs).map (prependEndpoint 17)) ++ ((stemRows_069 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_069 outputs) := stemCover_069 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_069 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_068 outputs).map (prependEndpoint 17)) ++ ((stemRows_069 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_080 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_072 outputs).map (prependEndpoint 2)) ++ ((stemRows_073 outputs).map (prependEndpoint 2))

theorem stemCover_080
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,11,6,10,16,6]++tail) [] 0 0 0 0 8
      (stemRows_080 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,11,6,10,16,6]++tail) []
    0 0 0 0 8 [(2,0,0),(2,0,1)]
    (fun row => row∈stemRows_080 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1246
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_072 outputs) := stemCover_072 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_072 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_072 outputs).map (prependEndpoint 2)) ++ ((stemRows_073 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_073 outputs) := stemCover_073 tail outputs hTail row hRow
    have hLift : prependEndpoint 2 row∈(stemRows_073 outputs).map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈((stemRows_072 outputs).map (prependEndpoint 2)) ++ ((stemRows_073 outputs).map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_081 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_074 outputs).map (prependEndpoint 6)) ++ ((stemRows_075 outputs).map (prependEndpoint 6))

theorem stemCover_081
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,11,6,10,16,6]++tail) [] 0 0 0 1 9
      (stemRows_081 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,11,6,10,16,6]++tail) []
    0 0 0 1 9 [(6,1,0),(6,1,1)]
    (fun row => row∈stemRows_081 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1272
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_074 outputs) := stemCover_074 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_074 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_074 outputs).map (prependEndpoint 6)) ++ ((stemRows_075 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_075 outputs) := stemCover_075 tail outputs hTail row hRow
    have hLift : prependEndpoint 6 row∈(stemRows_075 outputs).map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈((stemRows_074 outputs).map (prependEndpoint 6)) ++ ((stemRows_075 outputs).map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_082 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_076 outputs).map (prependEndpoint 12)) ++ ((stemRows_077 outputs).map (prependEndpoint 12))

theorem stemCover_082
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,11,6,10,16,6]++tail) [] 0 1 1 0 7
      (stemRows_082 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,11,6,10,16,6]++tail) []
    0 1 1 0 7 [(12,0,0),(12,0,1)]
    (fun row => row∈stemRows_082 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1281
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_076 outputs) := stemCover_076 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_076 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_076 outputs).map (prependEndpoint 12)) ++ ((stemRows_077 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_077 outputs) := stemCover_077 tail outputs hTail row hRow
    have hLift : prependEndpoint 12 row∈(stemRows_077 outputs).map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈((stemRows_076 outputs).map (prependEndpoint 12)) ++ ((stemRows_077 outputs).map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_083 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_078 outputs).map (prependEndpoint 16)) ++ ((stemRows_079 outputs).map (prependEndpoint 16))

theorem stemCover_083
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,10,11,6,10,16,6]++tail) [] 0 1 1 1 8
      (stemRows_083 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,11,6,10,16,6]++tail) []
    0 1 1 1 8 [(16,1,0),(16,1,1)]
    (fun row => row∈stemRows_083 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1288
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_078 outputs) := stemCover_078 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_078 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_078 outputs).map (prependEndpoint 16)) ++ ((stemRows_079 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_079 outputs) := stemCover_079 tail outputs hTail row hRow
    have hLift : prependEndpoint 16 row∈(stemRows_079 outputs).map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈((stemRows_078 outputs).map (prependEndpoint 16)) ++ ((stemRows_079 outputs).map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_084 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_080 outputs).map (prependEndpoint 4)) ++ ((stemRows_081 outputs).map (prependEndpoint 4))

theorem stemCover_084
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,12,10,11,6,10,16,6]++tail) [] 0 1 0 0 3
      (stemRows_084 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([12,10,11,6,10,16,6]++tail) []
    0 1 0 0 3 [(4,0,0),(4,0,1)]
    (fun row => row∈stemRows_084 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1273
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_080 outputs) := stemCover_080 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_080 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_080 outputs).map (prependEndpoint 4)) ++ ((stemRows_081 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_081 outputs) := stemCover_081 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_081 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_080 outputs).map (prependEndpoint 4)) ++ ((stemRows_081 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_085 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_082 outputs).map (prependEndpoint 8)) ++ ((stemRows_083 outputs).map (prependEndpoint 8))

theorem stemCover_085
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([12,12,10,11,6,10,16,6]++tail) [] 0 1 0 1 4
      (stemRows_085 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([12,10,11,6,10,16,6]++tail) []
    0 1 0 1 4 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_085 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1289
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_082 outputs) := stemCover_082 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_082 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_082 outputs).map (prependEndpoint 8)) ++ ((stemRows_083 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_083 outputs) := stemCover_083 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_083 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_082 outputs).map (prependEndpoint 8)) ++ ((stemRows_083 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def case9667Word : List Nat := [12,12,10,11,6,10,16,6,13,13]
def case9667TerminalRows : List EndpointRow := [([4,6,13,2,5,9,8,4,11,14],0,1)]

def case9667TailRows : TailPortState → List EndpointRow
  | (0,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0219
  | (0,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0220
  | (1,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0221
  | _ => []

theorem case9667_tail_coverage :
    SavedTailCoverage [13,13] familyTailStates case9667TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0219
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0220
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0221

def case9667RawRows : List EndpointRow :=
  stemRows_084 case9667TailRows++stemRows_085 case9667TailRows

theorem case9667_saved_terminal_filter :
    case9667RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case9667TerminalRows := by
  decide

theorem case9667_terminal_cover :
    ClosingTerminalCover case9667Word [] case9667TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case9667Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case9667Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case9667Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case9667RawRows := by
    change row∈stemRows_084 case9667TailRows++stemRows_085 case9667TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_084 [13,13] case9667TailRows case9667_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_085 [13,13] case9667TailRows case9667_tail_coverage row hOne))
  have hKeep : row∈case9667RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case9667_saved_terminal_filter] at hKeep
  exact hKeep

theorem case9667_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case9667TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case9667TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl <;> decide

theorem case9667_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case9667Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case9667Word n 0
    case9667TerminalRows hWhole (by decide) hTake
    case9667_terminal_cover case9667_terminal_rows_force_source

theorem case9667_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case9667Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case9667Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case9667Word n
    0 1 image case9667TerminalRows hWhole (by decide) hTake
    case9667_terminal_cover case9667_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily11
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_007
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_015
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_023
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_031
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_039
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_047
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_055
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_057
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_058
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_059
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_060
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_061
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_062
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_063
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_064
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_065
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_066
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_067
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_068
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_069
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_070
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_071
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_072
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_073
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_074
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_075
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_076
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_077
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_078
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_079
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_080
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_081
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_082
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_083
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_084
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.stemCover_085
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.case9667_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.case9667_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.case9667_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.case9667_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.case9667_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily11.case9667_actual_original_forbidden_row
