import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail03

/-! Arbitrary-suffix coverage for the fixed leading eight cells [13,18,16,15,8,7,14,6].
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
namespace ClosingSavedEndpointRestrictionFamily14

def familyTailStates : List TailPortState := [(0,1,0,0,9),(0,1,1,0,9),(1,1,0,0,9),(1,1,1,0,9)]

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
  ((outputs (0,1,1,0,9)).map (prependEndpoint 9)) ++ ((outputs (1,1,1,0,9)).map (prependEndpoint 14))

theorem stemCover_006
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 1 1 0 6
      (stemRows_006 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    0 1 1 0 6 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_006 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0458
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(outputs (0,1,1,0,9)) := hTail (0,1,1,0,9) (by decide) row hRow
    have hLift : prependEndpoint 9 row∈(outputs (0,1,1,0,9)).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((outputs (0,1,1,0,9)).map (prependEndpoint 9)) ++ ((outputs (1,1,1,0,9)).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(outputs (1,1,1,0,9)) := hTail (1,1,1,0,9) (by decide) row hRow
    have hLift : prependEndpoint 14 row∈(outputs (1,1,1,0,9)).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((outputs (0,1,1,0,9)).map (prependEndpoint 9)) ++ ((outputs (1,1,1,0,9)).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_007 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_007
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 0 1 1 1 7
      (stemRows_007 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 0 1 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0462

def stemRows_008 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_008
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 0 0 7
      (stemRows_008 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 0 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0466

def stemRows_009 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_009
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 0 1 8
      (stemRows_009 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 0 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0470

def stemRows_010 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_010
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 1 0 7
      (stemRows_010 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 1 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0474

def stemRows_011 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_011
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 0 1 1 8
      (stemRows_011 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 0 1 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0478

def stemRows_012 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,0,0,9)).map (prependEndpoint 4)) ++ ((outputs (1,1,0,0,9)).map (prependEndpoint 9))

theorem stemCover_012
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 0 0 6
      (stemRows_012 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 1 0 0 6 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_012 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0481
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

def stemRows_013 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_013
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 0 1 7
      (stemRows_013 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 1 0 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0485

def stemRows_014 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,1,0,0,9)).map (prependEndpoint 14))

theorem stemCover_014
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 1 0 6
      (stemRows_014 outputs) := by
  apply prefix_cons_cover_of_edges 6 ([]++tail) []
    1 1 1 0 6 [(14,0,0)]
    (fun row => row∈stemRows_014 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0488
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(outputs (1,1,0,0,9)) := hTail (1,1,0,0,9) (by decide) row hRow
    have hLift : prependEndpoint 14 row∈(outputs (1,1,0,0,9)).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((outputs (1,1,0,0,9)).map (prependEndpoint 14))
    exact hLift

def stemRows_015 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_015
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([6]++tail) [] 1 1 1 1 7
      (stemRows_015 outputs) := by
  exact empty_plain_node_coverage 6 ([]++tail) [] 1 1 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0492

def stemRows_016 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))

theorem stemCover_016
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 0 0 0 0 7
      (stemRows_016 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 0 0 0 7 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_016 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0233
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
    PlainNodeCoverage ([14,6]++tail) [] 0 0 0 1 8
      (stemRows_017 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 0 0 1 8 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_017 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0235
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
  ((stemRows_010 outputs).map (prependEndpoint 13)) ++ ((stemRows_011 outputs).map (prependEndpoint 13))

theorem stemCover_018
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 0 0 1 0 7
      (stemRows_018 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 0 1 0 7 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_018 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0237
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_010 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_010 outputs).map (prependEndpoint 13)) ++ ((stemRows_011 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_011 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_010 outputs).map (prependEndpoint 13)) ++ ((stemRows_011 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_019 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 18)) ++ ((stemRows_013 outputs).map (prependEndpoint 18))

theorem stemCover_019
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 0 0 1 1 8
      (stemRows_019 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 0 1 1 8 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_019 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0239
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_012 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_012 outputs).map (prependEndpoint 18)) ++ ((stemRows_013 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_013 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_012 outputs).map (prependEndpoint 18)) ++ ((stemRows_013 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_020 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 3)) ++ ((stemRows_003 outputs).map (prependEndpoint 3))

theorem stemCover_020
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 0 1 0 0 6
      (stemRows_020 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 1 0 0 6 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_020 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0240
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

def stemRows_021 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 8)) ++ ((stemRows_005 outputs).map (prependEndpoint 8))

theorem stemCover_021
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 0 1 0 1 7
      (stemRows_021 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 1 0 1 7 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_021 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0242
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

def stemRows_022 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 13)) ++ ((stemRows_011 outputs).map (prependEndpoint 13))

theorem stemCover_022
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 0 1 1 0 6
      (stemRows_022 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 1 1 0 6 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_022 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0243
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_010 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_010 outputs).map (prependEndpoint 13)) ++ ((stemRows_011 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_011 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_010 outputs).map (prependEndpoint 13)) ++ ((stemRows_011 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_023 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 18)) ++ ((stemRows_013 outputs).map (prependEndpoint 18))

theorem stemCover_023
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 0 1 1 1 7
      (stemRows_023 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    0 1 1 1 7 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_023 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0245
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_012 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_012 outputs).map (prependEndpoint 18)) ++ ((stemRows_013 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_013 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_012 outputs).map (prependEndpoint 18)) ++ ((stemRows_013 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_024 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 3)) ++ ((stemRows_001 outputs).map (prependEndpoint 3))

theorem stemCover_024
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 1 0 0 0 7
      (stemRows_024 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    1 0 0 0 7 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_024 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0247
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

def stemRows_025 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 7)) ++ ((stemRows_007 outputs).map (prependEndpoint 7))

theorem stemCover_025
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 1 0 0 1 8
      (stemRows_025 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    1 0 0 1 8 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_025 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0249
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_006 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_006 outputs).map (prependEndpoint 7)) ++ ((stemRows_007 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_007 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_006 outputs).map (prependEndpoint 7)) ++ ((stemRows_007 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_026 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 3)) ++ ((stemRows_001 outputs).map (prependEndpoint 3))

theorem stemCover_026
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 1 1 0 0 6
      (stemRows_026 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    1 1 0 0 6 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_026 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0254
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

def stemRows_027 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 7)) ++ ((stemRows_007 outputs).map (prependEndpoint 7))

theorem stemCover_027
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 1 1 0 1 7
      (stemRows_027 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    1 1 0 1 7 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_027 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0256
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_006 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_006 outputs).map (prependEndpoint 7)) ++ ((stemRows_007 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_007 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_006 outputs).map (prependEndpoint 7)) ++ ((stemRows_007 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_028 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 13)) ++ ((stemRows_009 outputs).map (prependEndpoint 13))

theorem stemCover_028
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 1 1 1 0 6
      (stemRows_028 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    1 1 1 0 6 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_028 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0257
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

def stemRows_029 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 17)) ++ ((stemRows_015 outputs).map (prependEndpoint 17))

theorem stemCover_029
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([14,6]++tail) [] 1 1 1 1 7
      (stemRows_029 outputs) := by
  apply prefix_cons_cover_of_edges 14 ([6]++tail) []
    1 1 1 1 7 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_029 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0259
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_014 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_014 outputs).map (prependEndpoint 17)) ++ ((stemRows_015 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_015 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_014 outputs).map (prependEndpoint 17)) ++ ((stemRows_015 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_030 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 3)) ++ ((stemRows_019 outputs).map (prependEndpoint 3))

theorem stemCover_030
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 0 0 0 0 0
      (stemRows_030 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    0 0 0 0 0 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_030 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0493
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_018 outputs) := stemCover_018 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_018 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_018 outputs).map (prependEndpoint 3)) ++ ((stemRows_019 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_019 outputs) := stemCover_019 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_019 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_018 outputs).map (prependEndpoint 3)) ++ ((stemRows_019 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_031 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 8)) ++ ((stemRows_021 outputs).map (prependEndpoint 8))

theorem stemCover_031
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 0 0 0 1 1
      (stemRows_031 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    0 0 0 1 1 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_031 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0495
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_020 outputs) := stemCover_020 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_020 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_020 outputs).map (prependEndpoint 8)) ++ ((stemRows_021 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_021 outputs) := stemCover_021 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_021 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_020 outputs).map (prependEndpoint 8)) ++ ((stemRows_021 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_032 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 18)) ++ ((stemRows_027 outputs).map (prependEndpoint 18))

theorem stemCover_032
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 0 1 1 1 0
      (stemRows_032 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    0 1 1 1 0 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_032 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0502
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_026 outputs) := stemCover_026 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_026 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_026 outputs).map (prependEndpoint 18)) ++ ((stemRows_027 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_027 outputs) := stemCover_027 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_027 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_026 outputs).map (prependEndpoint 18)) ++ ((stemRows_027 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_033 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 3)) ++ ((stemRows_017 outputs).map (prependEndpoint 3))

theorem stemCover_033
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 1 0 0 0 0
      (stemRows_033 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    1 0 0 0 0 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_033 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0504
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_016 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_016 outputs).map (prependEndpoint 3)) ++ ((stemRows_017 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_017 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_016 outputs).map (prependEndpoint 3)) ++ ((stemRows_017 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_034 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 7)) ++ ((stemRows_023 outputs).map (prependEndpoint 7))

theorem stemCover_034
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 1 0 0 1 1
      (stemRows_034 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    1 0 0 1 1 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_034 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0506
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_022 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_022 outputs).map (prependEndpoint 7)) ++ ((stemRows_023 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_023 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_022 outputs).map (prependEndpoint 7)) ++ ((stemRows_023 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_035 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 13)) ++ ((stemRows_025 outputs).map (prependEndpoint 13))

theorem stemCover_035
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 1 0 1 0 0
      (stemRows_035 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    1 0 1 0 0 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_035 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0508
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_024 outputs) := stemCover_024 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_024 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_024 outputs).map (prependEndpoint 13)) ++ ((stemRows_025 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_025 outputs) := stemCover_025 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_025 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_024 outputs).map (prependEndpoint 13)) ++ ((stemRows_025 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_036 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 17)) ++ ((stemRows_029 outputs).map (prependEndpoint 17))

theorem stemCover_036
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 1 0 1 1 1
      (stemRows_036 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    1 0 1 1 1 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_036 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0510
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_028 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_028 outputs).map (prependEndpoint 17)) ++ ((stemRows_029 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_029 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_028 outputs).map (prependEndpoint 17)) ++ ((stemRows_029 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_037 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 7)) ++ ((stemRows_023 outputs).map (prependEndpoint 7))

theorem stemCover_037
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 1 1 0 1 0
      (stemRows_037 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    1 1 0 1 0 [(7,1,0),(7,1,1)]
    (fun row => row∈stemRows_037 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0513
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_022 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_022 outputs).map (prependEndpoint 7)) ++ ((stemRows_023 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 7 row∈(stemRows_023 outputs).map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈((stemRows_022 outputs).map (prependEndpoint 7)) ++ ((stemRows_023 outputs).map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_038 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 17)) ++ ((stemRows_029 outputs).map (prependEndpoint 17))

theorem stemCover_038
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([7,14,6]++tail) [] 1 1 1 1 0
      (stemRows_038 outputs) := by
  apply prefix_cons_cover_of_edges 7 ([14,6]++tail) []
    1 1 1 1 0 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_038 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0516
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_028 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_028 outputs).map (prependEndpoint 17)) ++ ((stemRows_029 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_029 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_028 outputs).map (prependEndpoint 17)) ++ ((stemRows_029 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_039 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 0)) ++ ((stemRows_031 outputs).map (prependEndpoint 0))

theorem stemCover_039
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 0 0 0 0 8
      (stemRows_039 outputs) := by
  apply prefix_cons_cover_of_edges 8 ([7,14,6]++tail) []
    0 0 0 0 8 [(0,0,0),(0,0,1)]
    (fun row => row∈stemRows_039 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0518
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_030 outputs) := stemCover_030 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_030 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_030 outputs).map (prependEndpoint 0)) ++ ((stemRows_031 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_031 outputs) := stemCover_031 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_031 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_030 outputs).map (prependEndpoint 0)) ++ ((stemRows_031 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_040 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_040
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 0 0 0 1 9
      (stemRows_040 outputs) := by
  exact empty_plain_node_coverage 8 ([7,14,6]++tail) [] 0 0 0 1 9 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0521

def stemRows_041 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_033 outputs).map (prependEndpoint 10)) ++ ((stemRows_034 outputs).map (prependEndpoint 10))

theorem stemCover_041
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 0 1 1 0 7
      (stemRows_041 outputs) := by
  apply prefix_cons_cover_of_edges 8 ([7,14,6]++tail) []
    0 1 1 0 7 [(10,0,0),(10,0,1)]
    (fun row => row∈stemRows_041 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0526
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_033 outputs) := stemCover_033 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_033 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_033 outputs).map (prependEndpoint 10)) ++ ((stemRows_034 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_034 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_033 outputs).map (prependEndpoint 10)) ++ ((stemRows_034 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_042 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 9)) ++ ((stemRows_038 outputs).map (prependEndpoint 14))

theorem stemCover_042
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 0 1 1 1 8
      (stemRows_042 outputs) := by
  apply prefix_cons_cover_of_edges 8 ([7,14,6]++tail) []
    0 1 1 1 8 [(9,1,1),(14,1,1)]
    (fun row => row∈stemRows_042 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0528
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_032 outputs) := stemCover_032 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_032 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_032 outputs).map (prependEndpoint 9)) ++ ((stemRows_038 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_038 outputs) := stemCover_038 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_038 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_032 outputs).map (prependEndpoint 9)) ++ ((stemRows_038 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_043 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_043
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 1 0 0 0 8
      (stemRows_043 outputs) := by
  exact empty_plain_node_coverage 8 ([7,14,6]++tail) [] 1 0 0 0 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0530

def stemRows_044 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_044
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 1 0 0 1 9
      (stemRows_044 outputs) := by
  exact empty_plain_node_coverage 8 ([7,14,6]++tail) [] 1 0 0 1 9 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0533

def stemRows_045 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_035 outputs).map (prependEndpoint 9)) ++ ((stemRows_036 outputs).map (prependEndpoint 9))

theorem stemCover_045
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 1 1 1 0 7
      (stemRows_045 outputs) := by
  apply prefix_cons_cover_of_edges 8 ([7,14,6]++tail) []
    1 1 1 0 7 [(9,1,0),(9,1,1)]
    (fun row => row∈stemRows_045 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0536
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_035 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_035 outputs).map (prependEndpoint 9)) ++ ((stemRows_036 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_036 outputs) := stemCover_036 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_036 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_035 outputs).map (prependEndpoint 9)) ++ ((stemRows_036 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_046 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_037 outputs).map (prependEndpoint 14))

theorem stemCover_046
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([8,7,14,6]++tail) [] 1 1 1 1 8
      (stemRows_046 outputs) := by
  apply prefix_cons_cover_of_edges 8 ([7,14,6]++tail) []
    1 1 1 1 8 [(14,0,1)]
    (fun row => row∈stemRows_046 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0538
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_037 outputs) := stemCover_037 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_037 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_037 outputs).map (prependEndpoint 14))
    exact hLift

def stemRows_047 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_043 outputs).map (prependEndpoint 14)) ++ ((stemRows_044 outputs).map (prependEndpoint 14))

theorem stemCover_047
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,8,7,14,6]++tail) [] 0 0 1 0 7
      (stemRows_047 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([8,7,14,6]++tail) []
    0 0 1 0 7 [(14,0,0),(14,0,1)]
    (fun row => row∈stemRows_047 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0265
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_043 outputs) := stemCover_043 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_043 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_043 outputs).map (prependEndpoint 14)) ++ ((stemRows_044 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_044 outputs) := stemCover_044 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_044 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_043 outputs).map (prependEndpoint 14)) ++ ((stemRows_044 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_048 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_045 outputs).map (prependEndpoint 18)) ++ ((stemRows_046 outputs).map (prependEndpoint 18))

theorem stemCover_048
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,8,7,14,6]++tail) [] 0 0 1 1 8
      (stemRows_048 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([8,7,14,6]++tail) []
    0 0 1 1 8 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_048 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0267
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_045 outputs) := stemCover_045 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_045 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_045 outputs).map (prependEndpoint 18)) ++ ((stemRows_046 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_046 outputs) := stemCover_046 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_046 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_045 outputs).map (prependEndpoint 18)) ++ ((stemRows_046 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_049 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_039 outputs).map (prependEndpoint 4)) ++ ((stemRows_040 outputs).map (prependEndpoint 4))

theorem stemCover_049
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,8,7,14,6]++tail) [] 0 1 0 0 6
      (stemRows_049 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([8,7,14,6]++tail) []
    0 1 0 0 6 [(4,0,0),(4,0,1)]
    (fun row => row∈stemRows_049 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0268
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_039 outputs) := stemCover_039 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_039 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_039 outputs).map (prependEndpoint 4)) ++ ((stemRows_040 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_040 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_039 outputs).map (prependEndpoint 4)) ++ ((stemRows_040 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_050 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_041 outputs).map (prependEndpoint 8)) ++ ((stemRows_042 outputs).map (prependEndpoint 8))

theorem stemCover_050
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,8,7,14,6]++tail) [] 0 1 0 1 7
      (stemRows_050 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([8,7,14,6]++tail) []
    0 1 0 1 7 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_050 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0270
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_041 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_041 outputs).map (prependEndpoint 8)) ++ ((stemRows_042 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_042 outputs) := stemCover_042 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_042 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_041 outputs).map (prependEndpoint 8)) ++ ((stemRows_042 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_051 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_047 outputs).map (prependEndpoint 3)) ++ ((stemRows_048 outputs).map (prependEndpoint 3))

theorem stemCover_051
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,8,7,14,6]++tail) [] 0 1 0 0 8
      (stemRows_051 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,8,7,14,6]++tail) []
    0 1 0 0 8 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_051 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1232
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_047 outputs) := stemCover_047 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_047 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_047 outputs).map (prependEndpoint 3)) ++ ((stemRows_048 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_048 outputs) := stemCover_048 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_048 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_047 outputs).map (prependEndpoint 3)) ++ ((stemRows_048 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_052 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_049 outputs).map (prependEndpoint 8)) ++ ((stemRows_050 outputs).map (prependEndpoint 8))

theorem stemCover_052
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,8,7,14,6]++tail) [] 0 1 0 1 9
      (stemRows_052 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,8,7,14,6]++tail) []
    0 1 0 1 9 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_052 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1240
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_049 outputs) := stemCover_049 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_049 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_049 outputs).map (prependEndpoint 8)) ++ ((stemRows_050 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_050 outputs) := stemCover_050 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_050 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_049 outputs).map (prependEndpoint 8)) ++ ((stemRows_050 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_053 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_053
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([18,16,15,8,7,14,6]++tail) [] 0 1 0 0 8
      (stemRows_053 outputs) := by
  exact empty_plain_node_coverage 18 ([16,15,8,7,14,6]++tail) [] 0 1 0 0 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0330

def stemRows_054 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_051 outputs).map (prependEndpoint 9)) ++ ((stemRows_052 outputs).map (prependEndpoint 9))

theorem stemCover_054
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([18,16,15,8,7,14,6]++tail) [] 0 1 0 1 9
      (stemRows_054 outputs) := by
  apply prefix_cons_cover_of_edges 18 ([16,15,8,7,14,6]++tail) []
    0 1 0 1 9 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_054 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0332
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_051 outputs) := stemCover_051 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_051 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_051 outputs).map (prependEndpoint 9)) ++ ((stemRows_052 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_052 outputs) := stemCover_052 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_052 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_051 outputs).map (prependEndpoint 9)) ++ ((stemRows_052 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_055 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_055
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,18,16,15,8,7,14,6]++tail) [] 0 1 0 0 3
      (stemRows_055 outputs) := by
  exact empty_plain_node_coverage 13 ([18,16,15,8,7,14,6]++tail) [] 0 1 0 0 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0203

def stemRows_056 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_053 outputs).map (prependEndpoint 9)) ++ ((stemRows_054 outputs).map (prependEndpoint 9))

theorem stemCover_056
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([13,18,16,15,8,7,14,6]++tail) [] 0 1 0 1 4
      (stemRows_056 outputs) := by
  apply prefix_cons_cover_of_edges 13 ([18,16,15,8,7,14,6]++tail) []
    0 1 0 1 4 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_056 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0207
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_053 outputs) := stemCover_053 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_053 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_053 outputs).map (prependEndpoint 9)) ++ ((stemRows_054 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_054 outputs) := stemCover_054 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_054 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_053 outputs).map (prependEndpoint 9)) ++ ((stemRows_054 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def case11759Word : List Nat := [13,18,16,15,8,7,14,6,17,17]
def case11759TerminalRows : List EndpointRow := [([9,9,8,8,9,18,7,14,13,9],0,1)]

def case11759TailRows : TailPortState → List EndpointRow
  | (0,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0235
  | (0,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0236
  | (1,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0237
  | (1,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0238
  | _ => []

theorem case11759_tail_coverage :
    SavedTailCoverage [17,17] familyTailStates case11759TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0235
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0236
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0237
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0238

def case11759RawRows : List EndpointRow :=
  stemRows_055 case11759TailRows++stemRows_056 case11759TailRows

theorem case11759_saved_terminal_filter :
    case11759RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case11759TerminalRows := by
  decide

theorem case11759_terminal_cover :
    ClosingTerminalCover case11759Word [] case11759TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case11759Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case11759Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case11759Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case11759RawRows := by
    change row∈stemRows_055 case11759TailRows++stemRows_056 case11759TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_055 [17,17] case11759TailRows case11759_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_056 [17,17] case11759TailRows case11759_tail_coverage row hOne))
  have hKeep : row∈case11759RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case11759_saved_terminal_filter] at hKeep
  exact hKeep

theorem case11759_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case11759TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case11759TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl <;> decide

theorem case11759_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11759Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case11759Word n 0
    case11759TerminalRows hWhole (by decide) hTake
    case11759_terminal_cover case11759_terminal_rows_force_source

theorem case11759_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11759Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case11759Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case11759Word n
    0 1 image case11759TerminalRows hWhole (by decide) hTake
    case11759_terminal_cover case11759_terminal_rows_force_source hOriginal (by decide)

def case12049Word : List Nat := [13,18,16,15,8,7,14,6,18,18]
def case12049TerminalRows : List EndpointRow := [([9,9,8,8,9,18,7,14,13,14],0,1)]

def case12049TailRows : TailPortState → List EndpointRow
  | (0,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0239
  | (0,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0240
  | (1,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0241
  | (1,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0242
  | _ => []

theorem case12049_tail_coverage :
    SavedTailCoverage [18,18] familyTailStates case12049TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0239
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0240
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0241
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0242

def case12049RawRows : List EndpointRow :=
  stemRows_055 case12049TailRows++stemRows_056 case12049TailRows

theorem case12049_saved_terminal_filter :
    case12049RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case12049TerminalRows := by
  decide

theorem case12049_terminal_cover :
    ClosingTerminalCover case12049Word [] case12049TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case12049Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case12049Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case12049Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case12049RawRows := by
    change row∈stemRows_055 case12049TailRows++stemRows_056 case12049TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_055 [18,18] case12049TailRows case12049_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_056 [18,18] case12049TailRows case12049_tail_coverage row hOne))
  have hKeep : row∈case12049RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case12049_saved_terminal_filter] at hKeep
  exact hKeep

theorem case12049_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case12049TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case12049TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl <;> decide

theorem case12049_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case12049Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case12049Word n 0
    case12049TerminalRows hWhole (by decide) hTake
    case12049_terminal_cover case12049_terminal_rows_force_source

theorem case12049_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case12049Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case12049Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case12049Word n
    0 1 image case12049TerminalRows hWhole (by decide) hTake
    case12049_terminal_cover case12049_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily14
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_007
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_015
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_023
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_031
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_039
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_047
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_055
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.stemCover_056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case11759_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case11759_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case11759_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case11759_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case11759_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case11759_actual_original_forbidden_row
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case12049_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case12049_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case12049_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case12049_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case12049_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily14.case12049_actual_original_forbidden_row
