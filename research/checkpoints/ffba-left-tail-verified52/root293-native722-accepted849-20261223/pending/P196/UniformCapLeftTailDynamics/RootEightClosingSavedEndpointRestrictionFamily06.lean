import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail03

/-! Arbitrary-suffix coverage for the fixed leading eight cells [12,12,10,15,16,15,10,1].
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
namespace ClosingSavedEndpointRestrictionFamily06

def familyTailStates : List TailPortState := [(0,1,0,0,9),(0,1,1,0,9),(1,1,0,0,9),(1,1,1,0,9)]

def stemRows_000 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_000
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 0 0 0 0 2
      (stemRows_000 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 0 0 0 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0018

def stemRows_001 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_001
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 0 0 0 1 3
      (stemRows_001 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 0 0 0 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0019

def stemRows_002 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_002
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 0 0 1 0 2
      (stemRows_002 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 0 0 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0020

def stemRows_003 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_003
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 0 0 1 1 3
      (stemRows_003 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 0 0 1 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0021

def stemRows_004 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,1,0,9)).map (prependEndpoint 4))

theorem stemCover_004
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 0 1 0 0 1
      (stemRows_004 outputs) := by
  apply prefix_cons_cover_of_edges 1 ([]++tail) []
    0 1 0 0 1 [(4,1,0)]
    (fun row => row∈stemRows_004 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0022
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
    PlainNodeCoverage ([1]++tail) [] 0 1 0 1 2
      (stemRows_005 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 0 1 0 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0023

def stemRows_006 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,1,0,9)).map (prependEndpoint 9)) ++ ((outputs (1,1,1,0,9)).map (prependEndpoint 14))

theorem stemCover_006
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 0 1 1 0 1
      (stemRows_006 outputs) := by
  apply prefix_cons_cover_of_edges 1 ([]++tail) []
    0 1 1 0 1 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_006 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0024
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
    PlainNodeCoverage ([1]++tail) [] 0 1 1 1 2
      (stemRows_007 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 0 1 1 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0025

def stemRows_008 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_008
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 1 0 0 0 2
      (stemRows_008 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 1 0 0 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0026

def stemRows_009 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_009
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 1 0 0 1 3
      (stemRows_009 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 1 0 0 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0027

def stemRows_010 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_010
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 1 0 1 0 2
      (stemRows_010 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 1 0 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0028

def stemRows_011 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_011
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 1 0 1 1 3
      (stemRows_011 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 1 0 1 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0029

def stemRows_012 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (0,1,0,0,9)).map (prependEndpoint 4)) ++ ((outputs (1,1,0,0,9)).map (prependEndpoint 9))

theorem stemCover_012
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 1 1 0 0 1
      (stemRows_012 outputs) := by
  apply prefix_cons_cover_of_edges 1 ([]++tail) []
    1 1 0 0 1 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_012 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0030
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
    PlainNodeCoverage ([1]++tail) [] 1 1 0 1 2
      (stemRows_013 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 1 1 0 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0031

def stemRows_014 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((outputs (1,1,0,0,9)).map (prependEndpoint 14))

theorem stemCover_014
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([1]++tail) [] 1 1 1 0 1
      (stemRows_014 outputs) := by
  apply prefix_cons_cover_of_edges 1 ([]++tail) []
    1 1 1 0 1 [(14,0,0)]
    (fun row => row∈stemRows_014 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0032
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
    PlainNodeCoverage ([1]++tail) [] 1 1 1 1 2
      (stemRows_015 outputs) := by
  exact empty_plain_node_coverage 1 ([]++tail) [] 1 1 1 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0033

def stemRows_016 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 1)) ++ ((stemRows_001 outputs).map (prependEndpoint 1))

theorem stemCover_016
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 0 0 0 8
      (stemRows_016 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 0 0 0 8 [(1,0,0),(1,0,1)]
    (fun row => row∈stemRows_016 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0037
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

def stemRows_017 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 5)) ++ ((stemRows_007 outputs).map (prependEndpoint 5))

theorem stemCover_017
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 0 0 1 9
      (stemRows_017 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 0 0 1 9 [(5,1,0),(5,1,1)]
    (fun row => row∈stemRows_017 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0041
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_006 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_006 outputs).map (prependEndpoint 5)) ++ ((stemRows_007 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_007 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_006 outputs).map (prependEndpoint 5)) ++ ((stemRows_007 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_018 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 11)) ++ ((stemRows_009 outputs).map (prependEndpoint 11))

theorem stemCover_018
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 0 1 0 8
      (stemRows_018 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 0 1 0 8 [(11,0,0),(11,0,1)]
    (fun row => row∈stemRows_018 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0044
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_008 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_008 outputs).map (prependEndpoint 11)) ++ ((stemRows_009 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_009 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_008 outputs).map (prependEndpoint 11)) ++ ((stemRows_009 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_019 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 15)) ++ ((stemRows_015 outputs).map (prependEndpoint 15))

theorem stemCover_019
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 0 1 1 9
      (stemRows_019 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 0 1 1 9 [(15,1,0),(15,1,1)]
    (fun row => row∈stemRows_019 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0047
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_014 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_014 outputs).map (prependEndpoint 15)) ++ ((stemRows_015 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_015 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_014 outputs).map (prependEndpoint 15)) ++ ((stemRows_015 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_020 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_000 outputs).map (prependEndpoint 1)) ++ ((stemRows_001 outputs).map (prependEndpoint 1))

theorem stemCover_020
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 1 0 0 7
      (stemRows_020 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 1 0 0 7 [(1,0,0),(1,0,1)]
    (fun row => row∈stemRows_020 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0050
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

def stemRows_021 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_006 outputs).map (prependEndpoint 5)) ++ ((stemRows_007 outputs).map (prependEndpoint 5))

theorem stemCover_021
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 1 0 1 8
      (stemRows_021 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 1 0 1 8 [(5,1,0),(5,1,1)]
    (fun row => row∈stemRows_021 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0053
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_006 outputs) := stemCover_006 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_006 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_006 outputs).map (prependEndpoint 5)) ++ ((stemRows_007 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_007 outputs) := stemCover_007 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_007 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_006 outputs).map (prependEndpoint 5)) ++ ((stemRows_007 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_022 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_008 outputs).map (prependEndpoint 11)) ++ ((stemRows_009 outputs).map (prependEndpoint 11))

theorem stemCover_022
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 1 1 0 7
      (stemRows_022 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 1 1 0 7 [(11,0,0),(11,0,1)]
    (fun row => row∈stemRows_022 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0056
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_008 outputs) := stemCover_008 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_008 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_008 outputs).map (prependEndpoint 11)) ++ ((stemRows_009 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_009 outputs) := stemCover_009 tail outputs hTail row hRow
    have hLift : prependEndpoint 11 row∈(stemRows_009 outputs).map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈((stemRows_008 outputs).map (prependEndpoint 11)) ++ ((stemRows_009 outputs).map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_023 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_014 outputs).map (prependEndpoint 15)) ++ ((stemRows_015 outputs).map (prependEndpoint 15))

theorem stemCover_023
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 0 1 1 1 8
      (stemRows_023 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    0 1 1 1 8 [(15,1,0),(15,1,1)]
    (fun row => row∈stemRows_023 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0059
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_014 outputs) := stemCover_014 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_014 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_014 outputs).map (prependEndpoint 15)) ++ ((stemRows_015 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_015 outputs) := stemCover_015 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_015 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_014 outputs).map (prependEndpoint 15)) ++ ((stemRows_015 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_024 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 0)) ++ ((stemRows_003 outputs).map (prependEndpoint 0))

theorem stemCover_024
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 0 0 0 8
      (stemRows_024 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 0 0 0 8 [(0,1,0),(0,1,1)]
    (fun row => row∈stemRows_024 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0063
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_002 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_002 outputs).map (prependEndpoint 0)) ++ ((stemRows_003 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_003 outputs) := stemCover_003 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_003 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_002 outputs).map (prependEndpoint 0)) ++ ((stemRows_003 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_025 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 5)) ++ ((stemRows_005 outputs).map (prependEndpoint 5))

theorem stemCover_025
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 0 0 1 9
      (stemRows_025 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 0 0 1 9 [(5,0,0),(5,0,1)]
    (fun row => row∈stemRows_025 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0067
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_004 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_004 outputs).map (prependEndpoint 5)) ++ ((stemRows_005 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_005 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_004 outputs).map (prependEndpoint 5)) ++ ((stemRows_005 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_026 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 10)) ++ ((stemRows_011 outputs).map (prependEndpoint 10))

theorem stemCover_026
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 0 1 0 8
      (stemRows_026 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 0 1 0 8 [(10,1,0),(10,1,1)]
    (fun row => row∈stemRows_026 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0071
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_010 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_010 outputs).map (prependEndpoint 10)) ++ ((stemRows_011 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_011 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_010 outputs).map (prependEndpoint 10)) ++ ((stemRows_011 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_027 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 15)) ++ ((stemRows_013 outputs).map (prependEndpoint 15))

theorem stemCover_027
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 0 1 1 9
      (stemRows_027 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 0 1 1 9 [(15,0,0),(15,0,1)]
    (fun row => row∈stemRows_027 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0075
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_012 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_012 outputs).map (prependEndpoint 15)) ++ ((stemRows_013 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_013 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_012 outputs).map (prependEndpoint 15)) ++ ((stemRows_013 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_028 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_002 outputs).map (prependEndpoint 0)) ++ ((stemRows_003 outputs).map (prependEndpoint 0))

theorem stemCover_028
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 1 0 0 7
      (stemRows_028 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 1 0 0 7 [(0,1,0),(0,1,1)]
    (fun row => row∈stemRows_028 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0078
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_002 outputs) := stemCover_002 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_002 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_002 outputs).map (prependEndpoint 0)) ++ ((stemRows_003 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_003 outputs) := stemCover_003 tail outputs hTail row hRow
    have hLift : prependEndpoint 0 row∈(stemRows_003 outputs).map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈((stemRows_002 outputs).map (prependEndpoint 0)) ++ ((stemRows_003 outputs).map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_029 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_004 outputs).map (prependEndpoint 5)) ++ ((stemRows_005 outputs).map (prependEndpoint 5))

theorem stemCover_029
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 1 0 1 8
      (stemRows_029 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 1 0 1 8 [(5,0,0),(5,0,1)]
    (fun row => row∈stemRows_029 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0081
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_004 outputs) := stemCover_004 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_004 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_004 outputs).map (prependEndpoint 5)) ++ ((stemRows_005 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_005 outputs) := stemCover_005 tail outputs hTail row hRow
    have hLift : prependEndpoint 5 row∈(stemRows_005 outputs).map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈((stemRows_004 outputs).map (prependEndpoint 5)) ++ ((stemRows_005 outputs).map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_030 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_010 outputs).map (prependEndpoint 10)) ++ ((stemRows_011 outputs).map (prependEndpoint 10))

theorem stemCover_030
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 1 1 0 7
      (stemRows_030 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 1 1 0 7 [(10,1,0),(10,1,1)]
    (fun row => row∈stemRows_030 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0084
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_010 outputs) := stemCover_010 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_010 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_010 outputs).map (prependEndpoint 10)) ++ ((stemRows_011 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_011 outputs) := stemCover_011 tail outputs hTail row hRow
    have hLift : prependEndpoint 10 row∈(stemRows_011 outputs).map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈((stemRows_010 outputs).map (prependEndpoint 10)) ++ ((stemRows_011 outputs).map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_031 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_012 outputs).map (prependEndpoint 15)) ++ ((stemRows_013 outputs).map (prependEndpoint 15))

theorem stemCover_031
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,1]++tail) [] 1 1 1 1 8
      (stemRows_031 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([1]++tail) []
    1 1 1 1 8 [(15,0,0),(15,0,1)]
    (fun row => row∈stemRows_031 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0087
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_012 outputs) := stemCover_012 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_012 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_012 outputs).map (prependEndpoint 15)) ++ ((stemRows_013 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_013 outputs) := stemCover_013 tail outputs hTail row hRow
    have hLift : prependEndpoint 15 row∈(stemRows_013 outputs).map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈((stemRows_012 outputs).map (prependEndpoint 15)) ++ ((stemRows_013 outputs).map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_032 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 4)) ++ ((stemRows_017 outputs).map (prependEndpoint 4))

theorem stemCover_032
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 0 0 0 0 7
      (stemRows_032 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    0 0 0 0 7 [(4,0,0),(4,0,1)]
    (fun row => row∈stemRows_032 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0261
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_016 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_016 outputs).map (prependEndpoint 4)) ++ ((stemRows_017 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_017 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_016 outputs).map (prependEndpoint 4)) ++ ((stemRows_017 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_033 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 8)) ++ ((stemRows_023 outputs).map (prependEndpoint 8))

theorem stemCover_033
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 0 0 0 1 8
      (stemRows_033 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    0 0 0 1 8 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_033 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0263
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_022 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_022 outputs).map (prependEndpoint 8)) ++ ((stemRows_023 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_023 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_022 outputs).map (prependEndpoint 8)) ++ ((stemRows_023 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_034 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_024 outputs).map (prependEndpoint 14)) ++ ((stemRows_025 outputs).map (prependEndpoint 14))

theorem stemCover_034
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 0 0 1 0 7
      (stemRows_034 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    0 0 1 0 7 [(14,0,0),(14,0,1)]
    (fun row => row∈stemRows_034 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0265
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_024 outputs) := stemCover_024 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_024 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_024 outputs).map (prependEndpoint 14)) ++ ((stemRows_025 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_025 outputs) := stemCover_025 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_025 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_024 outputs).map (prependEndpoint 14)) ++ ((stemRows_025 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_035 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_030 outputs).map (prependEndpoint 18)) ++ ((stemRows_031 outputs).map (prependEndpoint 18))

theorem stemCover_035
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 0 0 1 1 8
      (stemRows_035 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    0 0 1 1 8 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_035 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0267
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

def stemRows_036 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_016 outputs).map (prependEndpoint 4)) ++ ((stemRows_017 outputs).map (prependEndpoint 4))

theorem stemCover_036
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 0 1 0 0 6
      (stemRows_036 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    0 1 0 0 6 [(4,0,0),(4,0,1)]
    (fun row => row∈stemRows_036 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0268
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_016 outputs) := stemCover_016 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_016 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_016 outputs).map (prependEndpoint 4)) ++ ((stemRows_017 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_017 outputs) := stemCover_017 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_017 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_016 outputs).map (prependEndpoint 4)) ++ ((stemRows_017 outputs).map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_037 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_022 outputs).map (prependEndpoint 8)) ++ ((stemRows_023 outputs).map (prependEndpoint 8))

theorem stemCover_037
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 0 1 0 1 7
      (stemRows_037 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    0 1 0 1 7 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_037 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0270
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_022 outputs) := stemCover_022 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_022 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_022 outputs).map (prependEndpoint 8)) ++ ((stemRows_023 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_023 outputs) := stemCover_023 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_023 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_022 outputs).map (prependEndpoint 8)) ++ ((stemRows_023 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_038 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 3)) ++ ((stemRows_019 outputs).map (prependEndpoint 3))

theorem stemCover_038
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 0 0 0 7
      (stemRows_038 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 0 0 0 7 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_038 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0273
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

def stemRows_039 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 8)) ++ ((stemRows_021 outputs).map (prependEndpoint 8))

theorem stemCover_039
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 0 0 1 8
      (stemRows_039 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 0 0 1 8 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_039 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0275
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

def stemRows_040 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))

theorem stemCover_040
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 0 1 0 7
      (stemRows_040 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 0 1 0 7 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_040 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0277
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

def stemRows_041 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 18)) ++ ((stemRows_029 outputs).map (prependEndpoint 18))

theorem stemCover_041
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 0 1 1 8
      (stemRows_041 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 0 1 1 8 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_041 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0279
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_028 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_028 outputs).map (prependEndpoint 18)) ++ ((stemRows_029 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_029 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_028 outputs).map (prependEndpoint 18)) ++ ((stemRows_029 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_042 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_018 outputs).map (prependEndpoint 3)) ++ ((stemRows_019 outputs).map (prependEndpoint 3))

theorem stemCover_042
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 1 0 0 6
      (stemRows_042 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 1 0 0 6 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_042 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0280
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

def stemRows_043 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_020 outputs).map (prependEndpoint 8)) ++ ((stemRows_021 outputs).map (prependEndpoint 8))

theorem stemCover_043
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 1 0 1 7
      (stemRows_043 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 1 0 1 7 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_043 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0282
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

def stemRows_044 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_026 outputs).map (prependEndpoint 13)) ++ ((stemRows_027 outputs).map (prependEndpoint 13))

theorem stemCover_044
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 1 1 0 6
      (stemRows_044 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 1 1 0 6 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_044 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0283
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

def stemRows_045 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_028 outputs).map (prependEndpoint 18)) ++ ((stemRows_029 outputs).map (prependEndpoint 18))

theorem stemCover_045
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,10,1]++tail) [] 1 1 1 1 7
      (stemRows_045 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([10,1]++tail) []
    1 1 1 1 7 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_045 outputs) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0285
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_028 outputs) := stemCover_028 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_028 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_028 outputs).map (prependEndpoint 18)) ++ ((stemRows_029 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_029 outputs) := stemCover_029 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_029 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_028 outputs).map (prependEndpoint 18)) ++ ((stemRows_029 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_046 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 3)) ++ ((stemRows_035 outputs).map (prependEndpoint 3))

theorem stemCover_046
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 0 0 0 0 9
      (stemRows_046 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    0 0 0 0 9 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_046 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1247
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_034 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_034 outputs).map (prependEndpoint 3)) ++ ((stemRows_035 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_035 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_034 outputs).map (prependEndpoint 3)) ++ ((stemRows_035 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_047 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 13)) ++ ((stemRows_041 outputs).map (prependEndpoint 13))

theorem stemCover_047
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 0 0 1 0 9
      (stemRows_047 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    0 0 1 0 9 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_047 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1223
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_040 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_040 outputs).map (prependEndpoint 13)) ++ ((stemRows_041 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_041 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_040 outputs).map (prependEndpoint 13)) ++ ((stemRows_041 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_048 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_034 outputs).map (prependEndpoint 3)) ++ ((stemRows_035 outputs).map (prependEndpoint 3))

theorem stemCover_048
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 0 1 0 0 8
      (stemRows_048 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    0 1 0 0 8 [(3,1,0),(3,1,1)]
    (fun row => row∈stemRows_048 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1232
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_034 outputs) := stemCover_034 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_034 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_034 outputs).map (prependEndpoint 3)) ++ ((stemRows_035 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_035 outputs) := stemCover_035 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_035 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_034 outputs).map (prependEndpoint 3)) ++ ((stemRows_035 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_049 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_036 outputs).map (prependEndpoint 8)) ++ ((stemRows_037 outputs).map (prependEndpoint 8))

theorem stemCover_049
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 0 1 0 1 9
      (stemRows_049 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    0 1 0 1 9 [(8,0,0),(8,0,1)]
    (fun row => row∈stemRows_049 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1240
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_036 outputs) := stemCover_036 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_036 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_036 outputs).map (prependEndpoint 8)) ++ ((stemRows_037 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_037 outputs) := stemCover_037 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_037 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_036 outputs).map (prependEndpoint 8)) ++ ((stemRows_037 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_050 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_040 outputs).map (prependEndpoint 13)) ++ ((stemRows_041 outputs).map (prependEndpoint 13))

theorem stemCover_050
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 0 1 1 0 8
      (stemRows_050 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    0 1 1 0 8 [(13,1,0),(13,1,1)]
    (fun row => row∈stemRows_050 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1252
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_040 outputs) := stemCover_040 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_040 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_040 outputs).map (prependEndpoint 13)) ++ ((stemRows_041 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_041 outputs) := stemCover_041 tail outputs hTail row hRow
    have hLift : prependEndpoint 13 row∈(stemRows_041 outputs).map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈((stemRows_040 outputs).map (prependEndpoint 13)) ++ ((stemRows_041 outputs).map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_051 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_042 outputs).map (prependEndpoint 18)) ++ ((stemRows_043 outputs).map (prependEndpoint 18))

theorem stemCover_051
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 0 1 1 1 9
      (stemRows_051 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    0 1 1 1 9 [(18,0,0),(18,0,1)]
    (fun row => row∈stemRows_051 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1260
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

def stemRows_052 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_032 outputs).map (prependEndpoint 3)) ++ ((stemRows_033 outputs).map (prependEndpoint 3))

theorem stemCover_052
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 1 0 0 0 9
      (stemRows_052 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    1 0 0 0 9 [(3,0,0),(3,0,1)]
    (fun row => row∈stemRows_052 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1250
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_032 outputs) := stemCover_032 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_032 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_032 outputs).map (prependEndpoint 3)) ++ ((stemRows_033 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_033 outputs) := stemCover_033 tail outputs hTail row hRow
    have hLift : prependEndpoint 3 row∈(stemRows_033 outputs).map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈((stemRows_032 outputs).map (prependEndpoint 3)) ++ ((stemRows_033 outputs).map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_053 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))

theorem stemCover_053
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 1 0 1 0 9
      (stemRows_053 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    1 0 1 0 9 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_053 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1274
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

def stemRows_054 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_038 outputs).map (prependEndpoint 13)) ++ ((stemRows_039 outputs).map (prependEndpoint 13))

theorem stemCover_054
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 1 1 1 0 8
      (stemRows_054 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    1 1 1 0 8 [(13,0,0),(13,0,1)]
    (fun row => row∈stemRows_054 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1266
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

def stemRows_055 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_044 outputs).map (prependEndpoint 17)) ++ ((stemRows_045 outputs).map (prependEndpoint 17))

theorem stemCover_055
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([16,15,10,1]++tail) [] 1 1 1 1 9
      (stemRows_055 outputs) := by
  apply prefix_cons_cover_of_edges 16 ([15,10,1]++tail) []
    1 1 1 1 9 [(17,1,0),(17,1,1)]
    (fun row => row∈stemRows_055 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1269
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_044 outputs) := stemCover_044 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_044 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_044 outputs).map (prependEndpoint 17)) ++ ((stemRows_045 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_045 outputs) := stemCover_045 tail outputs hTail row hRow
    have hLift : prependEndpoint 17 row∈(stemRows_045 outputs).map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈((stemRows_044 outputs).map (prependEndpoint 17)) ++ ((stemRows_045 outputs).map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_056 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_047 outputs).map (prependEndpoint 4))

theorem stemCover_056
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 0 0 0 6
      (stemRows_056 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    0 0 0 0 6 [(4,1,0)]
    (fun row => row∈stemRows_056 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1224
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_047 outputs) := stemCover_047 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_047 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_047 outputs).map (prependEndpoint 4))
    exact hLift

def stemRows_057 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_048 outputs).map (prependEndpoint 9)) ++ ((stemRows_049 outputs).map (prependEndpoint 9))

theorem stemCover_057
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 0 0 1 7
      (stemRows_057 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    0 0 0 1 7 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_057 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1241
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_048 outputs) := stemCover_048 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_048 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_048 outputs).map (prependEndpoint 9)) ++ ((stemRows_049 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_049 outputs) := stemCover_049 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_049 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_048 outputs).map (prependEndpoint 9)) ++ ((stemRows_049 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_058 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_047 outputs).map (prependEndpoint 9)) ++ ((stemRows_053 outputs).map (prependEndpoint 14))

theorem stemCover_058
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 0 1 0 6
      (stemRows_058 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    0 0 1 0 6 [(9,1,0),(14,1,0)]
    (fun row => row∈stemRows_058 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1275
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_047 outputs) := stemCover_047 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_047 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_047 outputs).map (prependEndpoint 9)) ++ ((stemRows_053 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_053 outputs) := stemCover_053 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_053 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_047 outputs).map (prependEndpoint 9)) ++ ((stemRows_053 outputs).map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_059 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_059
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 0 1 1 7
      (stemRows_059 outputs) := by
  exact empty_plain_node_coverage 15 ([16,15,10,1]++tail) [] 0 0 1 1 7 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1276

def stemRows_060 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_060
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 1 0 0 5
      (stemRows_060 outputs) := by
  exact empty_plain_node_coverage 15 ([16,15,10,1]++tail) [] 0 1 0 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1278

def stemRows_061 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_048 outputs).map (prependEndpoint 9)) ++ ((stemRows_049 outputs).map (prependEndpoint 9))

theorem stemCover_061
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 1 0 1 6
      (stemRows_061 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    0 1 0 1 6 [(9,0,0),(9,0,1)]
    (fun row => row∈stemRows_061 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1279
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_048 outputs) := stemCover_048 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_048 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_048 outputs).map (prependEndpoint 9)) ++ ((stemRows_049 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_049 outputs) := stemCover_049 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_049 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_048 outputs).map (prependEndpoint 9)) ++ ((stemRows_049 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_062 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_062
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 1 1 0 5
      (stemRows_062 outputs) := by
  exact empty_plain_node_coverage 15 ([16,15,10,1]++tail) [] 0 1 1 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1243

def stemRows_063 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_063
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 0 1 1 1 6
      (stemRows_063 outputs) := by
  exact empty_plain_node_coverage 15 ([16,15,10,1]++tail) [] 0 1 1 1 6 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1244

def stemRows_064 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_046 outputs).map (prependEndpoint 4)) ++ ((stemRows_052 outputs).map (prependEndpoint 9))

theorem stemCover_064
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 0 0 0 6
      (stemRows_064 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    1 0 0 0 6 [(4,0,0),(9,0,0)]
    (fun row => row∈stemRows_064 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1251
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_046 outputs) := stemCover_046 tail outputs hTail row hRow
    have hLift : prependEndpoint 4 row∈(stemRows_046 outputs).map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈((stemRows_046 outputs).map (prependEndpoint 4)) ++ ((stemRows_052 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_052 outputs) := stemCover_052 tail outputs hTail row hRow
    have hLift : prependEndpoint 9 row∈(stemRows_052 outputs).map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈((stemRows_046 outputs).map (prependEndpoint 4)) ++ ((stemRows_052 outputs).map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_065 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_050 outputs).map (prependEndpoint 8)) ++ ((stemRows_051 outputs).map (prependEndpoint 8))

theorem stemCover_065
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 0 0 1 7
      (stemRows_065 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    1 0 0 1 7 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_065 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1261
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_050 outputs) := stemCover_050 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_050 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_050 outputs).map (prependEndpoint 8)) ++ ((stemRows_051 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_051 outputs) := stemCover_051 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_051 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_050 outputs).map (prependEndpoint 8)) ++ ((stemRows_051 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_066 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_052 outputs).map (prependEndpoint 14))

theorem stemCover_066
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 0 1 0 6
      (stemRows_066 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    1 0 1 0 6 [(14,0,0)]
    (fun row => row∈stemRows_066 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1282
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈(stemRows_052 outputs) := stemCover_052 tail outputs hTail row hRow
    have hLift : prependEndpoint 14 row∈(stemRows_052 outputs).map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈((stemRows_052 outputs).map (prependEndpoint 14))
    exact hLift

def stemRows_067 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_054 outputs).map (prependEndpoint 18)) ++ ((stemRows_055 outputs).map (prependEndpoint 18))

theorem stemCover_067
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 0 1 1 7
      (stemRows_067 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    1 0 1 1 7 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_067 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1283
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_054 outputs) := stemCover_054 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_054 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_054 outputs).map (prependEndpoint 18)) ++ ((stemRows_055 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_055 outputs) := stemCover_055 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_055 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_054 outputs).map (prependEndpoint 18)) ++ ((stemRows_055 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_068 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_068
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 1 0 0 5
      (stemRows_068 outputs) := by
  exact empty_plain_node_coverage 15 ([16,15,10,1]++tail) [] 1 1 0 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1285

def stemRows_069 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_050 outputs).map (prependEndpoint 8)) ++ ((stemRows_051 outputs).map (prependEndpoint 8))

theorem stemCover_069
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 1 0 1 6
      (stemRows_069 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    1 1 0 1 6 [(8,1,0),(8,1,1)]
    (fun row => row∈stemRows_069 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1286
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_050 outputs) := stemCover_050 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_050 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_050 outputs).map (prependEndpoint 8)) ++ ((stemRows_051 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_051 outputs) := stemCover_051 tail outputs hTail row hRow
    have hLift : prependEndpoint 8 row∈(stemRows_051 outputs).map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈((stemRows_050 outputs).map (prependEndpoint 8)) ++ ((stemRows_051 outputs).map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_070 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  []

theorem stemCover_070
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 1 1 0 5
      (stemRows_070 outputs) := by
  exact empty_plain_node_coverage 15 ([16,15,10,1]++tail) [] 1 1 1 0 5 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1263

def stemRows_071 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_054 outputs).map (prependEndpoint 18)) ++ ((stemRows_055 outputs).map (prependEndpoint 18))

theorem stemCover_071
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([15,16,15,10,1]++tail) [] 1 1 1 1 6
      (stemRows_071 outputs) := by
  apply prefix_cons_cover_of_edges 15 ([16,15,10,1]++tail) []
    1 1 1 1 6 [(18,1,0),(18,1,1)]
    (fun row => row∈stemRows_071 outputs) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1270
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈(stemRows_054 outputs) := stemCover_054 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_054 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_054 outputs).map (prependEndpoint 18)) ++ ((stemRows_055 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈(stemRows_055 outputs) := stemCover_055 tail outputs hTail row hRow
    have hLift : prependEndpoint 18 row∈(stemRows_055 outputs).map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈((stemRows_054 outputs).map (prependEndpoint 18)) ++ ((stemRows_055 outputs).map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def stemRows_072 (outputs : TailPortState → List EndpointRow) : List EndpointRow :=
  ((stemRows_056 outputs).map (prependEndpoint 3)) ++ ((stemRows_057 outputs).map (prependEndpoint 3))

theorem stemCover_072
    (tail : List Nat) (outputs : TailPortState → List EndpointRow)
    (hTail : SavedTailCoverage tail familyTailStates outputs) :
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 0 0 0 0 4
      (stemRows_072 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 0 0 0 1 5
      (stemRows_073 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 0 1 1 0 3
      (stemRows_074 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 0 1 1 1 4
      (stemRows_075 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 1 0 0 0 4
      (stemRows_076 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 1 0 0 1 5
      (stemRows_077 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 1 1 1 0 3
      (stemRows_078 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([10,15,16,15,10,1]++tail) [] 1 1 1 1 4
      (stemRows_079 outputs) := by
  apply prefix_cons_cover_of_edges 10 ([15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([12,10,15,16,15,10,1]++tail) [] 0 0 0 0 8
      (stemRows_080 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([12,10,15,16,15,10,1]++tail) [] 0 0 0 1 9
      (stemRows_081 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([12,10,15,16,15,10,1]++tail) [] 0 1 1 0 7
      (stemRows_082 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([12,10,15,16,15,10,1]++tail) [] 0 1 1 1 8
      (stemRows_083 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([10,15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([12,12,10,15,16,15,10,1]++tail) [] 0 1 0 0 3
      (stemRows_084 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([12,10,15,16,15,10,1]++tail) []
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
    PlainNodeCoverage ([12,12,10,15,16,15,10,1]++tail) [] 0 1 0 1 4
      (stemRows_085 outputs) := by
  apply prefix_cons_cover_of_edges 12 ([12,10,15,16,15,10,1]++tail) []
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

def case7255Word : List Nat := [12,12,10,15,16,15,10,1,10,10]
def case7255TerminalRows : List EndpointRow := [([4,6,13,9,3,4,5,9,10,4],0,1),([4,6,13,9,3,4,5,9,10,9],0,1),([4,6,13,9,3,4,5,14,9,14],0,1),([8,12,7,9,8,4,5,9,10,4],0,1),([8,12,7,9,8,4,5,9,10,9],0,1)]

def case7255TailRows : TailPortState → List EndpointRow
  | (0,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0183
  | (0,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0184
  | (1,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0185
  | (1,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0186
  | _ => []

theorem case7255_tail_coverage :
    SavedTailCoverage [10,10] familyTailStates case7255TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0183
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0184
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0185
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0186

def case7255RawRows : List EndpointRow :=
  stemRows_084 case7255TailRows++stemRows_085 case7255TailRows

theorem case7255_saved_terminal_filter :
    case7255RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case7255TerminalRows := by
  decide

theorem case7255_terminal_cover :
    ClosingTerminalCover case7255Word [] case7255TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case7255Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case7255Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case7255Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case7255RawRows := by
    change row∈stemRows_084 case7255TailRows++stemRows_085 case7255TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_084 [10,10] case7255TailRows case7255_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_085 [10,10] case7255TailRows case7255_tail_coverage row hOne))
  have hKeep : row∈case7255RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case7255_saved_terminal_filter] at hKeep
  exact hKeep

theorem case7255_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case7255TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case7255TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl <;> decide

theorem case7255_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case7255Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case7255Word n 0
    case7255TerminalRows hWhole (by decide) hTake
    case7255_terminal_cover case7255_terminal_rows_force_source

theorem case7255_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case7255Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case7255Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case7255Word n
    0 1 image case7255TerminalRows hWhole (by decide) hTake
    case7255_terminal_cover case7255_terminal_rows_force_source hOriginal (by decide)

def case8167Word : List Nat := [12,12,10,15,16,15,10,1,11,11]
def case8167TerminalRows : List EndpointRow := [([4,6,13,9,3,4,5,9,10,14],0,1),([4,6,13,9,3,4,5,14,10,4],0,1),([4,6,13,9,3,4,5,14,10,9],0,1),([4,6,13,9,3,8,15,14,0,4],1,1)]

def case8167TailRows : TailPortState → List EndpointRow
  | (0,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0203
  | (0,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0204
  | (1,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0205
  | (1,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0206
  | _ => []

theorem case8167_tail_coverage :
    SavedTailCoverage [11,11] familyTailStates case8167TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0203
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0204
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0205
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0206

def case8167RawRows : List EndpointRow :=
  stemRows_084 case8167TailRows++stemRows_085 case8167TailRows

theorem case8167_saved_terminal_filter :
    case8167RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case8167TerminalRows := by
  decide

theorem case8167_terminal_cover :
    ClosingTerminalCover case8167Word [] case8167TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case8167Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case8167Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case8167Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case8167RawRows := by
    change row∈stemRows_084 case8167TailRows++stemRows_085 case8167TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_084 [11,11] case8167TailRows case8167_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_085 [11,11] case8167TailRows case8167_tail_coverage row hOne))
  have hKeep : row∈case8167RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case8167_saved_terminal_filter] at hKeep
  exact hKeep

theorem case8167_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case8167TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case8167TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl <;> decide

theorem case8167_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case8167Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case8167Word n 0
    case8167TerminalRows hWhole (by decide) hTake
    case8167_terminal_cover case8167_terminal_rows_force_source

theorem case8167_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case8167Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case8167Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case8167Word n
    0 1 image case8167TerminalRows hWhole (by decide) hTake
    case8167_terminal_cover case8167_terminal_rows_force_source hOriginal (by decide)

def case10954Word : List Nat := [12,12,10,15,16,15,10,1,15,15]
def case10954TerminalRows : List EndpointRow := [([4,6,13,9,3,4,5,9,12,14],0,1),([4,6,13,9,3,4,5,14,12,4],0,1),([4,6,13,9,3,4,5,14,12,9],0,1),([4,6,13,9,3,8,15,14,2,4],1,1),([8,12,7,9,8,4,5,9,12,14],0,1)]

def case10954TailRows : TailPortState → List EndpointRow
  | (0,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0227
  | (0,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0228
  | (1,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0229
  | (1,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0230
  | _ => []

theorem case10954_tail_coverage :
    SavedTailCoverage [15,15] familyTailStates case10954TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0227
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0228
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0229
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0230

def case10954RawRows : List EndpointRow :=
  stemRows_084 case10954TailRows++stemRows_085 case10954TailRows

theorem case10954_saved_terminal_filter :
    case10954RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case10954TerminalRows := by
  decide

theorem case10954_terminal_cover :
    ClosingTerminalCover case10954Word [] case10954TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case10954Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case10954Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case10954Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case10954RawRows := by
    change row∈stemRows_084 case10954TailRows++stemRows_085 case10954TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_084 [15,15] case10954TailRows case10954_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_085 [15,15] case10954TailRows case10954_tail_coverage row hOne))
  have hKeep : row∈case10954RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case10954_saved_terminal_filter] at hKeep
  exact hKeep

theorem case10954_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case10954TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case10954TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl <;> decide

theorem case10954_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case10954Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case10954Word n 0
    case10954TerminalRows hWhole (by decide) hTake
    case10954_terminal_cover case10954_terminal_rows_force_source

theorem case10954_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case10954Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case10954Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case10954Word n
    0 1 image case10954TerminalRows hWhole (by decide) hTake
    case10954_terminal_cover case10954_terminal_rows_force_source hOriginal (by decide)

def case11381Word : List Nat := [12,12,10,15,16,15,10,1,16,16]
def case11381TerminalRows : List EndpointRow := [([4,6,13,9,3,4,5,9,13,4],0,1),([4,6,13,9,3,4,5,9,13,9],0,1),([4,6,13,9,3,4,5,14,12,14],0,1),([4,6,13,9,3,8,15,14,2,9],1,1),([4,6,13,9,3,8,15,14,2,14],1,1),([4,6,13,8,13,13,15,9,2,9],1,1),([4,6,13,8,13,13,15,9,2,14],1,1),([8,12,7,9,8,4,5,9,13,9],0,1)]

def case11381TailRows : TailPortState → List EndpointRow
  | (0,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0231
  | (0,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0232
  | (1,1,0,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0233
  | (1,1,1,0,9) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0234
  | _ => []

theorem case11381_tail_coverage :
    SavedTailCoverage [16,16] familyTailStates case11381TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0231
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0232
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0233
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0234

def case11381RawRows : List EndpointRow :=
  stemRows_084 case11381TailRows++stemRows_085 case11381TailRows

theorem case11381_saved_terminal_filter :
    case11381RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case11381TerminalRows := by
  decide

theorem case11381_terminal_cover :
    ClosingTerminalCover case11381Word [] case11381TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case11381Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case11381Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case11381Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case11381RawRows := by
    change row∈stemRows_084 case11381TailRows++stemRows_085 case11381TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_084 [16,16] case11381TailRows case11381_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_085 [16,16] case11381TailRows case11381_tail_coverage row hOne))
  have hKeep : row∈case11381RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case11381_saved_terminal_filter] at hKeep
  exact hKeep

theorem case11381_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case11381TerminalRows) :
    ClosingRowForcesSource row 0 := by
  simp only [case11381TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem case11381_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11381Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  exact closing_ten_original_source_from_finite_rows Q B case11381Word n 0
    case11381TerminalRows hWhole (by decide) hTake
    case11381_terminal_cover case11381_terminal_rows_force_source

theorem case11381_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case11381Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case11381Word,1,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case11381Word n
    0 1 image case11381TerminalRows hWhole (by decide) hTake
    case11381_terminal_cover case11381_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily06
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_007
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_015
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_023
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_031
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_039
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_047
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_055
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_057
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_058
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_059
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_060
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_061
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_062
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_063
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_064
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_065
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_066
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_067
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_068
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_069
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_070
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_071
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_072
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_073
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_074
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_075
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_076
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_077
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_078
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_079
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_080
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_081
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_082
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_083
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_084
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.stemCover_085
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case7255_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case7255_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case7255_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case7255_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case7255_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case7255_actual_original_forbidden_row
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case8167_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case8167_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case8167_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case8167_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case8167_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case8167_actual_original_forbidden_row
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case10954_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case10954_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case10954_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case10954_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case10954_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case10954_actual_original_forbidden_row
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case11381_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case11381_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case11381_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case11381_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case11381_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily06.case11381_actual_original_forbidden_row
