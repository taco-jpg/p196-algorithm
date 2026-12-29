import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal05

/-! Shared exact two-cell suffix coverage from recorded children.
Every source/image endpoint remains in the returned row.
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
namespace ClosingSavedEndpointRestrictionTail01

def tailRows_0000 : List EndpointRow := [([],0,1)]

theorem tailCover_0000 :
    PlainNodeCoverage [] [] 0 0 0 1 0 tailRows_0000 := by
  apply plain_node_nil [] 0 0 0 1 0 tailRows_0000
  change ([],0,1)∈[([],0,1)]
  exact List.mem_cons.mpr (Or.inl rfl)

def tailRows_0001 : List EndpointRow := [([],1,1)]

theorem tailCover_0001 :
    PlainNodeCoverage [] [] 0 0 1 1 0 tailRows_0001 := by
  apply plain_node_nil [] 0 0 1 1 0 tailRows_0001
  change ([],1,1)∈[([],1,1)]
  exact List.mem_cons.mpr (Or.inl rfl)

def tailRows_0002 : List EndpointRow := [([],0,0)]

theorem tailCover_0002 :
    PlainNodeCoverage [] [] 0 1 0 0 9 tailRows_0002 := by
  apply plain_node_nil [] 0 1 0 0 9 tailRows_0002
  change ([],0,0)∈[([],0,0)]
  exact List.mem_cons.mpr (Or.inl rfl)

def tailRows_0003 : List EndpointRow := [([],0,1)]

theorem tailCover_0003 :
    PlainNodeCoverage [] [] 1 0 0 1 0 tailRows_0003 := by
  apply plain_node_nil [] 1 0 0 1 0 tailRows_0003
  change ([],0,1)∈[([],0,1)]
  exact List.mem_cons.mpr (Or.inl rfl)

def tailRows_0004 : List EndpointRow := [([],1,1)]

theorem tailCover_0004 :
    PlainNodeCoverage [] [] 1 0 1 1 0 tailRows_0004 := by
  apply plain_node_nil [] 1 0 1 1 0 tailRows_0004
  change ([],1,1)∈[([],1,1)]
  exact List.mem_cons.mpr (Or.inl rfl)

def tailRows_0005 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))

theorem tailCover_0005 :
    PlainNodeCoverage [0] [] 1 1 0 0 0 tailRows_0005 := by
  apply prefix_cons_cover_of_edges 0 [] []
    1 1 0 0 0 [(4,0,0),(9,0,0)]
    (fun row => row∈tailRows_0005) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0014
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0002 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0006 : List EndpointRow := []

theorem tailCover_0006 :
    PlainNodeCoverage [0] [] 1 1 0 1 1 tailRows_0006 := by
  exact empty_plain_node_coverage 0 [] [] 1 1 0 1 1 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0016

def tailRows_0007 : List EndpointRow := []

theorem tailCover_0007 :
    PlainNodeCoverage [1] [] 0 0 0 0 2 tailRows_0007 := by
  exact empty_plain_node_coverage 1 [] [] 0 0 0 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0018

def tailRows_0008 : List EndpointRow := []

theorem tailCover_0008 :
    PlainNodeCoverage [1] [] 0 0 0 1 3 tailRows_0008 := by
  exact empty_plain_node_coverage 1 [] [] 0 0 0 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0019

def tailRows_0009 : List EndpointRow := []

theorem tailCover_0009 :
    PlainNodeCoverage [1] [] 0 0 1 0 2 tailRows_0009 := by
  exact empty_plain_node_coverage 1 [] [] 0 0 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0020

def tailRows_0010 : List EndpointRow := []

theorem tailCover_0010 :
    PlainNodeCoverage [1] [] 0 0 1 1 3 tailRows_0010 := by
  exact empty_plain_node_coverage 1 [] [] 0 0 1 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0021

def tailRows_0011 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))

theorem tailCover_0011 :
    PlainNodeCoverage [1] [] 0 1 0 0 1 tailRows_0011 := by
  apply prefix_cons_cover_of_edges 1 [] []
    0 1 0 0 1 [(4,1,0)]
    (fun row => row∈tailRows_0011) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0022
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))
    exact hLift

def tailRows_0012 : List EndpointRow := []

theorem tailCover_0012 :
    PlainNodeCoverage [1] [] 0 1 0 1 2 tailRows_0012 := by
  exact empty_plain_node_coverage 1 [] [] 0 1 0 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0023

def tailRows_0013 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))

theorem tailCover_0013 :
    PlainNodeCoverage [1] [] 0 1 1 0 1 tailRows_0013 := by
  apply prefix_cons_cover_of_edges 1 [] []
    0 1 1 0 1 [(9,1,0),(14,1,0)]
    (fun row => row∈tailRows_0013) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0024
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_155 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0014 : List EndpointRow := []

theorem tailCover_0014 :
    PlainNodeCoverage [1] [] 0 1 1 1 2 tailRows_0014 := by
  exact empty_plain_node_coverage 1 [] [] 0 1 1 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0025

def tailRows_0015 : List EndpointRow := []

theorem tailCover_0015 :
    PlainNodeCoverage [1] [] 1 0 0 0 2 tailRows_0015 := by
  exact empty_plain_node_coverage 1 [] [] 1 0 0 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0026

def tailRows_0016 : List EndpointRow := []

theorem tailCover_0016 :
    PlainNodeCoverage [1] [] 1 0 0 1 3 tailRows_0016 := by
  exact empty_plain_node_coverage 1 [] [] 1 0 0 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0027

def tailRows_0017 : List EndpointRow := []

theorem tailCover_0017 :
    PlainNodeCoverage [1] [] 1 0 1 0 2 tailRows_0017 := by
  exact empty_plain_node_coverage 1 [] [] 1 0 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0028

def tailRows_0018 : List EndpointRow := []

theorem tailCover_0018 :
    PlainNodeCoverage [1] [] 1 0 1 1 3 tailRows_0018 := by
  exact empty_plain_node_coverage 1 [] [] 1 0 1 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0029

def tailRows_0019 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))

theorem tailCover_0019 :
    PlainNodeCoverage [1] [] 1 1 0 0 1 tailRows_0019 := by
  apply prefix_cons_cover_of_edges 1 [] []
    1 1 0 0 1 [(4,0,0),(9,0,0)]
    (fun row => row∈tailRows_0019) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0030
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0002 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0020 : List EndpointRow := []

theorem tailCover_0020 :
    PlainNodeCoverage [1] [] 1 1 0 1 2 tailRows_0020 := by
  exact empty_plain_node_coverage 1 [] [] 1 1 0 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0031

def tailRows_0021 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))

theorem tailCover_0021 :
    PlainNodeCoverage [1] [] 1 1 1 0 1 tailRows_0021 := by
  apply prefix_cons_cover_of_edges 1 [] []
    1 1 1 0 1 [(14,0,0)]
    (fun row => row∈tailRows_0021) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0032
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))
    exact hLift

def tailRows_0022 : List EndpointRow := []

theorem tailCover_0022 :
    PlainNodeCoverage [1] [] 1 1 1 1 2 tailRows_0022 := by
  exact empty_plain_node_coverage 1 [] [] 1 1 1 1 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0033

def tailRows_0023 : List EndpointRow := []

theorem tailCover_0023 :
    PlainNodeCoverage [10] [] 0 0 0 0 0 tailRows_0023 := by
  exact empty_plain_node_coverage 10 [] [] 0 0 0 0 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0034

def tailRows_0024 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0024 :
    PlainNodeCoverage [10] [] 0 0 0 1 1 tailRows_0024 := by
  apply prefix_cons_cover_of_edges 10 [] []
    0 0 0 1 1 [(4,1,1)]
    (fun row => row∈tailRows_0024) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0038
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0025 : List EndpointRow := []

theorem tailCover_0025 :
    PlainNodeCoverage [10] [] 1 0 0 0 0 tailRows_0025 := by
  exact empty_plain_node_coverage 10 [] [] 1 0 0 0 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0060

def tailRows_0026 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0026 :
    PlainNodeCoverage [10] [] 1 0 0 1 1 tailRows_0026 := by
  apply prefix_cons_cover_of_edges 10 [] []
    1 0 0 1 1 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0026) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0064
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0027 : List EndpointRow := []

theorem tailCover_0027 :
    PlainNodeCoverage [10] [] 1 0 1 0 0 tailRows_0027 := by
  exact empty_plain_node_coverage 10 [] [] 1 0 1 0 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0068

def tailRows_0028 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0028 :
    PlainNodeCoverage [10] [] 1 0 1 1 1 tailRows_0028 := by
  apply prefix_cons_cover_of_edges 10 [] []
    1 0 1 1 1 [(14,0,1)]
    (fun row => row∈tailRows_0028) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0072
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0029 : List EndpointRow := []

theorem tailCover_0029 :
    PlainNodeCoverage [11] [] 0 0 0 0 1 tailRows_0029 := by
  exact empty_plain_node_coverage 11 [] [] 0 0 0 0 1 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0088

def tailRows_0030 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0030 :
    PlainNodeCoverage [11] [] 0 0 0 1 2 tailRows_0030 := by
  apply prefix_cons_cover_of_edges 11 [] []
    0 0 0 1 2 [(4,1,1)]
    (fun row => row∈tailRows_0030) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0091
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0031 : List EndpointRow := []

theorem tailCover_0031 :
    PlainNodeCoverage [11] [] 0 0 1 0 1 tailRows_0031 := by
  exact empty_plain_node_coverage 11 [] [] 0 0 1 0 1 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0094

def tailRows_0032 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0032 :
    PlainNodeCoverage [11] [] 0 0 1 1 2 tailRows_0032 := by
  apply prefix_cons_cover_of_edges 11 [] []
    0 0 1 1 2 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0032) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0097
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0033 : List EndpointRow := []

theorem tailCover_0033 :
    PlainNodeCoverage [11] [] 1 0 0 0 1 tailRows_0033 := by
  exact empty_plain_node_coverage 11 [] [] 1 0 0 0 1 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0110

def tailRows_0034 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0034 :
    PlainNodeCoverage [11] [] 1 0 0 1 2 tailRows_0034 := by
  apply prefix_cons_cover_of_edges 11 [] []
    1 0 0 1 2 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0034) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0112
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0035 : List EndpointRow := []

theorem tailCover_0035 :
    PlainNodeCoverage [11] [] 1 0 1 0 1 tailRows_0035 := by
  exact empty_plain_node_coverage 11 [] [] 1 0 1 0 1 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0114

def tailRows_0036 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0036 :
    PlainNodeCoverage [11] [] 1 0 1 1 2 tailRows_0036 := by
  apply prefix_cons_cover_of_edges 11 [] []
    1 0 1 1 2 [(14,0,1)]
    (fun row => row∈tailRows_0036) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0117
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0037 : List EndpointRow := []

theorem tailCover_0037 :
    PlainNodeCoverage [12] [] 0 0 0 0 2 tailRows_0037 := by
  exact empty_plain_node_coverage 12 [] [] 0 0 0 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0128

def tailRows_0038 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0038 :
    PlainNodeCoverage [12] [] 0 0 0 1 3 tailRows_0038 := by
  apply prefix_cons_cover_of_edges 12 [] []
    0 0 0 1 3 [(4,1,1)]
    (fun row => row∈tailRows_0038) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0132
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0039 : List EndpointRow := []

theorem tailCover_0039 :
    PlainNodeCoverage [12] [] 0 0 1 0 2 tailRows_0039 := by
  exact empty_plain_node_coverage 12 [] [] 0 0 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0135

def tailRows_0040 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0040 :
    PlainNodeCoverage [12] [] 0 0 1 1 3 tailRows_0040 := by
  apply prefix_cons_cover_of_edges 12 [] []
    0 0 1 1 3 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0040) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0140
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0041 : List EndpointRow := []

theorem tailCover_0041 :
    PlainNodeCoverage [12] [] 1 0 0 0 2 tailRows_0041 := by
  exact empty_plain_node_coverage 12 [] [] 1 0 0 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0160

def tailRows_0042 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0042 :
    PlainNodeCoverage [12] [] 1 0 0 1 3 tailRows_0042 := by
  apply prefix_cons_cover_of_edges 12 [] []
    1 0 0 1 3 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0042) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0164
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0043 : List EndpointRow := []

theorem tailCover_0043 :
    PlainNodeCoverage [12] [] 1 0 1 0 2 tailRows_0043 := by
  exact empty_plain_node_coverage 12 [] [] 1 0 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0167

def tailRows_0044 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0044 :
    PlainNodeCoverage [12] [] 1 0 1 1 3 tailRows_0044 := by
  apply prefix_cons_cover_of_edges 12 [] []
    1 0 1 1 3 [(14,0,1)]
    (fun row => row∈tailRows_0044) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0172
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0045 : List EndpointRow := []

theorem tailCover_0045 :
    PlainNodeCoverage [13] [] 0 0 0 0 3 tailRows_0045 := by
  exact empty_plain_node_coverage 13 [] [] 0 0 0 0 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0192

def tailRows_0046 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0046 :
    PlainNodeCoverage [13] [] 0 0 0 1 4 tailRows_0046 := by
  apply prefix_cons_cover_of_edges 13 [] []
    0 0 0 1 4 [(4,1,1)]
    (fun row => row∈tailRows_0046) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0195
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0047 : List EndpointRow := []

theorem tailCover_0047 :
    PlainNodeCoverage [13] [] 0 0 1 0 3 tailRows_0047 := by
  exact empty_plain_node_coverage 13 [] [] 0 0 1 0 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0198

def tailRows_0048 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0048 :
    PlainNodeCoverage [13] [] 0 0 1 1 4 tailRows_0048 := by
  apply prefix_cons_cover_of_edges 13 [] []
    0 0 1 1 4 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0048) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0200
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0049 : List EndpointRow := []

theorem tailCover_0049 :
    PlainNodeCoverage [13] [] 0 1 0 0 2 tailRows_0049 := by
  exact empty_plain_node_coverage 13 [] [] 0 1 0 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0202

def tailRows_0050 : List EndpointRow := []

theorem tailCover_0050 :
    PlainNodeCoverage [13] [] 0 1 0 1 3 tailRows_0050 := by
  exact empty_plain_node_coverage 13 [] [] 0 1 0 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0206

def tailRows_0051 : List EndpointRow := []

theorem tailCover_0051 :
    PlainNodeCoverage [13] [] 0 1 1 0 2 tailRows_0051 := by
  exact empty_plain_node_coverage 13 [] [] 0 1 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0209

def tailRows_0052 : List EndpointRow := []

theorem tailCover_0052 :
    PlainNodeCoverage [13] [] 0 1 1 1 3 tailRows_0052 := by
  exact empty_plain_node_coverage 13 [] [] 0 1 1 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0213

def tailRows_0053 : List EndpointRow := []

theorem tailCover_0053 :
    PlainNodeCoverage [13] [] 1 0 0 0 3 tailRows_0053 := by
  exact empty_plain_node_coverage 13 [] [] 1 0 0 0 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0216

def tailRows_0054 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0054 :
    PlainNodeCoverage [13] [] 1 0 0 1 4 tailRows_0054 := by
  apply prefix_cons_cover_of_edges 13 [] []
    1 0 0 1 4 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0054) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0218
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0055 : List EndpointRow := []

theorem tailCover_0055 :
    PlainNodeCoverage [13] [] 1 0 1 0 3 tailRows_0055 := by
  exact empty_plain_node_coverage 13 [] [] 1 0 1 0 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0220

def tailRows_0056 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0056 :
    PlainNodeCoverage [13] [] 1 0 1 1 4 tailRows_0056 := by
  apply prefix_cons_cover_of_edges 13 [] []
    1 0 1 1 4 [(14,0,1)]
    (fun row => row∈tailRows_0056) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0222
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0057 : List EndpointRow := []

theorem tailCover_0057 :
    PlainNodeCoverage [13] [] 1 1 1 0 2 tailRows_0057 := by
  exact empty_plain_node_coverage 13 [] [] 1 1 1 0 2 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0227

def tailRows_0058 : List EndpointRow := []

theorem tailCover_0058 :
    PlainNodeCoverage [13] [] 1 1 1 1 3 tailRows_0058 := by
  exact empty_plain_node_coverage 13 [] [] 1 1 1 1 3 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0230

def tailRows_0059 : List EndpointRow := []

theorem tailCover_0059 :
    PlainNodeCoverage [14] [] 0 0 0 0 4 tailRows_0059 := by
  exact empty_plain_node_coverage 14 [] [] 0 0 0 0 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0232

def tailRows_0060 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0060 :
    PlainNodeCoverage [14] [] 0 0 0 1 5 tailRows_0060 := by
  apply prefix_cons_cover_of_edges 14 [] []
    0 0 0 1 5 [(4,1,1)]
    (fun row => row∈tailRows_0060) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0234
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0061 : List EndpointRow := []

theorem tailCover_0061 :
    PlainNodeCoverage [14] [] 0 0 1 0 4 tailRows_0061 := by
  exact empty_plain_node_coverage 14 [] [] 0 0 1 0 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0236

def tailRows_0062 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0062 :
    PlainNodeCoverage [14] [] 0 0 1 1 5 tailRows_0062 := by
  apply prefix_cons_cover_of_edges 14 [] []
    0 0 1 1 5 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0062) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0238
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0063 : List EndpointRow := []

theorem tailCover_0063 :
    PlainNodeCoverage [14] [] 1 0 0 0 4 tailRows_0063 := by
  exact empty_plain_node_coverage 14 [] [] 1 0 0 0 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0246

def tailRows_0064 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0064 :
    PlainNodeCoverage [14] [] 1 0 0 1 5 tailRows_0064 := by
  apply prefix_cons_cover_of_edges 14 [] []
    1 0 0 1 5 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0064) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0248
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0065 : List EndpointRow := []

theorem tailCover_0065 :
    PlainNodeCoverage [14] [] 1 0 1 0 4 tailRows_0065 := by
  exact empty_plain_node_coverage 14 [] [] 1 0 1 0 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0250

def tailRows_0066 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0066 :
    PlainNodeCoverage [14] [] 1 0 1 1 5 tailRows_0066 := by
  apply prefix_cons_cover_of_edges 14 [] []
    1 0 1 1 5 [(14,0,1)]
    (fun row => row∈tailRows_0066) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0252
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0067 : List EndpointRow := []

theorem tailCover_0067 :
    PlainNodeCoverage [15] [] 0 0 0 0 5 tailRows_0067 := by
  exact empty_plain_node_coverage 15 [] [] 0 0 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0260

def tailRows_0068 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0068 :
    PlainNodeCoverage [15] [] 0 0 0 1 6 tailRows_0068 := by
  apply prefix_cons_cover_of_edges 15 [] []
    0 0 0 1 6 [(4,1,1)]
    (fun row => row∈tailRows_0068) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0262
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0069 : List EndpointRow := []

theorem tailCover_0069 :
    PlainNodeCoverage [15] [] 0 0 1 0 5 tailRows_0069 := by
  exact empty_plain_node_coverage 15 [] [] 0 0 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0264

def tailRows_0070 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0070 :
    PlainNodeCoverage [15] [] 0 0 1 1 6 tailRows_0070 := by
  apply prefix_cons_cover_of_edges 15 [] []
    0 0 1 1 6 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0070) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0266
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0071 : List EndpointRow := []

theorem tailCover_0071 :
    PlainNodeCoverage [15] [] 1 0 0 0 5 tailRows_0071 := by
  exact empty_plain_node_coverage 15 [] [] 1 0 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0272

def tailRows_0072 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0072 :
    PlainNodeCoverage [15] [] 1 0 0 1 6 tailRows_0072 := by
  apply prefix_cons_cover_of_edges 15 [] []
    1 0 0 1 6 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0072) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0274
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0073 : List EndpointRow := []

theorem tailCover_0073 :
    PlainNodeCoverage [15] [] 1 0 1 0 5 tailRows_0073 := by
  exact empty_plain_node_coverage 15 [] [] 1 0 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0276

def tailRows_0074 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0074 :
    PlainNodeCoverage [15] [] 1 0 1 1 6 tailRows_0074 := by
  apply prefix_cons_cover_of_edges 15 [] []
    1 0 1 1 6 [(14,0,1)]
    (fun row => row∈tailRows_0074) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0278
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0075 : List EndpointRow := []

theorem tailCover_0075 :
    PlainNodeCoverage [16] [] 0 0 0 0 6 tailRows_0075 := by
  exact empty_plain_node_coverage 16 [] [] 0 0 0 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0286

def tailRows_0076 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0076 :
    PlainNodeCoverage [16] [] 0 0 0 1 7 tailRows_0076 := by
  apply prefix_cons_cover_of_edges 16 [] []
    0 0 0 1 7 [(4,1,1)]
    (fun row => row∈tailRows_0076) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0287
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0077 : List EndpointRow := []

theorem tailCover_0077 :
    PlainNodeCoverage [16] [] 0 0 1 0 6 tailRows_0077 := by
  exact empty_plain_node_coverage 16 [] [] 0 0 1 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0288

def tailRows_0078 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0078 :
    PlainNodeCoverage [16] [] 0 0 1 1 7 tailRows_0078 := by
  apply prefix_cons_cover_of_edges 16 [] []
    0 0 1 1 7 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0078) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0289
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0079 : List EndpointRow := []

theorem tailCover_0079 :
    PlainNodeCoverage [16] [] 0 1 0 0 5 tailRows_0079 := by
  exact empty_plain_node_coverage 16 [] [] 0 1 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0290

def tailRows_0080 : List EndpointRow := []

theorem tailCover_0080 :
    PlainNodeCoverage [16] [] 0 1 0 1 6 tailRows_0080 := by
  exact empty_plain_node_coverage 16 [] [] 0 1 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0292

def tailRows_0081 : List EndpointRow := []

theorem tailCover_0081 :
    PlainNodeCoverage [16] [] 0 1 1 0 5 tailRows_0081 := by
  exact empty_plain_node_coverage 16 [] [] 0 1 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0293

def tailRows_0082 : List EndpointRow := []

theorem tailCover_0082 :
    PlainNodeCoverage [16] [] 0 1 1 1 6 tailRows_0082 := by
  exact empty_plain_node_coverage 16 [] [] 0 1 1 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0295

def tailRows_0083 : List EndpointRow := []

theorem tailCover_0083 :
    PlainNodeCoverage [16] [] 1 0 0 0 6 tailRows_0083 := by
  exact empty_plain_node_coverage 16 [] [] 1 0 0 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0296

def tailRows_0084 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0084 :
    PlainNodeCoverage [16] [] 1 0 0 1 7 tailRows_0084 := by
  apply prefix_cons_cover_of_edges 16 [] []
    1 0 0 1 7 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0084) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0297
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0085 : List EndpointRow := []

theorem tailCover_0085 :
    PlainNodeCoverage [16] [] 1 0 1 0 6 tailRows_0085 := by
  exact empty_plain_node_coverage 16 [] [] 1 0 1 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0298

def tailRows_0086 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0086 :
    PlainNodeCoverage [16] [] 1 0 1 1 7 tailRows_0086 := by
  apply prefix_cons_cover_of_edges 16 [] []
    1 0 1 1 7 [(14,0,1)]
    (fun row => row∈tailRows_0086) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0299
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0087 : List EndpointRow := []

theorem tailCover_0087 :
    PlainNodeCoverage [16] [] 1 1 0 0 5 tailRows_0087 := by
  exact empty_plain_node_coverage 16 [] [] 1 1 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0300

def tailRows_0088 : List EndpointRow := []

theorem tailCover_0088 :
    PlainNodeCoverage [16] [] 1 1 0 1 6 tailRows_0088 := by
  exact empty_plain_node_coverage 16 [] [] 1 1 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0302

def tailRows_0089 : List EndpointRow := []

theorem tailCover_0089 :
    PlainNodeCoverage [16] [] 1 1 1 0 5 tailRows_0089 := by
  exact empty_plain_node_coverage 16 [] [] 1 1 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0303

def tailRows_0090 : List EndpointRow := []

theorem tailCover_0090 :
    PlainNodeCoverage [16] [] 1 1 1 1 6 tailRows_0090 := by
  exact empty_plain_node_coverage 16 [] [] 1 1 1 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0305

def tailRows_0091 : List EndpointRow := []

theorem tailCover_0091 :
    PlainNodeCoverage [17] [] 0 0 0 0 7 tailRows_0091 := by
  exact empty_plain_node_coverage 17 [] [] 0 0 0 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0306

def tailRows_0092 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0092 :
    PlainNodeCoverage [17] [] 0 0 0 1 8 tailRows_0092 := by
  apply prefix_cons_cover_of_edges 17 [] []
    0 0 0 1 8 [(4,1,1)]
    (fun row => row∈tailRows_0092) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0307
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0093 : List EndpointRow := []

theorem tailCover_0093 :
    PlainNodeCoverage [17] [] 0 0 1 0 7 tailRows_0093 := by
  exact empty_plain_node_coverage 17 [] [] 0 0 1 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0308

def tailRows_0094 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0094 :
    PlainNodeCoverage [17] [] 0 0 1 1 8 tailRows_0094 := by
  apply prefix_cons_cover_of_edges 17 [] []
    0 0 1 1 8 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0094) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0309
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0095 : List EndpointRow := []

theorem tailCover_0095 :
    PlainNodeCoverage [17] [] 0 1 0 0 6 tailRows_0095 := by
  exact empty_plain_node_coverage 17 [] [] 0 1 0 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0310

def tailRows_0096 : List EndpointRow := []

theorem tailCover_0096 :
    PlainNodeCoverage [17] [] 0 1 0 1 7 tailRows_0096 := by
  exact empty_plain_node_coverage 17 [] [] 0 1 0 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0312

def tailRows_0097 : List EndpointRow := []

theorem tailCover_0097 :
    PlainNodeCoverage [17] [] 0 1 1 0 6 tailRows_0097 := by
  exact empty_plain_node_coverage 17 [] [] 0 1 1 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0313

def tailRows_0098 : List EndpointRow := []

theorem tailCover_0098 :
    PlainNodeCoverage [17] [] 0 1 1 1 7 tailRows_0098 := by
  exact empty_plain_node_coverage 17 [] [] 0 1 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0315

def tailRows_0099 : List EndpointRow := []

theorem tailCover_0099 :
    PlainNodeCoverage [17] [] 1 0 0 0 7 tailRows_0099 := by
  exact empty_plain_node_coverage 17 [] [] 1 0 0 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0316

def tailRows_0100 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0100 :
    PlainNodeCoverage [17] [] 1 0 0 1 8 tailRows_0100 := by
  apply prefix_cons_cover_of_edges 17 [] []
    1 0 0 1 8 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0100) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0317
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0101 : List EndpointRow := []

theorem tailCover_0101 :
    PlainNodeCoverage [17] [] 1 0 1 0 7 tailRows_0101 := by
  exact empty_plain_node_coverage 17 [] [] 1 0 1 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0318

def tailRows_0102 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0102 :
    PlainNodeCoverage [17] [] 1 0 1 1 8 tailRows_0102 := by
  apply prefix_cons_cover_of_edges 17 [] []
    1 0 1 1 8 [(14,0,1)]
    (fun row => row∈tailRows_0102) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0319
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0103 : List EndpointRow := []

theorem tailCover_0103 :
    PlainNodeCoverage [17] [] 1 1 1 0 6 tailRows_0103 := by
  exact empty_plain_node_coverage 17 [] [] 1 1 1 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0323

def tailRows_0104 : List EndpointRow := []

theorem tailCover_0104 :
    PlainNodeCoverage [17] [] 1 1 1 1 7 tailRows_0104 := by
  exact empty_plain_node_coverage 17 [] [] 1 1 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0325

def tailRows_0105 : List EndpointRow := []

theorem tailCover_0105 :
    PlainNodeCoverage [18] [] 0 0 0 0 8 tailRows_0105 := by
  exact empty_plain_node_coverage 18 [] [] 0 0 0 0 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0326

def tailRows_0106 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))

theorem tailCover_0106 :
    PlainNodeCoverage [18] [] 0 0 0 1 9 tailRows_0106 := by
  apply prefix_cons_cover_of_edges 18 [] []
    0 0 0 1 9 [(4,1,1)]
    (fun row => row∈tailRows_0106) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0327
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 4))
    exact hLift

def tailRows_0107 : List EndpointRow := []

theorem tailCover_0107 :
    PlainNodeCoverage [18] [] 0 0 1 0 8 tailRows_0107 := by
  exact empty_plain_node_coverage 18 [] [] 0 0 1 0 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0328

def tailRows_0108 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))

theorem tailCover_0108 :
    PlainNodeCoverage [18] [] 0 0 1 1 9 tailRows_0108 := by
  apply prefix_cons_cover_of_edges 18 [] []
    0 0 1 1 9 [(9,1,1),(14,1,1)]
    (fun row => row∈tailRows_0108) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0329
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0001.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0004.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0109 : List EndpointRow := []

theorem tailCover_0109 :
    PlainNodeCoverage [18] [] 1 0 0 0 8 tailRows_0109 := by
  exact empty_plain_node_coverage 18 [] [] 1 0 0 0 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0334

def tailRows_0110 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))

theorem tailCover_0110 :
    PlainNodeCoverage [18] [] 1 0 0 1 9 tailRows_0110 := by
  apply prefix_cons_cover_of_edges 18 [] []
    1 0 0 1 9 [(4,0,1),(9,0,1)]
    (fun row => row∈tailRows_0110) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0335
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0000.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0111 : List EndpointRow := []

theorem tailCover_0111 :
    PlainNodeCoverage [18] [] 1 0 1 0 8 tailRows_0111 := by
  exact empty_plain_node_coverage 18 [] [] 1 0 1 0 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0336

end ClosingSavedEndpointRestrictionTail01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0000
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0001
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0002
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0004
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0005
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0006
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0007
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0008
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0009
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0010
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0011
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0012
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0013
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0014
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0015
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0016
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0017
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0018
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0019
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0020
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0021
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0022
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0023
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0024
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0025
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0026
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0027
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0028
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0029
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0030
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0031
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0032
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0033
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0034
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0035
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0036
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0037
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0038
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0039
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0040
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0041
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0042
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0043
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0044
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0045
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0046
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0047
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0048
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0049
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0050
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0051
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0052
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0053
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0054
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0055
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0056
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0057
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0058
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0059
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0060
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0061
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0062
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0063
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0064
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0065
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0066
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0067
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0068
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0069
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0070
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0071
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0072
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0073
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0074
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0075
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0076
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0077
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0078
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0079
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0080
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0081
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0082
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0083
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0084
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0085
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0086
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0087
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0088
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0089
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0090
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0091
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0092
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0093
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0094
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0095
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0096
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0097
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0098
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0099
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0100
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0101
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0102
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0103
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0104
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0105
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0106
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0107
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0108
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0109
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0110
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0111
