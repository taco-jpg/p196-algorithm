import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail01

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
namespace ClosingSavedEndpointRestrictionTail02

def tailRows_0112 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))

theorem tailCover_0112 :
    PlainNodeCoverage [18] [] 1 0 1 1 9 tailRows_0112 := by
  apply prefix_cons_cover_of_edges 18 [] []
    1 0 1 1 9 [(14,0,1)]
    (fun row => row∈tailRows_0112) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0337
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0003 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0003.map (prependEndpoint 14))
    exact hLift

def tailRows_0113 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))

theorem tailCover_0113 :
    PlainNodeCoverage [2] [] 0 1 0 0 2 tailRows_0113 := by
  apply prefix_cons_cover_of_edges 2 [] []
    0 1 0 0 2 [(4,1,0)]
    (fun row => row∈tailRows_0113) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1237
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))
    exact hLift

def tailRows_0114 : List EndpointRow := []

theorem tailCover_0114 :
    PlainNodeCoverage [2] [] 0 1 0 1 3 tailRows_0114 := by
  exact empty_plain_node_coverage 2 [] [] 0 1 0 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1238

def tailRows_0115 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))

theorem tailCover_0115 :
    PlainNodeCoverage [2] [] 0 1 1 0 2 tailRows_0115 := by
  apply prefix_cons_cover_of_edges 2 [] []
    0 1 1 0 2 [(9,1,0),(14,1,0)]
    (fun row => row∈tailRows_0115) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1257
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

def tailRows_0116 : List EndpointRow := []

theorem tailCover_0116 :
    PlainNodeCoverage [2] [] 0 1 1 1 3 tailRows_0116 := by
  exact empty_plain_node_coverage 2 [] [] 0 1 1 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1258

def tailRows_0117 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))

theorem tailCover_0117 :
    PlainNodeCoverage [2] [] 1 1 0 0 2 tailRows_0117 := by
  apply prefix_cons_cover_of_edges 2 [] []
    1 1 0 0 2 [(4,0,0),(9,0,0)]
    (fun row => row∈tailRows_0117) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1229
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

def tailRows_0118 : List EndpointRow := []

theorem tailCover_0118 :
    PlainNodeCoverage [2] [] 1 1 0 1 3 tailRows_0118 := by
  exact empty_plain_node_coverage 2 [] [] 1 1 0 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1230

def tailRows_0119 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))

theorem tailCover_0119 :
    PlainNodeCoverage [2] [] 1 1 1 0 2 tailRows_0119 := by
  apply prefix_cons_cover_of_edges 2 [] []
    1 1 1 0 2 [(14,0,0)]
    (fun row => row∈tailRows_0119) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1220
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))
    exact hLift

def tailRows_0120 : List EndpointRow := []

theorem tailCover_0120 :
    PlainNodeCoverage [2] [] 1 1 1 1 3 tailRows_0120 := by
  exact empty_plain_node_coverage 2 [] [] 1 1 1 1 3 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1221

def tailRows_0121 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))

theorem tailCover_0121 :
    PlainNodeCoverage [3] [] 0 1 0 0 3 tailRows_0121 := by
  apply prefix_cons_cover_of_edges 3 [] []
    0 1 0 0 3 [(4,1,0)]
    (fun row => row∈tailRows_0121) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0357
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))
    exact hLift

def tailRows_0122 : List EndpointRow := []

theorem tailCover_0122 :
    PlainNodeCoverage [3] [] 0 1 0 1 4 tailRows_0122 := by
  exact empty_plain_node_coverage 3 [] [] 0 1 0 1 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0360

def tailRows_0123 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))

theorem tailCover_0123 :
    PlainNodeCoverage [3] [] 0 1 1 0 3 tailRows_0123 := by
  apply prefix_cons_cover_of_edges 3 [] []
    0 1 1 0 3 [(9,1,0),(14,1,0)]
    (fun row => row∈tailRows_0123) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0362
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

def tailRows_0124 : List EndpointRow := []

theorem tailCover_0124 :
    PlainNodeCoverage [3] [] 0 1 1 1 4 tailRows_0124 := by
  exact empty_plain_node_coverage 3 [] [] 0 1 1 1 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0365

def tailRows_0125 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))

theorem tailCover_0125 :
    PlainNodeCoverage [3] [] 1 1 0 0 3 tailRows_0125 := by
  apply prefix_cons_cover_of_edges 3 [] []
    1 1 0 0 3 [(4,0,0),(9,0,0)]
    (fun row => row∈tailRows_0125) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0381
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

def tailRows_0126 : List EndpointRow := []

theorem tailCover_0126 :
    PlainNodeCoverage [3] [] 1 1 0 1 4 tailRows_0126 := by
  exact empty_plain_node_coverage 3 [] [] 1 1 0 1 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0384

def tailRows_0127 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))

theorem tailCover_0127 :
    PlainNodeCoverage [3] [] 1 1 1 0 3 tailRows_0127 := by
  apply prefix_cons_cover_of_edges 3 [] []
    1 1 1 0 3 [(14,0,0)]
    (fun row => row∈tailRows_0127) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0386
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))
    exact hLift

def tailRows_0128 : List EndpointRow := []

theorem tailCover_0128 :
    PlainNodeCoverage [3] [] 1 1 1 1 4 tailRows_0128 := by
  exact empty_plain_node_coverage 3 [] [] 1 1 1 1 4 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0389

def tailRows_0129 : List EndpointRow := []

theorem tailCover_0129 :
    PlainNodeCoverage [4] [] 0 0 0 0 5 tailRows_0129 := by
  exact empty_plain_node_coverage 4 [] [] 0 0 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0391

def tailRows_0130 : List EndpointRow := []

theorem tailCover_0130 :
    PlainNodeCoverage [4] [] 0 0 0 1 6 tailRows_0130 := by
  exact empty_plain_node_coverage 4 [] [] 0 0 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0393

def tailRows_0131 : List EndpointRow := []

theorem tailCover_0131 :
    PlainNodeCoverage [4] [] 0 0 1 0 5 tailRows_0131 := by
  exact empty_plain_node_coverage 4 [] [] 0 0 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0395

def tailRows_0132 : List EndpointRow := []

theorem tailCover_0132 :
    PlainNodeCoverage [4] [] 0 0 1 1 6 tailRows_0132 := by
  exact empty_plain_node_coverage 4 [] [] 0 0 1 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0397

def tailRows_0133 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))

theorem tailCover_0133 :
    PlainNodeCoverage [4] [] 0 1 0 0 4 tailRows_0133 := by
  apply prefix_cons_cover_of_edges 4 [] []
    0 1 0 0 4 [(4,1,0)]
    (fun row => row∈tailRows_0133) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0399
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))
    exact hLift

def tailRows_0134 : List EndpointRow := []

theorem tailCover_0134 :
    PlainNodeCoverage [4] [] 0 1 0 1 5 tailRows_0134 := by
  exact empty_plain_node_coverage 4 [] [] 0 1 0 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0401

def tailRows_0135 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))

theorem tailCover_0135 :
    PlainNodeCoverage [4] [] 0 1 1 0 4 tailRows_0135 := by
  apply prefix_cons_cover_of_edges 4 [] []
    0 1 1 0 4 [(9,1,0),(14,1,0)]
    (fun row => row∈tailRows_0135) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0402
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

def tailRows_0136 : List EndpointRow := []

theorem tailCover_0136 :
    PlainNodeCoverage [4] [] 0 1 1 1 5 tailRows_0136 := by
  exact empty_plain_node_coverage 4 [] [] 0 1 1 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0403

def tailRows_0137 : List EndpointRow := []

theorem tailCover_0137 :
    PlainNodeCoverage [4] [] 1 0 0 0 5 tailRows_0137 := by
  exact empty_plain_node_coverage 4 [] [] 1 0 0 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0405

def tailRows_0138 : List EndpointRow := []

theorem tailCover_0138 :
    PlainNodeCoverage [4] [] 1 0 0 1 6 tailRows_0138 := by
  exact empty_plain_node_coverage 4 [] [] 1 0 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0407

def tailRows_0139 : List EndpointRow := []

theorem tailCover_0139 :
    PlainNodeCoverage [4] [] 1 0 1 0 5 tailRows_0139 := by
  exact empty_plain_node_coverage 4 [] [] 1 0 1 0 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0409

def tailRows_0140 : List EndpointRow := []

theorem tailCover_0140 :
    PlainNodeCoverage [4] [] 1 0 1 1 6 tailRows_0140 := by
  exact empty_plain_node_coverage 4 [] [] 1 0 1 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0411

def tailRows_0141 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))

theorem tailCover_0141 :
    PlainNodeCoverage [4] [] 1 1 0 0 4 tailRows_0141 := by
  apply prefix_cons_cover_of_edges 4 [] []
    1 1 0 0 4 [(4,0,0),(9,0,0)]
    (fun row => row∈tailRows_0141) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0413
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

def tailRows_0142 : List EndpointRow := []

theorem tailCover_0142 :
    PlainNodeCoverage [4] [] 1 1 0 1 5 tailRows_0142 := by
  exact empty_plain_node_coverage 4 [] [] 1 1 0 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0415

def tailRows_0143 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))

theorem tailCover_0143 :
    PlainNodeCoverage [4] [] 1 1 1 0 4 tailRows_0143 := by
  apply prefix_cons_cover_of_edges 4 [] []
    1 1 1 0 4 [(14,0,0)]
    (fun row => row∈tailRows_0143) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0417
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))
    exact hLift

def tailRows_0144 : List EndpointRow := []

theorem tailCover_0144 :
    PlainNodeCoverage [4] [] 1 1 1 1 5 tailRows_0144 := by
  exact empty_plain_node_coverage 4 [] [] 1 1 1 1 5 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0419

def tailRows_0145 : List EndpointRow := []

theorem tailCover_0145 :
    PlainNodeCoverage [5] [] 0 0 0 0 6 tailRows_0145 := by
  exact empty_plain_node_coverage 5 [] [] 0 0 0 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0420

def tailRows_0146 : List EndpointRow := []

theorem tailCover_0146 :
    PlainNodeCoverage [5] [] 0 0 0 1 7 tailRows_0146 := by
  exact empty_plain_node_coverage 5 [] [] 0 0 0 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0421

def tailRows_0147 : List EndpointRow := []

theorem tailCover_0147 :
    PlainNodeCoverage [5] [] 0 0 1 0 6 tailRows_0147 := by
  exact empty_plain_node_coverage 5 [] [] 0 0 1 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0422

def tailRows_0148 : List EndpointRow := []

theorem tailCover_0148 :
    PlainNodeCoverage [5] [] 0 0 1 1 7 tailRows_0148 := by
  exact empty_plain_node_coverage 5 [] [] 0 0 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0423

def tailRows_0149 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))

theorem tailCover_0149 :
    PlainNodeCoverage [5] [] 0 1 0 0 5 tailRows_0149 := by
  apply prefix_cons_cover_of_edges 5 [] []
    0 1 0 0 5 [(4,1,0)]
    (fun row => row∈tailRows_0149) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0424
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))
    exact hLift

def tailRows_0150 : List EndpointRow := []

theorem tailCover_0150 :
    PlainNodeCoverage [5] [] 0 1 0 1 6 tailRows_0150 := by
  exact empty_plain_node_coverage 5 [] [] 0 1 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0425

def tailRows_0151 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))

theorem tailCover_0151 :
    PlainNodeCoverage [5] [] 0 1 1 0 5 tailRows_0151 := by
  apply prefix_cons_cover_of_edges 5 [] []
    0 1 1 0 5 [(9,1,0),(14,1,0)]
    (fun row => row∈tailRows_0151) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0426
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

def tailRows_0152 : List EndpointRow := []

theorem tailCover_0152 :
    PlainNodeCoverage [5] [] 0 1 1 1 6 tailRows_0152 := by
  exact empty_plain_node_coverage 5 [] [] 0 1 1 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0427

def tailRows_0153 : List EndpointRow := []

theorem tailCover_0153 :
    PlainNodeCoverage [5] [] 1 0 1 0 6 tailRows_0153 := by
  exact empty_plain_node_coverage 5 [] [] 1 0 1 0 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0430

def tailRows_0154 : List EndpointRow := []

theorem tailCover_0154 :
    PlainNodeCoverage [5] [] 1 0 1 1 7 tailRows_0154 := by
  exact empty_plain_node_coverage 5 [] [] 1 0 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0431

def tailRows_0155 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))

theorem tailCover_0155 :
    PlainNodeCoverage [5] [] 1 1 0 0 5 tailRows_0155 := by
  apply prefix_cons_cover_of_edges 5 [] []
    1 1 0 0 5 [(4,0,0),(9,0,0)]
    (fun row => row∈tailRows_0155) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0432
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

def tailRows_0156 : List EndpointRow := []

theorem tailCover_0156 :
    PlainNodeCoverage [5] [] 1 1 0 1 6 tailRows_0156 := by
  exact empty_plain_node_coverage 5 [] [] 1 1 0 1 6 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0433

def tailRows_0157 : List EndpointRow := []

theorem tailCover_0157 :
    PlainNodeCoverage [6] [] 0 0 0 0 7 tailRows_0157 := by
  exact empty_plain_node_coverage 6 [] [] 0 0 0 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0439

def tailRows_0158 : List EndpointRow := []

theorem tailCover_0158 :
    PlainNodeCoverage [6] [] 0 0 0 1 8 tailRows_0158 := by
  exact empty_plain_node_coverage 6 [] [] 0 0 0 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0443

def tailRows_0159 : List EndpointRow := []

theorem tailCover_0159 :
    PlainNodeCoverage [6] [] 0 0 1 0 7 tailRows_0159 := by
  exact empty_plain_node_coverage 6 [] [] 0 0 1 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0446

def tailRows_0160 : List EndpointRow := []

theorem tailCover_0160 :
    PlainNodeCoverage [6] [] 0 0 1 1 8 tailRows_0160 := by
  exact empty_plain_node_coverage 6 [] [] 0 0 1 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0449

def tailRows_0161 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))

theorem tailCover_0161 :
    PlainNodeCoverage [6] [] 0 1 0 0 6 tailRows_0161 := by
  apply prefix_cons_cover_of_edges 6 [] []
    0 1 0 0 6 [(4,1,0)]
    (fun row => row∈tailRows_0161) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0452
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))
    exact hLift

def tailRows_0162 : List EndpointRow := []

theorem tailCover_0162 :
    PlainNodeCoverage [6] [] 0 1 0 1 7 tailRows_0162 := by
  exact empty_plain_node_coverage 6 [] [] 0 1 0 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0455

def tailRows_0163 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))

theorem tailCover_0163 :
    PlainNodeCoverage [6] [] 0 1 1 0 6 tailRows_0163 := by
  apply prefix_cons_cover_of_edges 6 [] []
    0 1 1 0 6 [(9,1,0),(14,1,0)]
    (fun row => row∈tailRows_0163) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0458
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

def tailRows_0164 : List EndpointRow := []

theorem tailCover_0164 :
    PlainNodeCoverage [6] [] 0 1 1 1 7 tailRows_0164 := by
  exact empty_plain_node_coverage 6 [] [] 0 1 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0462

def tailRows_0165 : List EndpointRow := []

theorem tailCover_0165 :
    PlainNodeCoverage [6] [] 1 0 0 0 7 tailRows_0165 := by
  exact empty_plain_node_coverage 6 [] [] 1 0 0 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0466

def tailRows_0166 : List EndpointRow := []

theorem tailCover_0166 :
    PlainNodeCoverage [6] [] 1 0 0 1 8 tailRows_0166 := by
  exact empty_plain_node_coverage 6 [] [] 1 0 0 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0470

def tailRows_0167 : List EndpointRow := []

theorem tailCover_0167 :
    PlainNodeCoverage [6] [] 1 0 1 0 7 tailRows_0167 := by
  exact empty_plain_node_coverage 6 [] [] 1 0 1 0 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0474

def tailRows_0168 : List EndpointRow := []

theorem tailCover_0168 :
    PlainNodeCoverage [6] [] 1 0 1 1 8 tailRows_0168 := by
  exact empty_plain_node_coverage 6 [] [] 1 0 1 1 8 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0478

def tailRows_0169 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0002.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 9))

theorem tailCover_0169 :
    PlainNodeCoverage [6] [] 1 1 0 0 6 tailRows_0169 := by
  apply prefix_cons_cover_of_edges 6 [] []
    1 1 0 0 6 [(4,0,0),(9,0,0)]
    (fun row => row∈tailRows_0169) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0481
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

def tailRows_0170 : List EndpointRow := []

theorem tailCover_0170 :
    PlainNodeCoverage [6] [] 1 1 0 1 7 tailRows_0170 := by
  exact empty_plain_node_coverage 6 [] [] 1 1 0 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0485

def tailRows_0171 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))

theorem tailCover_0171 :
    PlainNodeCoverage [6] [] 1 1 1 0 6 tailRows_0171 := by
  apply prefix_cons_cover_of_edges 6 [] []
    1 1 1 0 6 [(14,0,0)]
    (fun row => row∈tailRows_0171) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0488
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))
    exact hLift

def tailRows_0172 : List EndpointRow := []

theorem tailCover_0172 :
    PlainNodeCoverage [6] [] 1 1 1 1 7 tailRows_0172 := by
  exact empty_plain_node_coverage 6 [] [] 1 1 1 1 7 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0492

def tailRows_0173 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))

theorem tailCover_0173 :
    PlainNodeCoverage [8] [] 0 1 0 0 8 tailRows_0173 := by
  apply prefix_cons_cover_of_edges 8 [] []
    0 1 0 0 8 [(4,1,0)]
    (fun row => row∈tailRows_0173) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0524
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 4))
    exact hLift

def tailRows_0174 : List EndpointRow := []

theorem tailCover_0174 :
    PlainNodeCoverage [8] [] 0 1 0 1 9 tailRows_0174 := by
  exact empty_plain_node_coverage 8 [] [] 0 1 0 1 9 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0525

def tailRows_0175 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_151.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_155.map (prependEndpoint 14))

theorem tailCover_0175 :
    PlainNodeCoverage [8] [] 0 1 1 0 8 tailRows_0175 := by
  apply prefix_cons_cover_of_edges 8 [] []
    0 1 1 0 8 [(9,1,0),(14,1,0)]
    (fun row => row∈tailRows_0175) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0527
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

def tailRows_0176 : List EndpointRow := []

theorem tailCover_0176 :
    PlainNodeCoverage [8] [] 0 1 1 1 9 tailRows_0176 := by
  exact empty_plain_node_coverage 8 [] [] 0 1 1 1 9 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0529

def tailRows_0177 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))

theorem tailCover_0177 :
    PlainNodeCoverage [8] [] 1 1 1 0 8 tailRows_0177 := by
  apply prefix_cons_cover_of_edges 8 [] []
    1 1 1 0 8 [(14,0,0)]
    (fun row => row∈tailRows_0177) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0537
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_147.map (prependEndpoint 14))
    exact hLift

def tailRows_0178 : List EndpointRow := []

theorem tailCover_0178 :
    PlainNodeCoverage [8] [] 1 1 1 1 9 tailRows_0178 := by
  exact empty_plain_node_coverage 8 [] [] 1 1 1 1 9 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0539

def tailRows_0179 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_152.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_153.map (prependEndpoint 5))

theorem tailCover_0179 :
    PlainNodeCoverage [0,0] [] 0 0 0 1 0 tailRows_0179 := by
  apply prefix_cons_cover_of_edges 0 [0] []
    0 0 0 1 0 [(5,0,0),(5,0,1)]
    (fun row => row∈tailRows_0179) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0001
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_152 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_152 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_152.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_152.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_153.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_153 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_153 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_153.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_152.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_153.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0180 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0005.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0006.map (prependEndpoint 15))

theorem tailCover_0180 :
    PlainNodeCoverage [0,0] [] 0 0 1 1 0 tailRows_0180 := by
  apply prefix_cons_cover_of_edges 0 [0] []
    0 0 1 1 0 [(15,0,0),(15,0,1)]
    (fun row => row∈tailRows_0180) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0003
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0005 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0005 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0005.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0005.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0006.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0006 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0006 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0006.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0005.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0006.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0181 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_156.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_157.map (prependEndpoint 4))

theorem tailCover_0181 :
    PlainNodeCoverage [0,0] [] 1 0 0 1 0 tailRows_0181 := by
  apply prefix_cons_cover_of_edges 0 [0] []
    1 0 0 1 0 [(4,1,0),(4,1,1)]
    (fun row => row∈tailRows_0181) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0007
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_156 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_156 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_156.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_156.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_157.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_157 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_157 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_157.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_156.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_157.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0182 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_159.map (prependEndpoint 14)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_160.map (prependEndpoint 14))

theorem tailCover_0182 :
    PlainNodeCoverage [0,0] [] 1 0 1 1 0 tailRows_0182 := by
  apply prefix_cons_cover_of_edges 0 [0] []
    1 0 1 1 0 [(14,1,0),(14,1,1)]
    (fun row => row∈tailRows_0182) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0011
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_159 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_159 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_159.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_159.map (prependEndpoint 14)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_160.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_160 := UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_160 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_160.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_159.map (prependEndpoint 14)) ++ (UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_160.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0183 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0023.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0024.map (prependEndpoint 0))

theorem tailCover_0183 :
    PlainNodeCoverage [10,10] [] 0 1 0 0 9 tailRows_0183 := by
  apply prefix_cons_cover_of_edges 10 [10] []
    0 1 0 0 9 [(0,0,0),(0,0,1)]
    (fun row => row∈tailRows_0183) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1228
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0023 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0023 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0023.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0023.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0024.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0024 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0024 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0024.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0023.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0024.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0184 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0025.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0026.map (prependEndpoint 10))

theorem tailCover_0184 :
    PlainNodeCoverage [10,10] [] 0 1 1 0 9 tailRows_0184 := by
  apply prefix_cons_cover_of_edges 10 [10] []
    0 1 1 0 9 [(10,0,0),(10,0,1)]
    (fun row => row∈tailRows_0184) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1236
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0025 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0025 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0025.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0025.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0026.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0026 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0026 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0026.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0025.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0026.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0185 : List EndpointRow := []

theorem tailCover_0185 :
    PlainNodeCoverage [10,10] [] 1 1 0 0 9 tailRows_0185 := by
  exact empty_plain_node_coverage 10 [10] [] 1 1 0 0 9 UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1219

def tailRows_0186 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0027.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0028.map (prependEndpoint 9))

theorem tailCover_0186 :
    PlainNodeCoverage [10,10] [] 1 1 1 0 9 tailRows_0186 := by
  apply prefix_cons_cover_of_edges 10 [10] []
    1 1 1 0 9 [(9,1,0),(9,1,1)]
    (fun row => row∈tailRows_0186) UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1256
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0027 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0027 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0027.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0027.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0028.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0028 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0028 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0028.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0027.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0028.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0187 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3))

theorem tailCover_0187 :
    PlainNodeCoverage [10,6] [] 0 0 0 0 3 tailRows_0187 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 0 0 0 3 [(3,1,0),(3,1,1)]
    (fun row => row∈tailRows_0187) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0036
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0159 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0160 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0188 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8))

theorem tailCover_0188 :
    PlainNodeCoverage [10,6] [] 0 0 0 1 4 tailRows_0188 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 0 0 1 4 [(8,0,0),(8,0,1)]
    (fun row => row∈tailRows_0188) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0040
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0161 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0162 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0189 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13))

theorem tailCover_0189 :
    PlainNodeCoverage [10,6] [] 0 0 1 0 3 tailRows_0189 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 0 1 0 3 [(13,1,0),(13,1,1)]
    (fun row => row∈tailRows_0189) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0043
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0167 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0168 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0190 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18))

theorem tailCover_0190 :
    PlainNodeCoverage [10,6] [] 0 0 1 1 4 tailRows_0190 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 0 1 1 4 [(18,0,0),(18,0,1)]
    (fun row => row∈tailRows_0190) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0046
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0169 row hRow
    have hLift : prependEndpoint 18 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0170 row hRow
    have hLift : prependEndpoint 18 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0191 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3))

theorem tailCover_0191 :
    PlainNodeCoverage [10,6] [] 0 1 0 0 2 tailRows_0191 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 1 0 0 2 [(3,1,0),(3,1,1)]
    (fun row => row∈tailRows_0191) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0049
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0159 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0160 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0159.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0160.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0192 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8))

theorem tailCover_0192 :
    PlainNodeCoverage [10,6] [] 0 1 0 1 3 tailRows_0192 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 1 0 1 3 [(8,0,0),(8,0,1)]
    (fun row => row∈tailRows_0192) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0052
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0161 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0162 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0161.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0162.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0193 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13))

theorem tailCover_0193 :
    PlainNodeCoverage [10,6] [] 0 1 1 0 2 tailRows_0193 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 1 1 0 2 [(13,1,0),(13,1,1)]
    (fun row => row∈tailRows_0193) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0055
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0167 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0168 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0167.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0168.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0194 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18))

theorem tailCover_0194 :
    PlainNodeCoverage [10,6] [] 0 1 1 1 3 tailRows_0194 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    0 1 1 1 3 [(18,0,0),(18,0,1)]
    (fun row => row∈tailRows_0194) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0058
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0169 row hRow
    have hLift : prependEndpoint 18 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0170 row hRow
    have hLift : prependEndpoint 18 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0169.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0170.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0195 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3))

theorem tailCover_0195 :
    PlainNodeCoverage [10,6] [] 1 0 0 0 3 tailRows_0195 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 0 0 0 3 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0195) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0062
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0157 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0158 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0196 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7))

theorem tailCover_0196 :
    PlainNodeCoverage [10,6] [] 1 0 0 1 4 tailRows_0196 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 0 0 1 4 [(7,1,0),(7,1,1)]
    (fun row => row∈tailRows_0196) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0066
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0163 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0164 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0197 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13))

theorem tailCover_0197 :
    PlainNodeCoverage [10,6] [] 1 0 1 0 3 tailRows_0197 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 0 1 0 3 [(13,0,0),(13,0,1)]
    (fun row => row∈tailRows_0197) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0070
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0165 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0166 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0198 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17))

theorem tailCover_0198 :
    PlainNodeCoverage [10,6] [] 1 0 1 1 4 tailRows_0198 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 0 1 1 4 [(17,1,0),(17,1,1)]
    (fun row => row∈tailRows_0198) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0074
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0171 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0172 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0199 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3))

theorem tailCover_0199 :
    PlainNodeCoverage [10,6] [] 1 1 0 0 2 tailRows_0199 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 1 0 0 2 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0199) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0077
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0157 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0158 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0157.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0158.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0200 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7))

theorem tailCover_0200 :
    PlainNodeCoverage [10,6] [] 1 1 0 1 3 tailRows_0200 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 1 0 1 3 [(7,1,0),(7,1,1)]
    (fun row => row∈tailRows_0200) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0080
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0163 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0164 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0163.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0164.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0201 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13))

theorem tailCover_0201 :
    PlainNodeCoverage [10,6] [] 1 1 1 0 2 tailRows_0201 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 1 1 0 2 [(13,0,0),(13,0,1)]
    (fun row => row∈tailRows_0201) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0083
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0165 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0166 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0165.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0166.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0202 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17))

theorem tailCover_0202 :
    PlainNodeCoverage [10,6] [] 1 1 1 1 3 tailRows_0202 := by
  apply prefix_cons_cover_of_edges 10 [6] []
    1 1 1 1 3 [(17,1,0),(17,1,1)]
    (fun row => row∈tailRows_0202) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0086
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0171 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0172 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0171.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0172.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0203 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0031.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0032.map (prependEndpoint 0))

theorem tailCover_0203 :
    PlainNodeCoverage [11,11] [] 0 1 0 0 9 tailRows_0203 := by
  apply prefix_cons_cover_of_edges 11 [11] []
    0 1 0 0 9 [(0,1,0),(0,1,1)]
    (fun row => row∈tailRows_0203) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0102
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0031 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0031 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0031.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0031.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0032.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0032 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0032 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0032.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0031.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0032.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0204 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0035.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0036.map (prependEndpoint 10))

theorem tailCover_0204 :
    PlainNodeCoverage [11,11] [] 0 1 1 0 9 tailRows_0204 := by
  apply prefix_cons_cover_of_edges 11 [11] []
    0 1 1 0 9 [(10,1,0),(10,1,1)]
    (fun row => row∈tailRows_0204) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0107
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0035 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0035 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0035.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0035.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0036.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0036 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0036 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0036.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0035.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0036.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0205 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0029.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0030.map (prependEndpoint 0))

theorem tailCover_0205 :
    PlainNodeCoverage [11,11] [] 1 1 0 0 9 tailRows_0205 := by
  apply prefix_cons_cover_of_edges 11 [11] []
    1 1 0 0 9 [(0,0,0),(0,0,1)]
    (fun row => row∈tailRows_0205) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0122
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0029 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0029 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0029.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0029.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0030.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0030 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0030 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0030.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0029.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0030.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0206 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0033.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0034.map (prependEndpoint 10))

theorem tailCover_0206 :
    PlainNodeCoverage [11,11] [] 1 1 1 0 9 tailRows_0206 := by
  apply prefix_cons_cover_of_edges 11 [11] []
    1 1 1 0 9 [(10,0,0),(10,0,1)]
    (fun row => row∈tailRows_0206) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal01.localEdges_0126
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0033 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0033 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0033.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0033.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0034.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0034 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0034 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0034.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0033.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0034.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0207 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0037.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0038.map (prependEndpoint 1))

theorem tailCover_0207 :
    PlainNodeCoverage [12,12] [] 0 1 0 0 9 tailRows_0207 := by
  apply prefix_cons_cover_of_edges 12 [12] []
    0 1 0 0 9 [(1,0,0),(1,0,1)]
    (fun row => row∈tailRows_0207) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0148
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0037 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0037 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0037.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0037.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0038.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0038 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0038 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0038.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0037.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0038.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0208 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0041.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0042.map (prependEndpoint 11))

theorem tailCover_0208 :
    PlainNodeCoverage [12,12] [] 0 1 1 0 9 tailRows_0208 := by
  apply prefix_cons_cover_of_edges 12 [12] []
    0 1 1 0 9 [(11,0,0),(11,0,1)]
    (fun row => row∈tailRows_0208) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0156
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0041 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0041 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0041.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0041.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0042.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0042 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0042 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0042.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0041.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0042.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0209 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0039.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0040.map (prependEndpoint 0))

theorem tailCover_0209 :
    PlainNodeCoverage [12,12] [] 1 1 0 0 9 tailRows_0209 := by
  apply prefix_cons_cover_of_edges 12 [12] []
    1 1 0 0 9 [(0,1,0),(0,1,1)]
    (fun row => row∈tailRows_0209) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0179
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0039 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0039 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0039.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0039.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0040.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0040 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0040 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0040.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0039.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0040.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0210 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0043.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0044.map (prependEndpoint 10))

theorem tailCover_0210 :
    PlainNodeCoverage [12,12] [] 1 1 1 0 9 tailRows_0210 := by
  apply prefix_cons_cover_of_edges 12 [12] []
    1 1 1 0 9 [(10,1,0),(10,1,1)]
    (fun row => row∈tailRows_0210) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0187
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0043 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0043 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0043.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0043.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0044.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0044 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0044 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0044.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0043.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0044.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0211 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0131.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0132.map (prependEndpoint 2))

theorem tailCover_0211 :
    PlainNodeCoverage [12,4] [] 0 0 0 0 7 tailRows_0211 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    0 0 0 0 7 [(2,1,0),(2,1,1)]
    (fun row => row∈tailRows_0211) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0130
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0131 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0131 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0131.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0131.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0132.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0132 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0132 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0132.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0131.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0132.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0212 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0133.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0134.map (prependEndpoint 7))

theorem tailCover_0212 :
    PlainNodeCoverage [12,4] [] 0 0 0 1 8 tailRows_0212 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    0 0 0 1 8 [(7,0,0),(7,0,1)]
    (fun row => row∈tailRows_0212) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0134
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0133 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0133 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0133.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0133.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0134.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0134 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0134 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0134.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0133.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0134.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0213 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0139.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0140.map (prependEndpoint 12))

theorem tailCover_0213 :
    PlainNodeCoverage [12,4] [] 0 0 1 0 7 tailRows_0213 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    0 0 1 0 7 [(12,1,0),(12,1,1)]
    (fun row => row∈tailRows_0213) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0137
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0139 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0139 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0139.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0139.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0140.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0140 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0140 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0140.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0139.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0140.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0214 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0141.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0142.map (prependEndpoint 17))

theorem tailCover_0214 :
    PlainNodeCoverage [12,4] [] 0 0 1 1 8 tailRows_0214 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    0 0 1 1 8 [(17,0,0),(17,0,1)]
    (fun row => row∈tailRows_0214) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0142
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0141 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0141 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0141.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0141.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0142.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0142 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0142 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0142.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0141.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0142.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0215 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0129.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0130.map (prependEndpoint 2))

theorem tailCover_0215 :
    PlainNodeCoverage [12,4] [] 1 0 0 0 7 tailRows_0215 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    1 0 0 0 7 [(2,0,0),(2,0,1)]
    (fun row => row∈tailRows_0215) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0161
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0129 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0129 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0129.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0129.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0130.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0130 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0130 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0130.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0129.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0130.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0216 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0135.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0136.map (prependEndpoint 6))

theorem tailCover_0216 :
    PlainNodeCoverage [12,4] [] 1 0 0 1 8 tailRows_0216 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    1 0 0 1 8 [(6,1,0),(6,1,1)]
    (fun row => row∈tailRows_0216) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0165
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0135 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0135 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0135.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0135.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0136.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0136 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0136 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0136.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0135.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0136.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0217 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0137.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0138.map (prependEndpoint 12))

theorem tailCover_0217 :
    PlainNodeCoverage [12,4] [] 1 0 1 0 7 tailRows_0217 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    1 0 1 0 7 [(12,0,0),(12,0,1)]
    (fun row => row∈tailRows_0217) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0169
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0137 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0137 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0137.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0137.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0138.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0138 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0138 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0138.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0137.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0138.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0218 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0143.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0144.map (prependEndpoint 16))

theorem tailCover_0218 :
    PlainNodeCoverage [12,4] [] 1 0 1 1 8 tailRows_0218 := by
  apply prefix_cons_cover_of_edges 12 [4] []
    1 0 1 1 8 [(16,1,0),(16,1,1)]
    (fun row => row∈tailRows_0218) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0174
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0143 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0143 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0143.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0143.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0144.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0144 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0144 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0144.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0143.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0144.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0219 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0047.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0048.map (prependEndpoint 1))

theorem tailCover_0219 :
    PlainNodeCoverage [13,13] [] 0 1 0 0 9 tailRows_0219 := by
  apply prefix_cons_cover_of_edges 13 [13] []
    0 1 0 0 9 [(1,1,0),(1,1,1)]
    (fun row => row∈tailRows_0219) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0205
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0047 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0047 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0047.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0047.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0048.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0048 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0048 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0048.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0047.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0048.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0220 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0055.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0056.map (prependEndpoint 11))

theorem tailCover_0220 :
    PlainNodeCoverage [13,13] [] 0 1 1 0 9 tailRows_0220 := by
  apply prefix_cons_cover_of_edges 13 [13] []
    0 1 1 0 9 [(11,1,0),(11,1,1)]
    (fun row => row∈tailRows_0220) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0212
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0055 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0055 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0055.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0055.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0056.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0056 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0056 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0056.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0055.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0056.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0221 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0045.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0046.map (prependEndpoint 1))

theorem tailCover_0221 :
    PlainNodeCoverage [13,13] [] 1 1 0 0 9 tailRows_0221 := by
  apply prefix_cons_cover_of_edges 13 [13] []
    1 1 0 0 9 [(1,0,0),(1,0,1)]
    (fun row => row∈tailRows_0221) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0225
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0045 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0045 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0045.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0045.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0046.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0046 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0046 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0046.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0045.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0046.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0222 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0053.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0054.map (prependEndpoint 11))

theorem tailCover_0222 :
    PlainNodeCoverage [13,13] [] 1 1 1 0 9 tailRows_0222 := by
  apply prefix_cons_cover_of_edges 13 [13] []
    1 1 1 0 9 [(11,0,0),(11,0,1)]
    (fun row => row∈tailRows_0222) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0229
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0053 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0053 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0053.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0053.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0054.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0054 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0054 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0054.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0053.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0054.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0223 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0059.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0060.map (prependEndpoint 2))

theorem tailCover_0223 :
    PlainNodeCoverage [14,14] [] 0 1 0 0 9 tailRows_0223 := by
  apply prefix_cons_cover_of_edges 14 [14] []
    0 1 0 0 9 [(2,0,0),(2,0,1)]
    (fun row => row∈tailRows_0223) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0241
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0059 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0059 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0059.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0059.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0060.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0060 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0060 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0060.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0059.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0060.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

end ClosingSavedEndpointRestrictionTail02
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0112
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0113
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0114
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0115
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0116
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0117
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0118
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0119
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0120
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0121
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0122
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0123
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0124
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0125
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0126
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0127
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0128
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0129
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0130
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0131
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0132
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0133
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0134
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0135
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0136
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0137
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0138
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0139
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0140
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0141
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0142
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0143
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0144
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0145
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0146
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0147
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0148
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0149
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0150
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0151
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0152
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0153
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0154
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0155
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0156
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0157
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0158
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0159
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0160
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0161
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0162
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0163
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0164
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0165
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0166
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0167
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0168
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0169
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0170
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0171
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0172
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0173
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0174
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0175
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0176
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0177
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0178
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0179
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0180
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0181
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0182
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0183
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0184
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0185
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0186
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0187
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0188
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0189
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0190
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0191
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0192
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0193
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0194
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0195
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0196
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0197
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0198
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0199
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0200
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0201
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0202
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0203
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0204
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0205
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0206
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0207
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0208
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0209
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0210
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0211
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0212
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0213
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0214
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0215
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0216
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0217
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0218
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0219
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0220
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0221
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0222
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0223
