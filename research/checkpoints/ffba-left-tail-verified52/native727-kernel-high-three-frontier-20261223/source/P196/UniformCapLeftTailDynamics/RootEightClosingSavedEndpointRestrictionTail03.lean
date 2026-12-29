import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionTail02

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
namespace ClosingSavedEndpointRestrictionTail03

def tailRows_0224 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0063.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0064.map (prependEndpoint 12))

theorem tailCover_0224 :
    PlainNodeCoverage [14,14] [] 0 1 1 0 9 tailRows_0224 := by
  apply prefix_cons_cover_of_edges 14 [14] []
    0 1 1 0 9 [(12,0,0),(12,0,1)]
    (fun row => row∈tailRows_0224) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0244
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0063 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0063 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0063.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0063.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0064.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0064 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0064 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0064.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0063.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0064.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0225 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0061.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0062.map (prependEndpoint 1))

theorem tailCover_0225 :
    PlainNodeCoverage [14,14] [] 1 1 0 0 9 tailRows_0225 := by
  apply prefix_cons_cover_of_edges 14 [14] []
    1 1 0 0 9 [(1,1,0),(1,1,1)]
    (fun row => row∈tailRows_0225) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0255
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0061 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0061 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0061.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0061.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0062.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0062 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0062 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0062.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0061.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0062.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0226 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0065.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0066.map (prependEndpoint 11))

theorem tailCover_0226 :
    PlainNodeCoverage [14,14] [] 1 1 1 0 9 tailRows_0226 := by
  apply prefix_cons_cover_of_edges 14 [14] []
    1 1 1 0 9 [(11,1,0),(11,1,1)]
    (fun row => row∈tailRows_0226) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0258
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0065 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0065 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0065.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0065.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0066.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0066 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0066 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0066.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0065.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0066.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0227 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0069.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0070.map (prependEndpoint 2))

theorem tailCover_0227 :
    PlainNodeCoverage [15,15] [] 0 1 0 0 9 tailRows_0227 := by
  apply prefix_cons_cover_of_edges 15 [15] []
    0 1 0 0 9 [(2,1,0),(2,1,1)]
    (fun row => row∈tailRows_0227) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0269
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0069 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0069 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0069.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0069.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0070.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0070 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0070 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0070.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0069.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0070.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0228 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0073.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0074.map (prependEndpoint 12))

theorem tailCover_0228 :
    PlainNodeCoverage [15,15] [] 0 1 1 0 9 tailRows_0228 := by
  apply prefix_cons_cover_of_edges 15 [15] []
    0 1 1 0 9 [(12,1,0),(12,1,1)]
    (fun row => row∈tailRows_0228) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0271
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0073 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0073 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0073.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0073.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0074.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0074 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0074 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0074.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0073.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0074.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0229 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0067.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0068.map (prependEndpoint 2))

theorem tailCover_0229 :
    PlainNodeCoverage [15,15] [] 1 1 0 0 9 tailRows_0229 := by
  apply prefix_cons_cover_of_edges 15 [15] []
    1 1 0 0 9 [(2,0,0),(2,0,1)]
    (fun row => row∈tailRows_0229) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0281
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0067 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0067 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0067.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0067.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0068.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0068 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0068 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0068.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0067.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0068.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0230 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0071.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0072.map (prependEndpoint 12))

theorem tailCover_0230 :
    PlainNodeCoverage [15,15] [] 1 1 1 0 9 tailRows_0230 := by
  apply prefix_cons_cover_of_edges 15 [15] []
    1 1 1 0 9 [(12,0,0),(12,0,1)]
    (fun row => row∈tailRows_0230) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0284
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0071 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0071 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0071.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0071.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0072.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0072 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0072 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0072.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0071.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0072.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0231 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))

theorem tailCover_0231 :
    PlainNodeCoverage [16,16] [] 0 1 0 0 9 tailRows_0231 := by
  apply prefix_cons_cover_of_edges 16 [16] []
    0 1 0 0 9 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0231) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0291
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0075 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0076 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0232 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))

theorem tailCover_0232 :
    PlainNodeCoverage [16,16] [] 0 1 1 0 9 tailRows_0232 := by
  apply prefix_cons_cover_of_edges 16 [16] []
    0 1 1 0 9 [(13,0,0),(13,0,1)]
    (fun row => row∈tailRows_0232) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0294
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0083 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0084 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0233 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))

theorem tailCover_0233 :
    PlainNodeCoverage [16,16] [] 1 1 0 0 9 tailRows_0233 := by
  apply prefix_cons_cover_of_edges 16 [16] []
    1 1 0 0 9 [(2,1,0),(2,1,1)]
    (fun row => row∈tailRows_0233) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0301
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0077 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0078 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0234 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))

theorem tailCover_0234 :
    PlainNodeCoverage [16,16] [] 1 1 1 0 9 tailRows_0234 := by
  apply prefix_cons_cover_of_edges 16 [16] []
    1 1 1 0 9 [(12,1,0),(12,1,1)]
    (fun row => row∈tailRows_0234) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0304
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0085 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0086 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0235 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3))

theorem tailCover_0235 :
    PlainNodeCoverage [17,17] [] 0 1 0 0 9 tailRows_0235 := by
  apply prefix_cons_cover_of_edges 17 [17] []
    0 1 0 0 9 [(3,1,0),(3,1,1)]
    (fun row => row∈tailRows_0235) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0311
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0093 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0094 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0236 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0101.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0102.map (prependEndpoint 13))

theorem tailCover_0236 :
    PlainNodeCoverage [17,17] [] 0 1 1 0 9 tailRows_0236 := by
  apply prefix_cons_cover_of_edges 17 [17] []
    0 1 1 0 9 [(13,1,0),(13,1,1)]
    (fun row => row∈tailRows_0236) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0314
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0101 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0101 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0101.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0101.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0102.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0102 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0102 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0102.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0101.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0102.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0237 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3))

theorem tailCover_0237 :
    PlainNodeCoverage [17,17] [] 1 1 0 0 9 tailRows_0237 := by
  apply prefix_cons_cover_of_edges 17 [17] []
    1 1 0 0 9 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0237) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0321
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0091 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0092 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0238 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13))

theorem tailCover_0238 :
    PlainNodeCoverage [17,17] [] 1 1 1 0 9 tailRows_0238 := by
  apply prefix_cons_cover_of_edges 17 [17] []
    1 1 1 0 9 [(13,0,0),(13,0,1)]
    (fun row => row∈tailRows_0238) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0324
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0099 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0100 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0239 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0105.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0106.map (prependEndpoint 4))

theorem tailCover_0239 :
    PlainNodeCoverage [18,18] [] 0 1 0 0 9 tailRows_0239 := by
  apply prefix_cons_cover_of_edges 18 [18] []
    0 1 0 0 9 [(4,0,0),(4,0,1)]
    (fun row => row∈tailRows_0239) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0331
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0105 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0105 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0105.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0105.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0106.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0106 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0106 row hRow
    have hLift : prependEndpoint 4 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0106.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0105.map (prependEndpoint 4)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0106.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0240 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0109.map (prependEndpoint 14)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0110.map (prependEndpoint 14))

theorem tailCover_0240 :
    PlainNodeCoverage [18,18] [] 0 1 1 0 9 tailRows_0240 := by
  apply prefix_cons_cover_of_edges 18 [18] []
    0 1 1 0 9 [(14,0,0),(14,0,1)]
    (fun row => row∈tailRows_0240) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0333
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0109 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0109 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0109.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0109.map (prependEndpoint 14)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0110.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0110 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0110 row hRow
    have hLift : prependEndpoint 14 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0110.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0109.map (prependEndpoint 14)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0110.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0241 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0107.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0108.map (prependEndpoint 3))

theorem tailCover_0241 :
    PlainNodeCoverage [18,18] [] 1 1 0 0 9 tailRows_0241 := by
  apply prefix_cons_cover_of_edges 18 [18] []
    1 1 0 0 9 [(3,1,0),(3,1,1)]
    (fun row => row∈tailRows_0241) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0338
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0107 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0107 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0107.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0107.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0108.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0108 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0108 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0108.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0107.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0108.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0242 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0111.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0112.map (prependEndpoint 13))

theorem tailCover_0242 :
    PlainNodeCoverage [18,18] [] 1 1 1 0 9 tailRows_0242 := by
  apply prefix_cons_cover_of_edges 18 [18] []
    1 1 1 0 9 [(13,1,0),(13,1,1)]
    (fun row => row∈tailRows_0242) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0339
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0111 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0111 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0111.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0111.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0112.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0112 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0112 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0112.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0111.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0112.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0243 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0113.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0114.map (prependEndpoint 6))

theorem tailCover_0243 :
    PlainNodeCoverage [2,2] [] 0 0 0 1 0 tailRows_0243 := by
  apply prefix_cons_cover_of_edges 2 [2] []
    0 0 0 1 0 [(6,0,0),(6,0,1)]
    (fun row => row∈tailRows_0243) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0340
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0113 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0113 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0113.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0113.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0114.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0114 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0114 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0114.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0113.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0114.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0244 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0117.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0118.map (prependEndpoint 16))

theorem tailCover_0244 :
    PlainNodeCoverage [2,2] [] 0 0 1 1 0 tailRows_0244 := by
  apply prefix_cons_cover_of_edges 2 [2] []
    0 0 1 1 0 [(16,0,0),(16,0,1)]
    (fun row => row∈tailRows_0244) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0341
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0117 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0117 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0117.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0117.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0118.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0118 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0118 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0118.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0117.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0118.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0245 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0115.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0116.map (prependEndpoint 5))

theorem tailCover_0245 :
    PlainNodeCoverage [2,2] [] 1 0 0 1 0 tailRows_0245 := by
  apply prefix_cons_cover_of_edges 2 [2] []
    1 0 0 1 0 [(5,1,0),(5,1,1)]
    (fun row => row∈tailRows_0245) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0342
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0115 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0115 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0115.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0115.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0116.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0116 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0116 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0116.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0115.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0116.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0246 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0119.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0120.map (prependEndpoint 15))

theorem tailCover_0246 :
    PlainNodeCoverage [2,2] [] 1 0 1 1 0 tailRows_0246 := by
  apply prefix_cons_cover_of_edges 2 [2] []
    1 0 1 1 0 [(15,1,0),(15,1,1)]
    (fun row => row∈tailRows_0246) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0343
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0119 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0119 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0119.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0119.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0120.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0120 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0120 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0120.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0119.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0120.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0247 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1))

theorem tailCover_0247 :
    PlainNodeCoverage [3,1] [] 0 0 0 0 1 tailRows_0247 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 0 0 0 1 [(1,0,0),(1,0,1)]
    (fun row => row∈tailRows_0247) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0345
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0007 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0008 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0248 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5))

theorem tailCover_0248 :
    PlainNodeCoverage [3,1] [] 0 0 0 1 2 tailRows_0248 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 0 0 1 2 [(5,1,0),(5,1,1)]
    (fun row => row∈tailRows_0248) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0349
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0013 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0014 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0249 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11))

theorem tailCover_0249 :
    PlainNodeCoverage [3,1] [] 0 0 1 0 1 tailRows_0249 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 0 1 0 1 [(11,0,0),(11,0,1)]
    (fun row => row∈tailRows_0249) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0351
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0015 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0016 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0250 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15))

theorem tailCover_0250 :
    PlainNodeCoverage [3,1] [] 0 0 1 1 2 tailRows_0250 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 0 1 1 2 [(15,1,0),(15,1,1)]
    (fun row => row∈tailRows_0250) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0354
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0021 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0022 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0251 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1))

theorem tailCover_0251 :
    PlainNodeCoverage [3,1] [] 0 1 0 0 0 tailRows_0251 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 1 0 0 0 [(1,0,0),(1,0,1)]
    (fun row => row∈tailRows_0251) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0356
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0007 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0008 row hRow
    have hLift : prependEndpoint 1 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0007.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0008.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0252 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5))

theorem tailCover_0252 :
    PlainNodeCoverage [3,1] [] 0 1 0 1 1 tailRows_0252 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 1 0 1 1 [(5,1,0),(5,1,1)]
    (fun row => row∈tailRows_0252) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0359
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0013 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0014 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0013.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0014.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0253 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11))

theorem tailCover_0253 :
    PlainNodeCoverage [3,1] [] 0 1 1 0 0 tailRows_0253 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 1 1 0 0 [(11,0,0),(11,0,1)]
    (fun row => row∈tailRows_0253) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0361
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0015 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0016 row hRow
    have hLift : prependEndpoint 11 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0015.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0016.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0254 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15))

theorem tailCover_0254 :
    PlainNodeCoverage [3,1] [] 0 1 1 1 1 tailRows_0254 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    0 1 1 1 1 [(15,1,0),(15,1,1)]
    (fun row => row∈tailRows_0254) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0364
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0021 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0022 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0021.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0022.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0255 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0))

theorem tailCover_0255 :
    PlainNodeCoverage [3,1] [] 1 0 0 0 1 tailRows_0255 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 0 0 0 1 [(0,1,0),(0,1,1)]
    (fun row => row∈tailRows_0255) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0367
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0009 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0010 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0256 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5))

theorem tailCover_0256 :
    PlainNodeCoverage [3,1] [] 1 0 0 1 2 tailRows_0256 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 0 0 1 2 [(5,0,0),(5,0,1)]
    (fun row => row∈tailRows_0256) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0371
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0011 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0012 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0257 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10))

theorem tailCover_0257 :
    PlainNodeCoverage [3,1] [] 1 0 1 0 1 tailRows_0257 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 0 1 0 1 [(10,1,0),(10,1,1)]
    (fun row => row∈tailRows_0257) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0374
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0017 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0018 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0258 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15))

theorem tailCover_0258 :
    PlainNodeCoverage [3,1] [] 1 0 1 1 2 tailRows_0258 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 0 1 1 2 [(15,0,0),(15,0,1)]
    (fun row => row∈tailRows_0258) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0378
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0019 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0020 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0259 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0))

theorem tailCover_0259 :
    PlainNodeCoverage [3,1] [] 1 1 0 0 0 tailRows_0259 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 1 0 0 0 [(0,1,0),(0,1,1)]
    (fun row => row∈tailRows_0259) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0380
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0009 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0010 row hRow
    have hLift : prependEndpoint 0 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0009.map (prependEndpoint 0)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0010.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0260 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5))

theorem tailCover_0260 :
    PlainNodeCoverage [3,1] [] 1 1 0 1 1 tailRows_0260 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 1 0 1 1 [(5,0,0),(5,0,1)]
    (fun row => row∈tailRows_0260) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0383
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0011 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0012 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0011.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0012.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0261 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10))

theorem tailCover_0261 :
    PlainNodeCoverage [3,1] [] 1 1 1 0 0 tailRows_0261 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 1 1 0 0 [(10,1,0),(10,1,1)]
    (fun row => row∈tailRows_0261) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0385
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0017 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0018 row hRow
    have hLift : prependEndpoint 10 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0017.map (prependEndpoint 10)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0018.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0262 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15))

theorem tailCover_0262 :
    PlainNodeCoverage [3,1] [] 1 1 1 1 1 tailRows_0262 := by
  apply prefix_cons_cover_of_edges 3 [1] []
    1 1 1 1 1 [(15,0,0),(15,0,1)]
    (fun row => row∈tailRows_0262) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0388
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0019 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0020 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0019.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0020.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0263 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0047.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0048.map (prependEndpoint 1))

theorem tailCover_0263 :
    PlainNodeCoverage [3,13] [] 0 0 0 0 0 tailRows_0263 := by
  apply prefix_cons_cover_of_edges 3 [13] []
    0 0 0 0 0 [(1,1,0),(1,1,1)]
    (fun row => row∈tailRows_0263) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0344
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

def tailRows_0264 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0049.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0050.map (prependEndpoint 6))

theorem tailCover_0264 :
    PlainNodeCoverage [3,13] [] 0 0 0 1 1 tailRows_0264 := by
  apply prefix_cons_cover_of_edges 3 [13] []
    0 0 0 1 1 [(6,0,0),(6,0,1)]
    (fun row => row∈tailRows_0264) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0348
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0049 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0049 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0049.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0049.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0050.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0050 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0050 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0050.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0049.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0050.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0265 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0045.map (prependEndpoint 1)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0046.map (prependEndpoint 1))

theorem tailCover_0265 :
    PlainNodeCoverage [3,13] [] 1 0 0 0 0 tailRows_0265 := by
  apply prefix_cons_cover_of_edges 3 [13] []
    1 0 0 0 0 [(1,0,0),(1,0,1)]
    (fun row => row∈tailRows_0265) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0366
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

def tailRows_0266 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0051.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0052.map (prependEndpoint 5))

theorem tailCover_0266 :
    PlainNodeCoverage [3,13] [] 1 0 0 1 1 tailRows_0266 := by
  apply prefix_cons_cover_of_edges 3 [13] []
    1 0 0 1 1 [(5,1,0),(5,1,1)]
    (fun row => row∈tailRows_0266) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0370
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0051 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0051 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0051.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0051.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0052.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0052 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0052 row hRow
    have hLift : prependEndpoint 5 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0052.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0051.map (prependEndpoint 5)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0052.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0267 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0053.map (prependEndpoint 11)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0054.map (prependEndpoint 11))

theorem tailCover_0267 :
    PlainNodeCoverage [3,13] [] 1 0 1 0 0 tailRows_0267 := by
  apply prefix_cons_cover_of_edges 3 [13] []
    1 0 1 0 0 [(11,0,0),(11,0,1)]
    (fun row => row∈tailRows_0267) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0373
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

def tailRows_0268 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0057.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0058.map (prependEndpoint 15))

theorem tailCover_0268 :
    PlainNodeCoverage [3,13] [] 1 0 1 1 1 tailRows_0268 := by
  apply prefix_cons_cover_of_edges 3 [13] []
    1 0 1 1 1 [(15,1,0),(15,1,1)]
    (fun row => row∈tailRows_0268) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0377
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0057 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0057 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0057.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0057.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0058.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0058 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0058 row hRow
    have hLift : prependEndpoint 15 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0058.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0057.map (prependEndpoint 15)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0058.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0269 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0123.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0124.map (prependEndpoint 6))

theorem tailCover_0269 :
    PlainNodeCoverage [3,3] [] 0 0 0 1 0 tailRows_0269 := by
  apply prefix_cons_cover_of_edges 3 [3] []
    0 0 0 1 0 [(6,1,0),(6,1,1)]
    (fun row => row∈tailRows_0269) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0347
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0123 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0123 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0123.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0123.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0124.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0124 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0124 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0124.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0123.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0124.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0270 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0127.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0128.map (prependEndpoint 16))

theorem tailCover_0270 :
    PlainNodeCoverage [3,3] [] 0 0 1 1 0 tailRows_0270 := by
  apply prefix_cons_cover_of_edges 3 [3] []
    0 0 1 1 0 [(16,1,0),(16,1,1)]
    (fun row => row∈tailRows_0270) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0353
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0127 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0127 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0127.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0127.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0128.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0128 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0128 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0128.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0127.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0128.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0271 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0121.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0122.map (prependEndpoint 6))

theorem tailCover_0271 :
    PlainNodeCoverage [3,3] [] 1 0 0 1 0 tailRows_0271 := by
  apply prefix_cons_cover_of_edges 3 [3] []
    1 0 0 1 0 [(6,0,0),(6,0,1)]
    (fun row => row∈tailRows_0271) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0369
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0121 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0121 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0121.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0121.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0122.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0122 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0122 row hRow
    have hLift : prependEndpoint 6 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0122.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0121.map (prependEndpoint 6)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0122.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0272 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0125.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0126.map (prependEndpoint 16))

theorem tailCover_0272 :
    PlainNodeCoverage [3,3] [] 1 0 1 1 0 tailRows_0272 := by
  apply prefix_cons_cover_of_edges 3 [3] []
    1 0 1 1 0 [(16,0,0),(16,0,1)]
    (fun row => row∈tailRows_0272) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0376
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0125 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0125 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0125.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0125.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0126.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0126 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0126 row hRow
    have hLift : prependEndpoint 16 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0126.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0125.map (prependEndpoint 16)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0126.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0273 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0145.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0146.map (prependEndpoint 3))

theorem tailCover_0273 :
    PlainNodeCoverage [6,5] [] 0 0 0 0 0 tailRows_0273 := by
  apply prefix_cons_cover_of_edges 6 [5] []
    0 0 0 0 0 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0273) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0436
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0145 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0145 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0145.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0145.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0146.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0146 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0146 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0146.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0145.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0146.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0274 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0151.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0152.map (prependEndpoint 7))

theorem tailCover_0274 :
    PlainNodeCoverage [6,5] [] 0 0 0 1 1 tailRows_0274 := by
  apply prefix_cons_cover_of_edges 6 [5] []
    0 0 0 1 1 [(7,1,0),(7,1,1)]
    (fun row => row∈tailRows_0274) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0440
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0151 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0151 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0151.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0151.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0152.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0152 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0152 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0152.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0151.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0152.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0275 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0147.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0148.map (prependEndpoint 2))

theorem tailCover_0275 :
    PlainNodeCoverage [6,5] [] 1 0 0 0 0 tailRows_0275 := by
  apply prefix_cons_cover_of_edges 6 [5] []
    1 0 0 0 0 [(2,1,0),(2,1,1)]
    (fun row => row∈tailRows_0275) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0463
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0147 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0147 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0147.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0147.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0148.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0148 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0148 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0148.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0147.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0148.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0276 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0149.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0150.map (prependEndpoint 7))

theorem tailCover_0276 :
    PlainNodeCoverage [6,5] [] 1 0 0 1 1 tailRows_0276 := by
  apply prefix_cons_cover_of_edges 6 [5] []
    1 0 0 1 1 [(7,0,0),(7,0,1)]
    (fun row => row∈tailRows_0276) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0467
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0149 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0149 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0149.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0149.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0150.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0150 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0150 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0150.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0149.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0150.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0277 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0153.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0154.map (prependEndpoint 12))

theorem tailCover_0277 :
    PlainNodeCoverage [6,5] [] 1 0 1 0 0 tailRows_0277 := by
  apply prefix_cons_cover_of_edges 6 [5] []
    1 0 1 0 0 [(12,1,0),(12,1,1)]
    (fun row => row∈tailRows_0277) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0471
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0153 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0153 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0153.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0153.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0154.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0154 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0154 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0154.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0153.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0154.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0278 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0155.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0156.map (prependEndpoint 17))

theorem tailCover_0278 :
    PlainNodeCoverage [6,5] [] 1 0 1 1 1 tailRows_0278 := by
  apply prefix_cons_cover_of_edges 6 [5] []
    1 0 1 1 1 [(17,0,0),(17,0,1)]
    (fun row => row∈tailRows_0278) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0475
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0155 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0155 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0155.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0155.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0156.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0156 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0156 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0156.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0155.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0156.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0279 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3))

theorem tailCover_0279 :
    PlainNodeCoverage [7,17] [] 0 0 0 0 0 tailRows_0279 := by
  apply prefix_cons_cover_of_edges 7 [17] []
    0 0 0 0 0 [(3,1,0),(3,1,1)]
    (fun row => row∈tailRows_0279) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0493
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0093 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0094 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0093.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0094.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0280 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0095.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0096.map (prependEndpoint 8))

theorem tailCover_0280 :
    PlainNodeCoverage [7,17] [] 0 0 0 1 1 tailRows_0280 := by
  apply prefix_cons_cover_of_edges 7 [17] []
    0 0 0 1 1 [(8,0,0),(8,0,1)]
    (fun row => row∈tailRows_0280) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0495
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0095 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0095 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0095.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0095.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0096.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0096 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0096 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0096.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0095.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0096.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0281 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3))

theorem tailCover_0281 :
    PlainNodeCoverage [7,17] [] 1 0 0 0 0 tailRows_0281 := by
  apply prefix_cons_cover_of_edges 7 [17] []
    1 0 0 0 0 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0281) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0504
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0091 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0092 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0091.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0092.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0282 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0097.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0098.map (prependEndpoint 7))

theorem tailCover_0282 :
    PlainNodeCoverage [7,17] [] 1 0 0 1 1 tailRows_0282 := by
  apply prefix_cons_cover_of_edges 7 [17] []
    1 0 0 1 1 [(7,1,0),(7,1,1)]
    (fun row => row∈tailRows_0282) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0506
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0097 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0097 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0097.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0097.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0098.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0098 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0098 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0098.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0097.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0098.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0283 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13))

theorem tailCover_0283 :
    PlainNodeCoverage [7,17] [] 1 0 1 0 0 tailRows_0283 := by
  apply prefix_cons_cover_of_edges 7 [17] []
    1 0 1 0 0 [(13,0,0),(13,0,1)]
    (fun row => row∈tailRows_0283) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0508
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0099 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0100 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0099.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0100.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0284 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0103.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0104.map (prependEndpoint 17))

theorem tailCover_0284 :
    PlainNodeCoverage [7,17] [] 1 0 1 1 1 tailRows_0284 := by
  apply prefix_cons_cover_of_edges 7 [17] []
    1 0 1 1 1 [(17,1,0),(17,1,1)]
    (fun row => row∈tailRows_0284) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0510
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0103 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0103 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0103.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0103.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0104.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0104 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0104 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0104.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0103.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0104.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0285 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0173.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0174.map (prependEndpoint 9))

theorem tailCover_0285 :
    PlainNodeCoverage [8,8] [] 0 0 0 1 0 tailRows_0285 := by
  apply prefix_cons_cover_of_edges 8 [8] []
    0 0 0 1 0 [(9,0,0),(9,0,1)]
    (fun row => row∈tailRows_0285) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0520
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0173 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0173 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0173.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0173.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0174.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0174 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0174 row hRow
    have hLift : prependEndpoint 9 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0174.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0173.map (prependEndpoint 9)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0174.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0286 : List EndpointRow := []

theorem tailCover_0286 :
    PlainNodeCoverage [8,8] [] 0 0 1 1 0 tailRows_0286 := by
  exact empty_plain_node_coverage 8 [8] [] 0 0 1 1 0 UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0523

def tailRows_0287 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0175.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0176.map (prependEndpoint 8))

theorem tailCover_0287 :
    PlainNodeCoverage [8,8] [] 1 0 0 1 0 tailRows_0287 := by
  apply prefix_cons_cover_of_edges 8 [8] []
    1 0 0 1 0 [(8,1,0),(8,1,1)]
    (fun row => row∈tailRows_0287) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0532
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0175 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0175 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0175.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0175.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0176.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0176 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0176 row hRow
    have hLift : prependEndpoint 8 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0176.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0175.map (prependEndpoint 8)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0176.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0288 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0177.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0178.map (prependEndpoint 18))

theorem tailCover_0288 :
    PlainNodeCoverage [8,8] [] 1 0 1 1 0 tailRows_0288 := by
  apply prefix_cons_cover_of_edges 8 [8] []
    1 0 1 1 0 [(18,1,0),(18,1,1)]
    (fun row => row∈tailRows_0288) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0535
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0177 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0177 row hRow
    have hLift : prependEndpoint 18 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0177.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0177.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0178.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0178 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0178 row hRow
    have hLift : prependEndpoint 18 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0178.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0177.map (prependEndpoint 18)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0178.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0289 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))

theorem tailCover_0289 :
    PlainNodeCoverage [9,16] [] 0 0 0 0 3 tailRows_0289 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 0 0 0 3 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0289) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0540
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0075 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0076 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0290 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7))

theorem tailCover_0290 :
    PlainNodeCoverage [9,16] [] 0 0 0 1 4 tailRows_0290 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 0 0 1 4 [(7,1,0),(7,1,1)]
    (fun row => row∈tailRows_0290) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0542
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0081 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0082 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0291 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))

theorem tailCover_0291 :
    PlainNodeCoverage [9,16] [] 0 0 1 0 3 tailRows_0291 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 0 1 0 3 [(13,0,0),(13,0,1)]
    (fun row => row∈tailRows_0291) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0543
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0083 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0084 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0292 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17))

theorem tailCover_0292 :
    PlainNodeCoverage [9,16] [] 0 0 1 1 4 tailRows_0292 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 0 1 1 4 [(17,1,0),(17,1,1)]
    (fun row => row∈tailRows_0292) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0545
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0089 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0090 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0293 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))

theorem tailCover_0293 :
    PlainNodeCoverage [9,16] [] 0 1 0 0 2 tailRows_0293 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 1 0 0 2 [(3,0,0),(3,0,1)]
    (fun row => row∈tailRows_0293) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0546
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0075 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0076 row hRow
    have hLift : prependEndpoint 3 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0075.map (prependEndpoint 3)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0076.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0294 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7))

theorem tailCover_0294 :
    PlainNodeCoverage [9,16] [] 0 1 0 1 3 tailRows_0294 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 1 0 1 3 [(7,1,0),(7,1,1)]
    (fun row => row∈tailRows_0294) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0548
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0081 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0082 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0081.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0082.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0295 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))

theorem tailCover_0295 :
    PlainNodeCoverage [9,16] [] 0 1 1 0 2 tailRows_0295 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 1 1 0 2 [(13,0,0),(13,0,1)]
    (fun row => row∈tailRows_0295) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0549
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0083 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0084 row hRow
    have hLift : prependEndpoint 13 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0083.map (prependEndpoint 13)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0084.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0296 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17))

theorem tailCover_0296 :
    PlainNodeCoverage [9,16] [] 0 1 1 1 3 tailRows_0296 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    0 1 1 1 3 [(17,1,0),(17,1,1)]
    (fun row => row∈tailRows_0296) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0551
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0089 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0090 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0089.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0090.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0297 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))

theorem tailCover_0297 :
    PlainNodeCoverage [9,16] [] 1 0 0 0 3 tailRows_0297 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 0 0 0 3 [(2,1,0),(2,1,1)]
    (fun row => row∈tailRows_0297) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0552
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0077 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0078 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0298 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7))

theorem tailCover_0298 :
    PlainNodeCoverage [9,16] [] 1 0 0 1 4 tailRows_0298 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 0 0 1 4 [(7,0,0),(7,0,1)]
    (fun row => row∈tailRows_0298) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0554
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0079 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0080 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0299 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))

theorem tailCover_0299 :
    PlainNodeCoverage [9,16] [] 1 0 1 0 3 tailRows_0299 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 0 1 0 3 [(12,1,0),(12,1,1)]
    (fun row => row∈tailRows_0299) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0555
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0085 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0086 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0300 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17))

theorem tailCover_0300 :
    PlainNodeCoverage [9,16] [] 1 0 1 1 4 tailRows_0300 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 0 1 1 4 [(17,0,0),(17,0,1)]
    (fun row => row∈tailRows_0300) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0557
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0087 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0088 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0301 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))

theorem tailCover_0301 :
    PlainNodeCoverage [9,16] [] 1 1 0 0 2 tailRows_0301 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 1 0 0 2 [(2,1,0),(2,1,1)]
    (fun row => row∈tailRows_0301) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0558
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0077 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0078 row hRow
    have hLift : prependEndpoint 2 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0077.map (prependEndpoint 2)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0078.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0302 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7))

theorem tailCover_0302 :
    PlainNodeCoverage [9,16] [] 1 1 0 1 3 tailRows_0302 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 1 0 1 3 [(7,0,0),(7,0,1)]
    (fun row => row∈tailRows_0302) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0560
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0079 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0080 row hRow
    have hLift : prependEndpoint 7 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0079.map (prependEndpoint 7)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0080.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0303 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))

theorem tailCover_0303 :
    PlainNodeCoverage [9,16] [] 1 1 1 0 2 tailRows_0303 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 1 1 0 2 [(12,1,0),(12,1,1)]
    (fun row => row∈tailRows_0303) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0561
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0085 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0086 row hRow
    have hLift : prependEndpoint 12 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0085.map (prependEndpoint 12)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0086.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def tailRows_0304 : List EndpointRow := (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17))

theorem tailCover_0304 :
    PlainNodeCoverage [9,16] [] 1 1 1 1 3 tailRows_0304 := by
  apply prefix_cons_cover_of_edges 9 [16] []
    1 1 1 1 3 [(17,0,0),(17,0,1)]
    (fun row => row∈tailRows_0304) UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0563
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0087 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088 := UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailCover_0088 row hRow
    have hLift : prependEndpoint 17 row∈UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0087.map (prependEndpoint 17)) ++ (UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail01.tailRows_0088.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

end ClosingSavedEndpointRestrictionTail03
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0224
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0225
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0226
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0227
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0228
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0229
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0230
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0231
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0232
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0233
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0234
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0235
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0236
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0237
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0238
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0239
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0240
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0241
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0242
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0243
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0244
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0245
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0246
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0247
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0248
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0249
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0250
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0251
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0252
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0253
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0254
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0255
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0256
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0257
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0258
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0259
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0260
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0261
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0262
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0263
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0264
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0265
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0266
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0267
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0268
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0269
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0270
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0271
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0272
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0273
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0274
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0275
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0276
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0277
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0278
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0279
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0280
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0281
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0282
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0283
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0284
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0285
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0286
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0287
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0288
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0289
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0290
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0291
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0292
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0293
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0294
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0295
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0296
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0297
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0298
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0299
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0300
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0301
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0302
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0303
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0304
