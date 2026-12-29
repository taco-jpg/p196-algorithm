import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenAnnotatedTerminalPrefix

/-! Complete original saved q7 query2174 coverage.
All original edges, duplicate paths and endpoint coordinates are retained.
The strict/full-cut terminal disjunction is retained literally.
The finite Boolean cover is a new Lean obligation, not an executed diagnostic.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open PhaseSevenAnnotatedTerminalPrefix
open Q7Query2174Cells01 Q7Query2174Cells02 Q7Query2174Cells03
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q7MemoizedFilteredQuery2174

def savedTarget : List Nat := [15,13,10,10,10,4,3,12,14,14]
def savedOutputs : List EndpointRow := [([13,12,11,12,11,9,11,9,2,9],0,0)]

private def rows_140 : List EndpointRow := [([],0,0)]

private theorem cover_140 :
    PlainNodeCoverage [] [] 0 1 0 0 8 rows_140 :=
  plain_node_nil [] 0 1 0 0 8 rows_140 List.mem_cons_self

private def rows_141 : List EndpointRow := [([],0,1)]

private theorem cover_141 :
    PlainNodeCoverage [] [] 0 1 0 1 9 rows_141 :=
  plain_node_nil [] 0 1 0 1 9 rows_141 List.mem_cons_self

private def rows_142 : List EndpointRow := [([],1,0)]

private theorem cover_142 :
    PlainNodeCoverage [] [] 0 1 1 0 8 rows_142 :=
  plain_node_nil [] 0 1 1 0 8 rows_142 List.mem_cons_self

private def rows_143 : List EndpointRow := [([],1,1)]

private theorem cover_143 :
    PlainNodeCoverage [] [] 0 1 1 1 9 rows_143 :=
  plain_node_nil [] 0 1 1 1 9 rows_143 List.mem_cons_self

private def rows_144 : List EndpointRow := [([],1,0)]

private theorem cover_144 :
    PlainNodeCoverage [] [] 1 1 1 0 8 rows_144 :=
  plain_node_nil [] 1 1 1 0 8 rows_144 List.mem_cons_self

private def rows_145 : List EndpointRow := [([],1,1)]

private theorem cover_145 :
    PlainNodeCoverage [] [] 1 1 1 1 9 rows_145 :=
  plain_node_nil [] 1 1 1 1 9 rows_145 List.mem_cons_self

private def rows_146 : List EndpointRow := [([],0,0)]

private theorem cover_146 :
    PlainNodeCoverage [] [] 1 0 0 0 9 rows_146 :=
  plain_node_nil [] 1 0 0 0 9 rows_146 List.mem_cons_self

private def rows_147 : List EndpointRow := [([],0,0)]

private theorem cover_147 :
    PlainNodeCoverage [] [] 0 0 0 0 9 rows_147 :=
  plain_node_nil [] 0 0 0 0 9 rows_147 List.mem_cons_self

private def rows_148 : List EndpointRow := [([],1,0)]

private theorem cover_148 :
    PlainNodeCoverage [] [] 0 0 1 0 9 rows_148 :=
  plain_node_nil [] 0 0 1 0 9 rows_148 List.mem_cons_self

private def rows_155 : List EndpointRow := [([],1,0)]

private theorem cover_155 :
    PlainNodeCoverage [] [] 1 0 1 0 9 rows_155 :=
  plain_node_nil [] 1 0 1 0 9 rows_155 List.mem_cons_self

private def rows_13353 : List EndpointRow := []

private theorem cover_13353 :
    PlainNodeCoverage [14] [] 0 1 0 0 4 rows_13353 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 1 0 0 4
    [] (fun row => row∈rows_13353) cell_000
  intro edge hEdge
  cases hEdge

private def rows_13354 : List EndpointRow := (rows_140.map (prependEndpoint 9)) ++ (rows_141.map (prependEndpoint 9))

private theorem cover_13354 :
    PlainNodeCoverage [14] [] 0 1 0 1 5 rows_13354 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 1 0 1 5
    [(9,0,0),(9,0,1)] (fun row => row∈rows_13354) cell_001
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_13354
    intro row hRow
    have hMember : row∈rows_140 := cover_140 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_13354
    intro row hRow
    have hMember : row∈rows_141 := cover_141 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_13363 : List EndpointRow := []

private theorem cover_13363 :
    PlainNodeCoverage [14] [] 1 1 0 0 4 rows_13363 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 0 0 4
    [] (fun row => row∈rows_13363) cell_002
  intro edge hEdge
  cases hEdge

private def rows_13364 : List EndpointRow := (rows_142.map (prependEndpoint 8)) ++ (rows_143.map (prependEndpoint 8))

private theorem cover_13364 :
    PlainNodeCoverage [14] [] 1 1 0 1 5 rows_13364 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 0 1 5
    [(8,1,0),(8,1,1)] (fun row => row∈rows_13364) cell_003
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_13364
    intro row hRow
    have hMember : row∈rows_142 := cover_142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_13364
    intro row hRow
    have hMember : row∈rows_143 := cover_143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_13391 : List EndpointRow := []

private theorem cover_13391 :
    PlainNodeCoverage [14] [] 1 1 1 0 4 rows_13391 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 1 0 4
    [] (fun row => row∈rows_13391) cell_004
  intro edge hEdge
  cases hEdge

private def rows_13392 : List EndpointRow := (rows_144.map (prependEndpoint 18)) ++ (rows_145.map (prependEndpoint 18))

private theorem cover_13392 :
    PlainNodeCoverage [14] [] 1 1 1 1 5 rows_13392 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 1 1 5
    [(18,1,0),(18,1,1)] (fun row => row∈rows_13392) cell_005
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_13392
    intro row hRow
    have hMember : row∈rows_144 := cover_144 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_13392
    intro row hRow
    have hMember : row∈rows_145 := cover_145 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_14350 : List EndpointRow := (rows_148.map (prependEndpoint 9)) ++ (rows_155.map (prependEndpoint 14))

private theorem cover_14350 :
    PlainNodeCoverage [14] [] 0 0 1 0 5 rows_14350 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 1 0 5
    [(9,1,0),(14,1,0)] (fun row => row∈rows_14350) cell_006
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 0 9 →
          prependEndpoint 9 row∈rows_14350
    intro row hRow
    have hMember : row∈rows_148 := cover_148 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 0 9 →
          prependEndpoint 14 row∈rows_14350
    intro row hRow
    have hMember : row∈rows_155 := cover_155 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_14351 : List EndpointRow := []

private theorem cover_14351 :
    PlainNodeCoverage [14] [] 0 0 1 1 6 rows_14351 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 1 1 6
    [] (fun row => row∈rows_14351) cell_007
  intro edge hEdge
  cases hEdge

private def rows_14355 : List EndpointRow := (rows_146.map (prependEndpoint 14))

private theorem cover_14355 :
    PlainNodeCoverage [14] [] 1 0 1 0 5 rows_14355 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 1 0 5
    [(14,0,0)] (fun row => row∈rows_14355) cell_008
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 0 9 →
          prependEndpoint 14 row∈rows_14355
    intro row hRow
    have hMember : row∈rows_146 := cover_146 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_14356 : List EndpointRow := (rows_144.map (prependEndpoint 18)) ++ (rows_145.map (prependEndpoint 18))

private theorem cover_14356 :
    PlainNodeCoverage [14] [] 1 0 1 1 6 rows_14356 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 1 1 6
    [(18,1,0),(18,1,1)] (fun row => row∈rows_14356) cell_009
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_14356
    intro row hRow
    have hMember : row∈rows_144 := cover_144 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_14356
    intro row hRow
    have hMember : row∈rows_145 := cover_145 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_14361 : List EndpointRow := (rows_148.map (prependEndpoint 4))

private theorem cover_14361 :
    PlainNodeCoverage [14] [] 0 0 0 0 5 rows_14361 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 0 0 5
    [(4,1,0)] (fun row => row∈rows_14361) cell_010
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 0 9 →
          prependEndpoint 4 row∈rows_14361
    intro row hRow
    have hMember : row∈rows_148 := cover_148 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_14362 : List EndpointRow := (rows_140.map (prependEndpoint 9)) ++ (rows_141.map (prependEndpoint 9))

private theorem cover_14362 :
    PlainNodeCoverage [14] [] 0 0 0 1 6 rows_14362 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 0 1 6
    [(9,0,0),(9,0,1)] (fun row => row∈rows_14362) cell_011
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_14362
    intro row hRow
    have hMember : row∈rows_140 := cover_140 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_14362
    intro row hRow
    have hMember : row∈rows_141 := cover_141 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_14366 : List EndpointRow := (rows_147.map (prependEndpoint 4)) ++ (rows_146.map (prependEndpoint 9))

private theorem cover_14366 :
    PlainNodeCoverage [14] [] 1 0 0 0 5 rows_14366 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 0 0 5
    [(4,0,0),(9,0,0)] (fun row => row∈rows_14366) cell_012
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 0 9 →
          prependEndpoint 4 row∈rows_14366
    intro row hRow
    have hMember : row∈rows_147 := cover_147 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 0 9 →
          prependEndpoint 9 row∈rows_14366
    intro row hRow
    have hMember : row∈rows_146 := cover_146 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_14367 : List EndpointRow := (rows_142.map (prependEndpoint 8)) ++ (rows_143.map (prependEndpoint 8))

private theorem cover_14367 :
    PlainNodeCoverage [14] [] 1 0 0 1 6 rows_14367 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 0 1 6
    [(8,1,0),(8,1,1)] (fun row => row∈rows_14367) cell_013
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_14367
    intro row hRow
    have hMember : row∈rows_142 := cover_142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_14367
    intro row hRow
    have hMember : row∈rows_143 := cover_143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23001 : List EndpointRow := (rows_14350.map (prependEndpoint 2)) ++ (rows_14351.map (prependEndpoint 2))

private theorem cover_23001 :
    PlainNodeCoverage [14,14] [] 0 0 0 0 9 rows_23001 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 0 0 0 0 9
    [(2,1,0),(2,1,1)] (fun row => row∈rows_23001) cell_014
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_23001
    intro row hRow
    have hMember : row∈rows_14350 := cover_14350 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_23001
    intro row hRow
    have hMember : row∈rows_14351 := cover_14351 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23002 : List EndpointRow := (rows_14361.map (prependEndpoint 2)) ++ (rows_14362.map (prependEndpoint 2))

private theorem cover_23002 :
    PlainNodeCoverage [14,14] [] 1 0 0 0 9 rows_23002 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 1 0 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_23002) cell_015
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_23002
    intro row hRow
    have hMember : row∈rows_14361 := cover_14361 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_23002
    intro row hRow
    have hMember : row∈rows_14362 := cover_14362 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23004 : List EndpointRow := (rows_14355.map (prependEndpoint 12)) ++ (rows_14356.map (prependEndpoint 12))

private theorem cover_23004 :
    PlainNodeCoverage [14,14] [] 0 1 1 0 8 rows_23004 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 0 1 1 0 8
    [(12,1,0),(12,1,1)] (fun row => row∈rows_23004) cell_016
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_23004
    intro row hRow
    have hMember : row∈rows_14355 := cover_14355 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_23004
    intro row hRow
    have hMember : row∈rows_14356 := cover_14356 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23005 : List EndpointRow := (rows_13363.map (prependEndpoint 17)) ++ (rows_13364.map (prependEndpoint 17))

private theorem cover_23005 :
    PlainNodeCoverage [14,14] [] 0 1 1 1 9 rows_23005 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 0 1 1 1 9
    [(17,0,0),(17,0,1)] (fun row => row∈rows_23005) cell_017
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_23005
    intro row hRow
    have hMember : row∈rows_13363 := cover_13363 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_23005
    intro row hRow
    have hMember : row∈rows_13364 := cover_13364 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23009 : List EndpointRow := (rows_14366.map (prependEndpoint 12)) ++ (rows_14367.map (prependEndpoint 12))

private theorem cover_23009 :
    PlainNodeCoverage [14,14] [] 1 1 1 0 8 rows_23009 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 1 1 1 0 8
    [(12,0,0),(12,0,1)] (fun row => row∈rows_23009) cell_018
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_23009
    intro row hRow
    have hMember : row∈rows_14366 := cover_14366 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_23009
    intro row hRow
    have hMember : row∈rows_14367 := cover_14367 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23010 : List EndpointRow := (rows_13391.map (prependEndpoint 16)) ++ (rows_13392.map (prependEndpoint 16))

private theorem cover_23010 :
    PlainNodeCoverage [14,14] [] 1 1 1 1 9 rows_23010 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 1 1 1 1 9
    [(16,1,0),(16,1,1)] (fun row => row∈rows_23010) cell_019
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_23010
    intro row hRow
    have hMember : row∈rows_13391 := cover_13391 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_23010
    intro row hRow
    have hMember : row∈rows_13392 := cover_13392 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23022 : List EndpointRow := (rows_14355.map (prependEndpoint 12)) ++ (rows_14356.map (prependEndpoint 12))

private theorem cover_23022 :
    PlainNodeCoverage [14,14] [] 0 0 1 0 9 rows_23022 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 0 0 1 0 9
    [(12,1,0),(12,1,1)] (fun row => row∈rows_23022) cell_020
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_23022
    intro row hRow
    have hMember : row∈rows_14355 := cover_14355 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_23022
    intro row hRow
    have hMember : row∈rows_14356 := cover_14356 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23023 : List EndpointRow := (rows_14366.map (prependEndpoint 12)) ++ (rows_14367.map (prependEndpoint 12))

private theorem cover_23023 :
    PlainNodeCoverage [14,14] [] 1 0 1 0 9 rows_23023 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 1 0 1 0 9
    [(12,0,0),(12,0,1)] (fun row => row∈rows_23023) cell_021
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_23023
    intro row hRow
    have hMember : row∈rows_14366 := cover_14366 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_23023
    intro row hRow
    have hMember : row∈rows_14367 := cover_14367 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23028 : List EndpointRow := (rows_14350.map (prependEndpoint 2)) ++ (rows_14351.map (prependEndpoint 2))

private theorem cover_23028 :
    PlainNodeCoverage [14,14] [] 0 1 0 0 8 rows_23028 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 0 1 0 0 8
    [(2,1,0),(2,1,1)] (fun row => row∈rows_23028) cell_022
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_23028
    intro row hRow
    have hMember : row∈rows_14350 := cover_14350 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_23028
    intro row hRow
    have hMember : row∈rows_14351 := cover_14351 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23029 : List EndpointRow := (rows_13353.map (prependEndpoint 7)) ++ (rows_13354.map (prependEndpoint 7))

private theorem cover_23029 :
    PlainNodeCoverage [14,14] [] 0 1 0 1 9 rows_23029 := by
  apply prefix_cons_cover_of_edges 14 [14] [] 0 1 0 1 9
    [(7,0,0),(7,0,1)] (fun row => row∈rows_23029) cell_023
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_23029
    intro row hRow
    have hMember : row∈rows_13353 := cover_13353 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_23029
    intro row hRow
    have hMember : row∈rows_13354 := cover_13354 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23097 : List EndpointRow := (rows_23001.map (prependEndpoint 4)) ++ (rows_23002.map (prependEndpoint 9))

private theorem cover_23097 :
    PlainNodeCoverage [12,14,14] [] 1 0 0 0 3 rows_23097 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (fun row => row∈rows_23097) cell_024
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 0 0 0 9 →
          prependEndpoint 4 row∈rows_23097
    intro row hRow
    have hMember : row∈rows_23001 := cover_23001 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 1 0 0 0 9 →
          prependEndpoint 9 row∈rows_23097
    intro row hRow
    have hMember : row∈rows_23002 := cover_23002 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23098 : List EndpointRow := (rows_23004.map (prependEndpoint 8)) ++ (rows_23005.map (prependEndpoint 8))

private theorem cover_23098 :
    PlainNodeCoverage [12,14,14] [] 1 0 0 1 4 rows_23098 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (fun row => row∈rows_23098) cell_025
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_23098
    intro row hRow
    have hMember : row∈rows_23004 := cover_23004 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_23098
    intro row hRow
    have hMember : row∈rows_23005 := cover_23005 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23099 : List EndpointRow := (rows_23097.map (prependEndpoint 11)) ++ (rows_23098.map (prependEndpoint 11))

private theorem cover_23099 :
    PlainNodeCoverage [3,12,14,14] [] 1 0 1 0 0 rows_23099 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 1 0 1 0 0
    [(11,0,0),(11,0,1)] (fun row => row∈rows_23099) cell_026
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_23099
    intro row hRow
    have hMember : row∈rows_23097 := cover_23097 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_23099
    intro row hRow
    have hMember : row∈rows_23098 := cover_23098 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23100 : List EndpointRow := []

private theorem cover_23100 :
    PlainNodeCoverage [12,14,14] [] 1 1 1 0 2 rows_23100 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 1 1 1 0 2
    [] (fun row => row∈rows_23100) cell_027
  intro edge hEdge
  cases hEdge

private def rows_23101 : List EndpointRow := (rows_23009.map (prependEndpoint 18)) ++ (rows_23010.map (prependEndpoint 18))

private theorem cover_23101 :
    PlainNodeCoverage [12,14,14] [] 1 1 1 1 3 rows_23101 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (fun row => row∈rows_23101) cell_028
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_23101
    intro row hRow
    have hMember : row∈rows_23009 := cover_23009 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_23101
    intro row hRow
    have hMember : row∈rows_23010 := cover_23010 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23102 : List EndpointRow := (rows_23100.map (prependEndpoint 15)) ++ (rows_23101.map (prependEndpoint 15))

private theorem cover_23102 :
    PlainNodeCoverage [3,12,14,14] [] 1 0 1 1 1 rows_23102 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 1 0 1 1 1
    [(15,1,0),(15,1,1)] (fun row => row∈rows_23102) cell_029
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_23102
    intro row hRow
    have hMember : row∈rows_23100 := cover_23100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_23102
    intro row hRow
    have hMember : row∈rows_23101 := cover_23101 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23103 : List EndpointRow := (rows_23099.map (prependEndpoint 9)) ++ (rows_23102.map (prependEndpoint 9))

private theorem cover_23103 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 0 1 0 4 rows_23103 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 0 1 0 4
    [(9,1,0),(9,1,1)] (fun row => row∈rows_23103) cell_030
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_23103
    intro row hRow
    have hMember : row∈rows_23099 := cover_23099 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_23103
    intro row hRow
    have hMember : row∈rows_23102 := cover_23102 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23104 : List EndpointRow := []

private theorem cover_23104 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 0 1 1 5 rows_23104 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 0 1 1 5
    [] (fun row => row∈rows_23104) cell_031
  intro edge hEdge
  cases hEdge

private def rows_23105 : List EndpointRow := (rows_23103.map (prependEndpoint 11)) ++ (rows_23104.map (prependEndpoint 11))

private theorem cover_23105 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 0 1 0 6 rows_23105 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 0 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_23105) cell_032
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_23105
    intro row hRow
    have hMember : row∈rows_23103 := cover_23103 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_23105
    intro row hRow
    have hMember : row∈rows_23104 := cover_23104 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23106 : List EndpointRow := []

private theorem cover_23106 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 1 0 0 3 rows_23106 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 1 0 0 3
    [] (fun row => row∈rows_23106) cell_033
  intro edge hEdge
  cases hEdge

private def rows_23107 : List EndpointRow := []

private theorem cover_23107 :
    PlainNodeCoverage [12,14,14] [] 0 1 0 0 2 rows_23107 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 1 0 0 2
    [] (fun row => row∈rows_23107) cell_034
  intro edge hEdge
  cases hEdge

private def rows_23108 : List EndpointRow := (rows_23028.map (prependEndpoint 9)) ++ (rows_23029.map (prependEndpoint 9))

private theorem cover_23108 :
    PlainNodeCoverage [12,14,14] [] 0 1 0 1 3 rows_23108 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (fun row => row∈rows_23108) cell_035
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_23108
    intro row hRow
    have hMember : row∈rows_23028 := cover_23028 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_23108
    intro row hRow
    have hMember : row∈rows_23029 := cover_23029 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23109 : List EndpointRow := (rows_23107.map (prependEndpoint 6)) ++ (rows_23108.map (prependEndpoint 6))

private theorem cover_23109 :
    PlainNodeCoverage [3,12,14,14] [] 0 1 0 1 0 rows_23109 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 0 1 0 1 0
    [(6,0,0),(6,0,1)] (fun row => row∈rows_23109) cell_036
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_23109
    intro row hRow
    have hMember : row∈rows_23107 := cover_23107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_23109
    intro row hRow
    have hMember : row∈rows_23108 := cover_23108 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23110 : List EndpointRow := []

private theorem cover_23110 :
    PlainNodeCoverage [12,14,14] [] 0 1 1 0 2 rows_23110 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 1 1 0 2
    [] (fun row => row∈rows_23110) cell_037
  intro edge hEdge
  cases hEdge

private def rows_23111 : List EndpointRow := []

private theorem cover_23111 :
    PlainNodeCoverage [12,14,14] [] 0 1 1 1 3 rows_23111 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 1 1 1 3
    [] (fun row => row∈rows_23111) cell_038
  intro edge hEdge
  cases hEdge

private def rows_23112 : List EndpointRow := (rows_23110.map (prependEndpoint 5)) ++ (rows_23111.map (prependEndpoint 5))

private theorem cover_23112 :
    PlainNodeCoverage [3,12,14,14] [] 1 1 0 1 0 rows_23112 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 1 1 0 1 0
    [(5,1,0),(5,1,1)] (fun row => row∈rows_23112) cell_039
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_23112
    intro row hRow
    have hMember : row∈rows_23110 := cover_23110 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_23112
    intro row hRow
    have hMember : row∈rows_23111 := cover_23111 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23113 : List EndpointRow := (rows_23109.map (prependEndpoint 4)) ++ (rows_23112.map (prependEndpoint 9))

private theorem cover_23113 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 1 0 1 4 rows_23113 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 1 0 1 4
    [(4,0,1),(9,0,1)] (fun row => row∈rows_23113) cell_040
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 0 1 0 1 0 →
          prependEndpoint 4 row∈rows_23113
    intro row hRow
    have hMember : row∈rows_23109 := cover_23109 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 1 0 1 0 →
          prependEndpoint 9 row∈rows_23113
    intro row hRow
    have hMember : row∈rows_23112 := cover_23112 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23114 : List EndpointRow := (rows_23106.map (prependEndpoint 16)) ++ (rows_23113.map (prependEndpoint 16))

private theorem cover_23114 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 0 1 1 7 rows_23114 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 0 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_23114) cell_041
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_23114
    intro row hRow
    have hMember : row∈rows_23106 := cover_23106 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_23114
    intro row hRow
    have hMember : row∈rows_23113 := cover_23113 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23115 : List EndpointRow := (rows_23105.map (prependEndpoint 12)) ++ (rows_23114.map (prependEndpoint 12))

private theorem cover_23115 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 0 1 0 4 rows_23115 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun row => row∈rows_23115) cell_042
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_23115
    intro row hRow
    have hMember : row∈rows_23105 := cover_23105 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_23115
    intro row hRow
    have hMember : row∈rows_23114 := cover_23114 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23116 : List EndpointRow := (rows_23022.map (prependEndpoint 4))

private theorem cover_23116 :
    PlainNodeCoverage [12,14,14] [] 0 0 0 0 3 rows_23116 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 0 0 0 3
    [(4,1,0)] (fun row => row∈rows_23116) cell_043
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 0 1 0 9 →
          prependEndpoint 4 row∈rows_23116
    intro row hRow
    have hMember : row∈rows_23022 := cover_23022 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_23117 : List EndpointRow := (rows_23028.map (prependEndpoint 9)) ++ (rows_23029.map (prependEndpoint 9))

private theorem cover_23117 :
    PlainNodeCoverage [12,14,14] [] 0 0 0 1 4 rows_23117 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (fun row => row∈rows_23117) cell_044
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_23117
    intro row hRow
    have hMember : row∈rows_23028 := cover_23028 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_23117
    intro row hRow
    have hMember : row∈rows_23029 := cover_23029 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23118 : List EndpointRow := (rows_23116.map (prependEndpoint 1)) ++ (rows_23117.map (prependEndpoint 1))

private theorem cover_23118 :
    PlainNodeCoverage [3,12,14,14] [] 1 0 0 0 0 rows_23118 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 1 0 0 0 0
    [(1,0,0),(1,0,1)] (fun row => row∈rows_23118) cell_045
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_23118
    intro row hRow
    have hMember : row∈rows_23116 := cover_23116 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_23118
    intro row hRow
    have hMember : row∈rows_23117 := cover_23117 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23119 : List EndpointRow := (rows_23110.map (prependEndpoint 5)) ++ (rows_23111.map (prependEndpoint 5))

private theorem cover_23119 :
    PlainNodeCoverage [3,12,14,14] [] 1 0 0 1 1 rows_23119 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 1 0 0 1 1
    [(5,1,0),(5,1,1)] (fun row => row∈rows_23119) cell_046
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_23119
    intro row hRow
    have hMember : row∈rows_23110 := cover_23110 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_23119
    intro row hRow
    have hMember : row∈rows_23111 := cover_23111 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23120 : List EndpointRow := (rows_23118.map (prependEndpoint 10)) ++ (rows_23119.map (prependEndpoint 10))

private theorem cover_23120 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 0 1 0 4 rows_23120 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 0 1 0 4
    [(10,0,0),(10,0,1)] (fun row => row∈rows_23120) cell_047
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_23120
    intro row hRow
    have hMember : row∈rows_23118 := cover_23118 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_23120
    intro row hRow
    have hMember : row∈rows_23119 := cover_23119 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23121 : List EndpointRow := []

private theorem cover_23121 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 0 1 1 5 rows_23121 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 0 1 1 5
    [] (fun row => row∈rows_23121) cell_048
  intro edge hEdge
  cases hEdge

private def rows_23122 : List EndpointRow := (rows_23120.map (prependEndpoint 1)) ++ (rows_23121.map (prependEndpoint 1))

private theorem cover_23122 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 1 0 0 5 rows_23122 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 1 0 0 5
    [(1,1,0),(1,1,1)] (fun row => row∈rows_23122) cell_049
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_23122
    intro row hRow
    have hMember : row∈rows_23120 := cover_23120 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_23122
    intro row hRow
    have hMember : row∈rows_23121 := cover_23121 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23123 : List EndpointRow := (rows_23022.map (prependEndpoint 9)) ++ (rows_23023.map (prependEndpoint 14))

private theorem cover_23123 :
    PlainNodeCoverage [12,14,14] [] 0 0 1 0 3 rows_23123 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (fun row => row∈rows_23123) cell_050
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 0 1 0 9 →
          prependEndpoint 9 row∈rows_23123
    intro row hRow
    have hMember : row∈rows_23022 := cover_23022 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 1 0 1 0 9 →
          prependEndpoint 14 row∈rows_23123
    intro row hRow
    have hMember : row∈rows_23023 := cover_23023 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23124 : List EndpointRow := []

private theorem cover_23124 :
    PlainNodeCoverage [12,14,14] [] 0 0 1 1 4 rows_23124 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 0 0 1 1 4
    [] (fun row => row∈rows_23124) cell_051
  intro edge hEdge
  cases hEdge

private def rows_23125 : List EndpointRow := (rows_23123.map (prependEndpoint 1)) ++ (rows_23124.map (prependEndpoint 1))

private theorem cover_23125 :
    PlainNodeCoverage [3,12,14,14] [] 0 0 0 0 0 rows_23125 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 0 0 0 0 0
    [(1,1,0),(1,1,1)] (fun row => row∈rows_23125) cell_052
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_23125
    intro row hRow
    have hMember : row∈rows_23123 := cover_23123 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_23125
    intro row hRow
    have hMember : row∈rows_23124 := cover_23124 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23126 : List EndpointRow := (rows_23107.map (prependEndpoint 6)) ++ (rows_23108.map (prependEndpoint 6))

private theorem cover_23126 :
    PlainNodeCoverage [3,12,14,14] [] 0 0 0 1 1 rows_23126 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 0 0 0 1 1
    [(6,0,0),(6,0,1)] (fun row => row∈rows_23126) cell_053
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_23126
    intro row hRow
    have hMember : row∈rows_23107 := cover_23107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_23126
    intro row hRow
    have hMember : row∈rows_23108 := cover_23108 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23127 : List EndpointRow := (rows_23125.map (prependEndpoint 0)) ++ (rows_23126.map (prependEndpoint 0))

private theorem cover_23127 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 1 0 0 3 rows_23127 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 1 0 0 3
    [(0,0,0),(0,0,1)] (fun row => row∈rows_23127) cell_054
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_23127
    intro row hRow
    have hMember : row∈rows_23125 := cover_23125 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_23127
    intro row hRow
    have hMember : row∈rows_23126 := cover_23126 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23128 : List EndpointRow := []

private theorem cover_23128 :
    PlainNodeCoverage [12,14,14] [] 1 1 0 0 2 rows_23128 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 1 1 0 0 2
    [] (fun row => row∈rows_23128) cell_055
  intro edge hEdge
  cases hEdge

private def rows_23129 : List EndpointRow := (rows_23004.map (prependEndpoint 8)) ++ (rows_23005.map (prependEndpoint 8))

private theorem cover_23129 :
    PlainNodeCoverage [12,14,14] [] 1 1 0 1 3 rows_23129 := by
  apply prefix_cons_cover_of_edges 12 [14,14] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (fun row => row∈rows_23129) cell_056
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_23129
    intro row hRow
    have hMember : row∈rows_23004 := cover_23004 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,14] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_23129
    intro row hRow
    have hMember : row∈rows_23005 := cover_23005 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23130 : List EndpointRow := (rows_23128.map (prependEndpoint 16)) ++ (rows_23129.map (prependEndpoint 16))

private theorem cover_23130 :
    PlainNodeCoverage [3,12,14,14] [] 0 1 1 1 0 rows_23130 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 0 1 1 1 0
    [(16,0,0),(16,0,1)] (fun row => row∈rows_23130) cell_057
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_23130
    intro row hRow
    have hMember : row∈rows_23128 := cover_23128 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_23130
    intro row hRow
    have hMember : row∈rows_23129 := cover_23129 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23131 : List EndpointRow := (rows_23130.map (prependEndpoint 4))

private theorem cover_23131 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 1 0 1 4 rows_23131 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 1 0 1 4
    [(4,1,1)] (fun row => row∈rows_23131) cell_058
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 0 1 1 1 0 →
          prependEndpoint 4 row∈rows_23131
    intro row hRow
    have hMember : row∈rows_23130 := cover_23130 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_23132 : List EndpointRow := (rows_23127.map (prependEndpoint 6)) ++ (rows_23131.map (prependEndpoint 6))

private theorem cover_23132 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 1 0 1 6 rows_23132 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 1 0 1 6
    [(6,0,0),(6,0,1)] (fun row => row∈rows_23132) cell_059
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_23132
    intro row hRow
    have hMember : row∈rows_23127 := cover_23127 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_23132
    intro row hRow
    have hMember : row∈rows_23131 := cover_23131 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23133 : List EndpointRow := (rows_23122.map (prependEndpoint 17)) ++ (rows_23132.map (prependEndpoint 17))

private theorem cover_23133 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 0 1 1 5 rows_23133 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun row => row∈rows_23133) cell_060
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_23133
    intro row hRow
    have hMember : row∈rows_23122 := cover_23122 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_23133
    intro row hRow
    have hMember : row∈rows_23132 := cover_23132 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23134 : List EndpointRow := (rows_23115.map (prependEndpoint 11)) ++ (rows_23133.map (prependEndpoint 11))

private theorem cover_23134 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 1 0 1 0 6 rows_23134 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 1 0 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_23134) cell_032
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_23134
    intro row hRow
    have hMember : row∈rows_23115 := cover_23115 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_23134
    intro row hRow
    have hMember : row∈rows_23133 := cover_23133 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23135 : List EndpointRow := []

private theorem cover_23135 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 0 0 0 4 rows_23135 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 0 0 0 4
    [] (fun row => row∈rows_23135) cell_061
  intro edge hEdge
  cases hEdge

private def rows_23136 : List EndpointRow := []

private theorem cover_23136 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 0 0 1 5 rows_23136 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 0 0 1 5
    [] (fun row => row∈rows_23136) cell_062
  intro edge hEdge
  cases hEdge

private def rows_23137 : List EndpointRow := (rows_23135.map (prependEndpoint 12)) ++ (rows_23136.map (prependEndpoint 12))

private theorem cover_23137 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 0 1 0 6 rows_23137 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 0 1 0 6
    [(12,0,0),(12,0,1)] (fun row => row∈rows_23137) cell_063
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_23137
    intro row hRow
    have hMember : row∈rows_23135 := cover_23135 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_23137
    intro row hRow
    have hMember : row∈rows_23136 := cover_23136 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23138 : List EndpointRow := (rows_23099.map (prependEndpoint 9)) ++ (rows_23102.map (prependEndpoint 9))

private theorem cover_23138 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 1 1 0 3 rows_23138 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 1 1 0 3
    [(9,1,0),(9,1,1)] (fun row => row∈rows_23138) cell_064
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_23138
    intro row hRow
    have hMember : row∈rows_23099 := cover_23099 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_23138
    intro row hRow
    have hMember : row∈rows_23102 := cover_23102 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23139 : List EndpointRow := (rows_23112.map (prependEndpoint 14))

private theorem cover_23139 :
    PlainNodeCoverage [4,3,12,14,14] [] 1 1 1 1 4 rows_23139 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 1 1 1 1 4
    [(14,0,1)] (fun row => row∈rows_23139) cell_065
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 1 0 1 0 →
          prependEndpoint 14 row∈rows_23139
    intro row hRow
    have hMember : row∈rows_23112 := cover_23112 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_23140 : List EndpointRow := (rows_23138.map (prependEndpoint 16)) ++ (rows_23139.map (prependEndpoint 16))

private theorem cover_23140 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 0 1 1 7 rows_23140 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 0 1 1 7
    [(16,1,0),(16,1,1)] (fun row => row∈rows_23140) cell_066
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_23140
    intro row hRow
    have hMember : row∈rows_23138 := cover_23138 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_23140
    intro row hRow
    have hMember : row∈rows_23139 := cover_23139 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23141 : List EndpointRow := (rows_23137.map (prependEndpoint 2)) ++ (rows_23140.map (prependEndpoint 2))

private theorem cover_23141 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 1 0 0 3 rows_23141 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun row => row∈rows_23141) cell_067
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_23141
    intro row hRow
    have hMember : row∈rows_23137 := cover_23137 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_23141
    intro row hRow
    have hMember : row∈rows_23140 := cover_23140 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23142 : List EndpointRow := (rows_23125.map (prependEndpoint 0)) ++ (rows_23126.map (prependEndpoint 0))

private theorem cover_23142 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 0 0 0 4 rows_23142 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 0 0 0 4
    [(0,0,0),(0,0,1)] (fun row => row∈rows_23142) cell_068
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_23142
    intro row hRow
    have hMember : row∈rows_23125 := cover_23125 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_23142
    intro row hRow
    have hMember : row∈rows_23126 := cover_23126 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23143 : List EndpointRow := []

private theorem cover_23143 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 0 0 1 5 rows_23143 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 0 0 1 5
    [] (fun row => row∈rows_23143) cell_069
  intro edge hEdge
  cases hEdge

private def rows_23144 : List EndpointRow := (rows_23142.map (prependEndpoint 2)) ++ (rows_23143.map (prependEndpoint 2))

private theorem cover_23144 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 1 0 0 5 rows_23144 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 1 0 0 5
    [(2,0,0),(2,0,1)] (fun row => row∈rows_23144) cell_070
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_23144
    intro row hRow
    have hMember : row∈rows_23142 := cover_23142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_23144
    intro row hRow
    have hMember : row∈rows_23143 := cover_23143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23145 : List EndpointRow := (rows_23118.map (prependEndpoint 10)) ++ (rows_23119.map (prependEndpoint 10))

private theorem cover_23145 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 1 1 0 3 rows_23145 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 1 1 0 3
    [(10,0,0),(10,0,1)] (fun row => row∈rows_23145) cell_071
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_23145
    intro row hRow
    have hMember : row∈rows_23118 := cover_23118 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_23145
    intro row hRow
    have hMember : row∈rows_23119 := cover_23119 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23146 : List EndpointRow := (rows_23100.map (prependEndpoint 15)) ++ (rows_23101.map (prependEndpoint 15))

private theorem cover_23146 :
    PlainNodeCoverage [3,12,14,14] [] 1 1 1 1 0 rows_23146 := by
  apply prefix_cons_cover_of_edges 3 [12,14,14] [] 1 1 1 1 0
    [(15,1,0),(15,1,1)] (fun row => row∈rows_23146) cell_072
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_23146
    intro row hRow
    have hMember : row∈rows_23100 := cover_23100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,14,14] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_23146
    intro row hRow
    have hMember : row∈rows_23101 := cover_23101 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23147 : List EndpointRow := (rows_23130.map (prependEndpoint 9)) ++ (rows_23146.map (prependEndpoint 14))

private theorem cover_23147 :
    PlainNodeCoverage [4,3,12,14,14] [] 0 1 1 1 4 rows_23147 := by
  apply prefix_cons_cover_of_edges 4 [3,12,14,14] [] 0 1 1 1 4
    [(9,1,1),(14,1,1)] (fun row => row∈rows_23147) cell_073
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 0 1 1 1 0 →
          prependEndpoint 9 row∈rows_23147
    intro row hRow
    have hMember : row∈rows_23130 := cover_23130 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,14,14] [] 1 1 1 1 0 →
          prependEndpoint 14 row∈rows_23147
    intro row hRow
    have hMember : row∈rows_23146 := cover_23146 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23148 : List EndpointRow := (rows_23145.map (prependEndpoint 6)) ++ (rows_23147.map (prependEndpoint 6))

private theorem cover_23148 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 1 0 1 6 rows_23148 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 1 0 1 6
    [(6,1,0),(6,1,1)] (fun row => row∈rows_23148) cell_074
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_23148
    intro row hRow
    have hMember : row∈rows_23145 := cover_23145 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_23148
    intro row hRow
    have hMember : row∈rows_23147 := cover_23147 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23149 : List EndpointRow := (rows_23144.map (prependEndpoint 7)) ++ (rows_23148.map (prependEndpoint 7))

private theorem cover_23149 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 1 0 1 4 rows_23149 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun row => row∈rows_23149) cell_075
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_23149
    intro row hRow
    have hMember : row∈rows_23144 := cover_23144 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_23149
    intro row hRow
    have hMember : row∈rows_23148 := cover_23148 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23150 : List EndpointRow := (rows_23141.map (prependEndpoint 16)) ++ (rows_23149.map (prependEndpoint 16))

private theorem cover_23150 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 1 0 1 1 7 rows_23150 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 1 0 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_23150) cell_041
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_23150
    intro row hRow
    have hMember : row∈rows_23141 := cover_23141 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_23150
    intro row hRow
    have hMember : row∈rows_23149 := cover_23149 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23151 : List EndpointRow := (rows_23134.map (prependEndpoint 12)) ++ (rows_23150.map (prependEndpoint 12))

private theorem cover_23151 :
    PlainNodeCoverage [13,10,10,10,4,3,12,14,14] [] 1 0 1 0 7 rows_23151 := by
  apply prefix_cons_cover_of_edges 13 [10,10,10,4,3,12,14,14] [] 1 0 1 0 7
    [(12,1,0),(12,1,1)] (fun row => row∈rows_23151) cell_076
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_23151
    intro row hRow
    have hMember : row∈rows_23134 := cover_23134 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_23151
    intro row hRow
    have hMember : row∈rows_23150 := cover_23150 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23152 : List EndpointRow := (rows_23120.map (prependEndpoint 1)) ++ (rows_23121.map (prependEndpoint 1))

private theorem cover_23152 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 0 0 0 6 rows_23152 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun row => row∈rows_23152) cell_077
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_23152
    intro row hRow
    have hMember : row∈rows_23120 := cover_23120 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_23152
    intro row hRow
    have hMember : row∈rows_23121 := cover_23121 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23153 : List EndpointRow := (rows_23127.map (prependEndpoint 6)) ++ (rows_23131.map (prependEndpoint 6))

private theorem cover_23153 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 0 0 1 7 rows_23153 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun row => row∈rows_23153) cell_078
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_23153
    intro row hRow
    have hMember : row∈rows_23127 := cover_23127 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_23153
    intro row hRow
    have hMember : row∈rows_23131 := cover_23131 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23154 : List EndpointRow := (rows_23152.map (prependEndpoint 13)) ++ (rows_23153.map (prependEndpoint 13))

private theorem cover_23154 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 0 1 0 4 rows_23154 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun row => row∈rows_23154) cell_079
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_23154
    intro row hRow
    have hMember : row∈rows_23152 := cover_23152 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_23154
    intro row hRow
    have hMember : row∈rows_23153 := cover_23153 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23155 : List EndpointRow := (rows_23103.map (prependEndpoint 11)) ++ (rows_23104.map (prependEndpoint 11))

private theorem cover_23155 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 1 1 0 5 rows_23155 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun row => row∈rows_23155) cell_080
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_23155
    intro row hRow
    have hMember : row∈rows_23103 := cover_23103 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_23155
    intro row hRow
    have hMember : row∈rows_23104 := cover_23104 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23156 : List EndpointRow := (rows_23106.map (prependEndpoint 16)) ++ (rows_23113.map (prependEndpoint 16))

private theorem cover_23156 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 1 1 1 1 6 rows_23156 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun row => row∈rows_23156) cell_081
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_23156
    intro row hRow
    have hMember : row∈rows_23106 := cover_23106 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_23156
    intro row hRow
    have hMember : row∈rows_23113 := cover_23113 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23157 : List EndpointRow := (rows_23155.map (prependEndpoint 17)) ++ (rows_23156.map (prependEndpoint 17))

private theorem cover_23157 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 0 1 1 5 rows_23157 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun row => row∈rows_23157) cell_082
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_23157
    intro row hRow
    have hMember : row∈rows_23155 := cover_23155 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_23157
    intro row hRow
    have hMember : row∈rows_23156 := cover_23156 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23158 : List EndpointRow := (rows_23154.map (prependEndpoint 1)) ++ (rows_23157.map (prependEndpoint 1))

private theorem cover_23158 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 1 1 0 0 5 rows_23158 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 1 1 0 0 5
    [(1,1,0),(1,1,1)] (fun row => row∈rows_23158) cell_049
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_23158
    intro row hRow
    have hMember : row∈rows_23154 := cover_23154 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_23158
    intro row hRow
    have hMember : row∈rows_23157 := cover_23157 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23159 : List EndpointRow := (rows_23142.map (prependEndpoint 2)) ++ (rows_23143.map (prependEndpoint 2))

private theorem cover_23159 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 0 0 0 6 rows_23159 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 0 0 0 6
    [(2,0,0),(2,0,1)] (fun row => row∈rows_23159) cell_083
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_23159
    intro row hRow
    have hMember : row∈rows_23142 := cover_23142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_23159
    intro row hRow
    have hMember : row∈rows_23143 := cover_23143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23160 : List EndpointRow := (rows_23145.map (prependEndpoint 6)) ++ (rows_23147.map (prependEndpoint 6))

private theorem cover_23160 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 0 0 1 7 rows_23160 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 0 0 1 7
    [(6,1,0),(6,1,1)] (fun row => row∈rows_23160) cell_084
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_23160
    intro row hRow
    have hMember : row∈rows_23145 := cover_23145 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_23160
    intro row hRow
    have hMember : row∈rows_23147 := cover_23147 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23161 : List EndpointRow := (rows_23159.map (prependEndpoint 3)) ++ (rows_23160.map (prependEndpoint 3))

private theorem cover_23161 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 1 0 0 3 rows_23161 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun row => row∈rows_23161) cell_085
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_23161
    intro row hRow
    have hMember : row∈rows_23159 := cover_23159 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_23161
    intro row hRow
    have hMember : row∈rows_23160 := cover_23160 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23162 : List EndpointRow := (rows_23135.map (prependEndpoint 12)) ++ (rows_23136.map (prependEndpoint 12))

private theorem cover_23162 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 1 1 0 5 rows_23162 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 1 1 0 5
    [(12,0,0),(12,0,1)] (fun row => row∈rows_23162) cell_086
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_23162
    intro row hRow
    have hMember : row∈rows_23135 := cover_23135 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_23162
    intro row hRow
    have hMember : row∈rows_23136 := cover_23136 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23163 : List EndpointRow := (rows_23138.map (prependEndpoint 16)) ++ (rows_23139.map (prependEndpoint 16))

private theorem cover_23163 :
    PlainNodeCoverage [10,4,3,12,14,14] [] 0 1 1 1 6 rows_23163 := by
  apply prefix_cons_cover_of_edges 10 [4,3,12,14,14] [] 0 1 1 1 6
    [(16,1,0),(16,1,1)] (fun row => row∈rows_23163) cell_087
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_23163
    intro row hRow
    have hMember : row∈rows_23138 := cover_23138 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,3,12,14,14] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_23163
    intro row hRow
    have hMember : row∈rows_23139 := cover_23139 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23164 : List EndpointRow := (rows_23162.map (prependEndpoint 7)) ++ (rows_23163.map (prependEndpoint 7))

private theorem cover_23164 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 1 0 1 4 rows_23164 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun row => row∈rows_23164) cell_088
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_23164
    intro row hRow
    have hMember : row∈rows_23162 := cover_23162 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_23164
    intro row hRow
    have hMember : row∈rows_23163 := cover_23163 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23165 : List EndpointRow := (rows_23161.map (prependEndpoint 6)) ++ (rows_23164.map (prependEndpoint 6))

private theorem cover_23165 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 1 1 0 1 6 rows_23165 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 1 1 0 1 6
    [(6,0,0),(6,0,1)] (fun row => row∈rows_23165) cell_059
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_23165
    intro row hRow
    have hMember : row∈rows_23161 := cover_23161 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_23165
    intro row hRow
    have hMember : row∈rows_23164 := cover_23164 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23166 : List EndpointRow := (rows_23158.map (prependEndpoint 17)) ++ (rows_23165.map (prependEndpoint 17))

private theorem cover_23166 :
    PlainNodeCoverage [13,10,10,10,4,3,12,14,14] [] 1 0 1 1 8 rows_23166 := by
  apply prefix_cons_cover_of_edges 13 [10,10,10,4,3,12,14,14] [] 1 0 1 1 8
    [(17,0,0),(17,0,1)] (fun row => row∈rows_23166) cell_089
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_23166
    intro row hRow
    have hMember : row∈rows_23158 := cover_23158 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_23166
    intro row hRow
    have hMember : row∈rows_23165 := cover_23165 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23167 : List EndpointRow := (rows_23151.map (prependEndpoint 13)) ++ (rows_23166.map (prependEndpoint 13))

private theorem cover_23167 :
    PlainNodeCoverage [15,13,10,10,10,4,3,12,14,14] [] 0 1 1 0 7 rows_23167 := by
  apply prefix_cons_cover_of_edges 15 [13,10,10,10,4,3,12,14,14] [] 0 1 1 0 7
    [(13,1,0),(13,1,1)] (fun row => row∈rows_23167) cell_090
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,10,10,4,3,12,14,14] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_23167
    intro row hRow
    have hMember : row∈rows_23151 := cover_23151 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,10,10,4,3,12,14,14] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_23167
    intro row hRow
    have hMember : row∈rows_23166 := cover_23166 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23168 : List EndpointRow := (rows_23137.map (prependEndpoint 2)) ++ (rows_23140.map (prependEndpoint 2))

private theorem cover_23168 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 0 0 0 4 rows_23168 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 0 0 0 4
    [(2,1,0),(2,1,1)] (fun row => row∈rows_23168) cell_091
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_23168
    intro row hRow
    have hMember : row∈rows_23137 := cover_23137 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_23168
    intro row hRow
    have hMember : row∈rows_23140 := cover_23140 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23169 : List EndpointRow := (rows_23144.map (prependEndpoint 7)) ++ (rows_23148.map (prependEndpoint 7))

private theorem cover_23169 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 0 0 1 5 rows_23169 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 0 0 1 5
    [(7,0,0),(7,0,1)] (fun row => row∈rows_23169) cell_092
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_23169
    intro row hRow
    have hMember : row∈rows_23144 := cover_23144 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_23169
    intro row hRow
    have hMember : row∈rows_23148 := cover_23148 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23170 : List EndpointRow := (rows_23168.map (prependEndpoint 12)) ++ (rows_23169.map (prependEndpoint 12))

private theorem cover_23170 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 0 0 1 0 6 rows_23170 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 0 0 1 0 6
    [(12,0,0),(12,0,1)] (fun row => row∈rows_23170) cell_063
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_23170
    intro row hRow
    have hMember : row∈rows_23168 := cover_23168 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_23170
    intro row hRow
    have hMember : row∈rows_23169 := cover_23169 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23171 : List EndpointRow := (rows_23105.map (prependEndpoint 12)) ++ (rows_23114.map (prependEndpoint 12))

private theorem cover_23171 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 1 1 0 3 rows_23171 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 1 1 0 3
    [(12,1,0),(12,1,1)] (fun row => row∈rows_23171) cell_093
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_23171
    intro row hRow
    have hMember : row∈rows_23105 := cover_23105 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_23171
    intro row hRow
    have hMember : row∈rows_23114 := cover_23114 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23172 : List EndpointRow := (rows_23122.map (prependEndpoint 17)) ++ (rows_23132.map (prependEndpoint 17))

private theorem cover_23172 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 1 1 1 1 4 rows_23172 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 1 1 1 1 4
    [(17,0,0),(17,0,1)] (fun row => row∈rows_23172) cell_094
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_23172
    intro row hRow
    have hMember : row∈rows_23122 := cover_23122 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_23172
    intro row hRow
    have hMember : row∈rows_23132 := cover_23132 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23173 : List EndpointRow := (rows_23171.map (prependEndpoint 16)) ++ (rows_23172.map (prependEndpoint 16))

private theorem cover_23173 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 0 0 1 1 7 rows_23173 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 0 0 1 1 7
    [(16,1,0),(16,1,1)] (fun row => row∈rows_23173) cell_066
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_23173
    intro row hRow
    have hMember : row∈rows_23171 := cover_23171 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_23173
    intro row hRow
    have hMember : row∈rows_23172 := cover_23172 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23174 : List EndpointRow := (rows_23170.map (prependEndpoint 2)) ++ (rows_23173.map (prependEndpoint 2))

private theorem cover_23174 :
    PlainNodeCoverage [13,10,10,10,4,3,12,14,14] [] 1 1 0 0 6 rows_23174 := by
  apply prefix_cons_cover_of_edges 13 [10,10,10,4,3,12,14,14] [] 1 1 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_23174) cell_095
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_23174
    intro row hRow
    have hMember : row∈rows_23170 := cover_23170 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_23174
    intro row hRow
    have hMember : row∈rows_23173 := cover_23173 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23175 : List EndpointRow := (rows_23159.map (prependEndpoint 3)) ++ (rows_23160.map (prependEndpoint 3))

private theorem cover_23175 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 0 0 0 4 rows_23175 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 0 0 0 4
    [(3,0,0),(3,0,1)] (fun row => row∈rows_23175) cell_096
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_23175
    intro row hRow
    have hMember : row∈rows_23159 := cover_23159 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_23175
    intro row hRow
    have hMember : row∈rows_23160 := cover_23160 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23176 : List EndpointRow := (rows_23162.map (prependEndpoint 7)) ++ (rows_23163.map (prependEndpoint 7))

private theorem cover_23176 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 0 0 1 5 rows_23176 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 0 0 1 5
    [(7,1,0),(7,1,1)] (fun row => row∈rows_23176) cell_097
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_23176
    intro row hRow
    have hMember : row∈rows_23162 := cover_23162 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_23176
    intro row hRow
    have hMember : row∈rows_23163 := cover_23163 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23177 : List EndpointRow := (rows_23175.map (prependEndpoint 2)) ++ (rows_23176.map (prependEndpoint 2))

private theorem cover_23177 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 0 1 0 0 5 rows_23177 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 0 1 0 0 5
    [(2,0,0),(2,0,1)] (fun row => row∈rows_23177) cell_070
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_23177
    intro row hRow
    have hMember : row∈rows_23175 := cover_23175 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_23177
    intro row hRow
    have hMember : row∈rows_23176 := cover_23176 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23178 : List EndpointRow := (rows_23152.map (prependEndpoint 13)) ++ (rows_23153.map (prependEndpoint 13))

private theorem cover_23178 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 1 1 0 3 rows_23178 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 1 1 0 3
    [(13,0,0),(13,0,1)] (fun row => row∈rows_23178) cell_098
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_23178
    intro row hRow
    have hMember : row∈rows_23152 := cover_23152 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_23178
    intro row hRow
    have hMember : row∈rows_23153 := cover_23153 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23179 : List EndpointRow := (rows_23155.map (prependEndpoint 17)) ++ (rows_23156.map (prependEndpoint 17))

private theorem cover_23179 :
    PlainNodeCoverage [10,10,4,3,12,14,14] [] 0 1 1 1 4 rows_23179 := by
  apply prefix_cons_cover_of_edges 10 [10,4,3,12,14,14] [] 0 1 1 1 4
    [(17,1,0),(17,1,1)] (fun row => row∈rows_23179) cell_099
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_23179
    intro row hRow
    have hMember : row∈rows_23155 := cover_23155 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,4,3,12,14,14] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_23179
    intro row hRow
    have hMember : row∈rows_23156 := cover_23156 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23180 : List EndpointRow := (rows_23178.map (prependEndpoint 6)) ++ (rows_23179.map (prependEndpoint 6))

private theorem cover_23180 :
    PlainNodeCoverage [10,10,10,4,3,12,14,14] [] 0 1 0 1 6 rows_23180 := by
  apply prefix_cons_cover_of_edges 10 [10,10,4,3,12,14,14] [] 0 1 0 1 6
    [(6,1,0),(6,1,1)] (fun row => row∈rows_23180) cell_074
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_23180
    intro row hRow
    have hMember : row∈rows_23178 := cover_23178 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,4,3,12,14,14] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_23180
    intro row hRow
    have hMember : row∈rows_23179 := cover_23179 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23181 : List EndpointRow := (rows_23177.map (prependEndpoint 7)) ++ (rows_23180.map (prependEndpoint 7))

private theorem cover_23181 :
    PlainNodeCoverage [13,10,10,10,4,3,12,14,14] [] 1 1 0 1 7 rows_23181 := by
  apply prefix_cons_cover_of_edges 13 [10,10,10,4,3,12,14,14] [] 1 1 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_23181) cell_100
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_23181
    intro row hRow
    have hMember : row∈rows_23177 := cover_23177 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10,10,4,3,12,14,14] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_23181
    intro row hRow
    have hMember : row∈rows_23180 := cover_23180 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_23182 : List EndpointRow := (rows_23174.map (prependEndpoint 18)) ++ (rows_23181.map (prependEndpoint 18))

private theorem cover_23182 :
    PlainNodeCoverage [15,13,10,10,10,4,3,12,14,14] [] 0 1 1 1 8 rows_23182 := by
  apply prefix_cons_cover_of_edges 15 [13,10,10,10,4,3,12,14,14] [] 0 1 1 1 8
    [(18,0,0),(18,0,1)] (fun row => row∈rows_23182) cell_101
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,10,10,4,3,12,14,14] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_23182
    intro row hRow
    have hMember : row∈rows_23174 := cover_23174 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,10,10,4,3,12,14,14] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_23182
    intro row hRow
    have hMember : row∈rows_23181 := cover_23181 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_23167++rows_23182

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈phase7AnnotatedRows savedTarget → row∈memoRows := by
  intro row hRow
  change row∈prefixPreimagesWithPorts savedTarget [] 0 1 1 0 7 ++
    prefixPreimagesWithPorts savedTarget [] 0 1 1 1 8 at hRow
  rcases List.mem_append.mp hRow with hZero | hOne
  · exact List.mem_append.mpr (Or.inl (cover_23167 row hZero))
  · exact List.mem_append.mpr (Or.inr (cover_23182 row hOne))

theorem memo_terminal_cover_all :
    memoRows.all (fun row => if phase7AnnotatedTerminalPossible row.1 row.2.1 row.2.2=true
      then decide (row∈savedOutputs) else true)=true := by
  decide

theorem saved_query2174_memoized_coverage
    (row : EndpointRow) (hRow : row∈phase7AnnotatedRows savedTarget)
    (hCheck : phase7AnnotatedTerminalPossible row.1 row.2.1 row.2.2=true) :
    row∈savedOutputs := by
  have hFinite : row∈memoRows := memo_plain_cover row hRow
  have hDecision := (List.all_eq_true.mp memo_terminal_cover_all) row hFinite
  rw [if_pos hCheck] at hDecision
  exact of_decide_eq_true hDecision

#print axioms cover_140
#print axioms cover_141
#print axioms cover_142
#print axioms cover_143
#print axioms cover_144
#print axioms cover_145
#print axioms cover_146
#print axioms cover_147
#print axioms cover_148
#print axioms cover_155
#print axioms cover_13353
#print axioms cover_13354
#print axioms cover_13363
#print axioms cover_13364
#print axioms cover_13391
#print axioms cover_13392
#print axioms cover_14350
#print axioms cover_14351
#print axioms cover_14355
#print axioms cover_14356
#print axioms cover_14361
#print axioms cover_14362
#print axioms cover_14366
#print axioms cover_14367
#print axioms cover_23001
#print axioms cover_23002
#print axioms cover_23004
#print axioms cover_23005
#print axioms cover_23009
#print axioms cover_23010
#print axioms cover_23022
#print axioms cover_23023
#print axioms cover_23028
#print axioms cover_23029
#print axioms cover_23097
#print axioms cover_23098
#print axioms cover_23099
#print axioms cover_23100
#print axioms cover_23101
#print axioms cover_23102
#print axioms cover_23103
#print axioms cover_23104
#print axioms cover_23105
#print axioms cover_23106
#print axioms cover_23107
#print axioms cover_23108
#print axioms cover_23109
#print axioms cover_23110
#print axioms cover_23111
#print axioms cover_23112
#print axioms cover_23113
#print axioms cover_23114
#print axioms cover_23115
#print axioms cover_23116
#print axioms cover_23117
#print axioms cover_23118
#print axioms cover_23119
#print axioms cover_23120
#print axioms cover_23121
#print axioms cover_23122
#print axioms cover_23123
#print axioms cover_23124
#print axioms cover_23125
#print axioms cover_23126
#print axioms cover_23127
#print axioms cover_23128
#print axioms cover_23129
#print axioms cover_23130
#print axioms cover_23131
#print axioms cover_23132
#print axioms cover_23133
#print axioms cover_23134
#print axioms cover_23135
#print axioms cover_23136
#print axioms cover_23137
#print axioms cover_23138
#print axioms cover_23139
#print axioms cover_23140
#print axioms cover_23141
#print axioms cover_23142
#print axioms cover_23143
#print axioms cover_23144
#print axioms cover_23145
#print axioms cover_23146
#print axioms cover_23147
#print axioms cover_23148
#print axioms cover_23149
#print axioms cover_23150
#print axioms cover_23151
#print axioms cover_23152
#print axioms cover_23153
#print axioms cover_23154
#print axioms cover_23155
#print axioms cover_23156
#print axioms cover_23157
#print axioms cover_23158
#print axioms cover_23159
#print axioms cover_23160
#print axioms cover_23161
#print axioms cover_23162
#print axioms cover_23163
#print axioms cover_23164
#print axioms cover_23165
#print axioms cover_23166
#print axioms cover_23167
#print axioms cover_23168
#print axioms cover_23169
#print axioms cover_23170
#print axioms cover_23171
#print axioms cover_23172
#print axioms cover_23173
#print axioms cover_23174
#print axioms cover_23175
#print axioms cover_23176
#print axioms cover_23177
#print axioms cover_23178
#print axioms cover_23179
#print axioms cover_23180
#print axioms cover_23181
#print axioms cover_23182
#print axioms memo_plain_cover
#print axioms memo_terminal_cover_all
#print axioms saved_query2174_memoized_coverage

end Q7MemoizedFilteredQuery2174
end UniformCapLeftTailDynamics
