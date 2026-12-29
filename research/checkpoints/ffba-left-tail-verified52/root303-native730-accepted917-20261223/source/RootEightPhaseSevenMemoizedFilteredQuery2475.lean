import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells01
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenAnnotatedTerminalPrefix

/-! Complete original saved q7 query2475 coverage.
All original edges, duplicate paths and endpoint coordinates are retained.
The strict/full-cut terminal disjunction is retained literally.
The finite Boolean cover is a new Lean obligation, not an executed diagnostic.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open PhaseSevenAnnotatedTerminalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q7MemoizedFilteredQuery2475

def savedTarget : List Nat := [15,13,10,12,17,15,9,10,15,17]
def savedOutputs : List EndpointRow := [([13,12,16,8,9,3,6,8,4,9],0,0),([13,12,16,8,9,7,11,13,8,9],0,0)]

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

private def rows_184 : List EndpointRow := (rows_146.map (prependEndpoint 14))

private theorem cover_184 :
    PlainNodeCoverage [17] [] 1 0 1 0 8 rows_184 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 0 1 0 8
    [(14,0,0)] (fun row => row∈rows_184) Q7Query2475Cells01.cell_000
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 0 9 →
          prependEndpoint 14 row∈rows_184
    intro row hRow
    have hMember : row∈rows_146 := cover_146 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_185 : List EndpointRow := (rows_144.map (prependEndpoint 18)) ++ (rows_145.map (prependEndpoint 18))

private theorem cover_185 :
    PlainNodeCoverage [17] [] 1 0 1 1 9 rows_185 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 0 1 1 9
    [(18,1,0),(18,1,1)] (fun row => row∈rows_185) Q7Query2475Cells01.cell_001
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_185
    intro row hRow
    have hMember : row∈rows_144 := cover_144 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_185
    intro row hRow
    have hMember : row∈rows_145 := cover_145 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_187 : List EndpointRow := []

private theorem cover_187 :
    PlainNodeCoverage [17] [] 1 1 0 0 7 rows_187 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 1 0 0 7
    [] (fun row => row∈rows_187) Q7Query2475Cells01.cell_002
  intro edge hEdge
  cases hEdge

private def rows_188 : List EndpointRow := (rows_142.map (prependEndpoint 8)) ++ (rows_143.map (prependEndpoint 8))

private theorem cover_188 :
    PlainNodeCoverage [17] [] 1 1 0 1 8 rows_188 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 1 0 1 8
    [(8,1,0),(8,1,1)] (fun row => row∈rows_188) Q7Query2475Cells01.cell_003
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_188
    intro row hRow
    have hMember : row∈rows_142 := cover_142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_188
    intro row hRow
    have hMember : row∈rows_143 := cover_143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_190 : List EndpointRow := []

private theorem cover_190 :
    PlainNodeCoverage [17] [] 0 1 0 0 7 rows_190 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 1 0 0 7
    [] (fun row => row∈rows_190) Q7Query2475Cells01.cell_004
  intro edge hEdge
  cases hEdge

private def rows_191 : List EndpointRow := (rows_140.map (prependEndpoint 9)) ++ (rows_141.map (prependEndpoint 9))

private theorem cover_191 :
    PlainNodeCoverage [17] [] 0 1 0 1 8 rows_191 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 1 0 1 8
    [(9,0,0),(9,0,1)] (fun row => row∈rows_191) Q7Query2475Cells01.cell_005
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_191
    intro row hRow
    have hMember : row∈rows_140 := cover_140 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_191
    intro row hRow
    have hMember : row∈rows_141 := cover_141 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_193 : List EndpointRow := []

private theorem cover_193 :
    PlainNodeCoverage [17] [] 0 1 1 0 7 rows_193 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 1 1 0 7
    [] (fun row => row∈rows_193) Q7Query2475Cells01.cell_006
  intro edge hEdge
  cases hEdge

private def rows_194 : List EndpointRow := []

private theorem cover_194 :
    PlainNodeCoverage [17] [] 0 1 1 1 8 rows_194 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 1 1 1 8
    [] (fun row => row∈rows_194) Q7Query2475Cells01.cell_007
  intro edge hEdge
  cases hEdge

private def rows_196 : List EndpointRow := (rows_148.map (prependEndpoint 9)) ++ (rows_155.map (prependEndpoint 14))

private theorem cover_196 :
    PlainNodeCoverage [17] [] 0 0 1 0 8 rows_196 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 0 1 0 8
    [(9,1,0),(14,1,0)] (fun row => row∈rows_196) Q7Query2475Cells01.cell_008
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 0 9 →
          prependEndpoint 9 row∈rows_196
    intro row hRow
    have hMember : row∈rows_148 := cover_148 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 0 9 →
          prependEndpoint 14 row∈rows_196
    intro row hRow
    have hMember : row∈rows_155 := cover_155 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_197 : List EndpointRow := []

private theorem cover_197 :
    PlainNodeCoverage [17] [] 0 0 1 1 9 rows_197 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 0 1 1 9
    [] (fun row => row∈rows_197) Q7Query2475Cells01.cell_009
  intro edge hEdge
  cases hEdge

private def rows_200 : List EndpointRow := (rows_148.map (prependEndpoint 4))

private theorem cover_200 :
    PlainNodeCoverage [17] [] 0 0 0 0 8 rows_200 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 0 0 0 8
    [(4,1,0)] (fun row => row∈rows_200) Q7Query2475Cells01.cell_010
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 0 9 →
          prependEndpoint 4 row∈rows_200
    intro row hRow
    have hMember : row∈rows_148 := cover_148 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_201 : List EndpointRow := (rows_140.map (prependEndpoint 9)) ++ (rows_141.map (prependEndpoint 9))

private theorem cover_201 :
    PlainNodeCoverage [17] [] 0 0 0 1 9 rows_201 := by
  apply prefix_cons_cover_of_edges 17 [] [] 0 0 0 1 9
    [(9,0,0),(9,0,1)] (fun row => row∈rows_201) Q7Query2475Cells01.cell_011
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_201
    intro row hRow
    have hMember : row∈rows_140 := cover_140 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_201
    intro row hRow
    have hMember : row∈rows_141 := cover_141 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_204 : List EndpointRow := []

private theorem cover_204 :
    PlainNodeCoverage [17] [] 1 1 1 0 7 rows_204 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 1 1 0 7
    [] (fun row => row∈rows_204) Q7Query2475Cells01.cell_012
  intro edge hEdge
  cases hEdge

private def rows_205 : List EndpointRow := (rows_144.map (prependEndpoint 18)) ++ (rows_145.map (prependEndpoint 18))

private theorem cover_205 :
    PlainNodeCoverage [17] [] 1 1 1 1 8 rows_205 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 1 1 1 8
    [(18,1,0),(18,1,1)] (fun row => row∈rows_205) Q7Query2475Cells01.cell_013
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_205
    intro row hRow
    have hMember : row∈rows_144 := cover_144 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_205
    intro row hRow
    have hMember : row∈rows_145 := cover_145 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_331 : List EndpointRow := (rows_147.map (prependEndpoint 4)) ++ (rows_146.map (prependEndpoint 9))

private theorem cover_331 :
    PlainNodeCoverage [17] [] 1 0 0 0 8 rows_331 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 0 0 0 8
    [(4,0,0),(9,0,0)] (fun row => row∈rows_331) Q7Query2475Cells01.cell_014
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 0 9 →
          prependEndpoint 4 row∈rows_331
    intro row hRow
    have hMember : row∈rows_147 := cover_147 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 0 9 →
          prependEndpoint 9 row∈rows_331
    intro row hRow
    have hMember : row∈rows_146 := cover_146 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_332 : List EndpointRow := (rows_142.map (prependEndpoint 8)) ++ (rows_143.map (prependEndpoint 8))

private theorem cover_332 :
    PlainNodeCoverage [17] [] 1 0 0 1 9 rows_332 := by
  apply prefix_cons_cover_of_edges 17 [] [] 1 0 0 1 9
    [(8,1,0),(8,1,1)] (fun row => row∈rows_332) Q7Query2475Cells01.cell_015
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_332
    intro row hRow
    have hMember : row∈rows_142 := cover_142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_332
    intro row hRow
    have hMember : row∈rows_143 := cover_143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4045 : List EndpointRow := (rows_196.map (prependEndpoint 3)) ++ (rows_197.map (prependEndpoint 3))

private theorem cover_4045 :
    PlainNodeCoverage [15,17] [] 1 0 0 0 7 rows_4045 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 0 0 0 7
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4045) Q7Query2475Cells01.cell_016
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈rows_4045
    intro row hRow
    have hMember : row∈rows_196 := cover_196 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈rows_4045
    intro row hRow
    have hMember : row∈rows_197 := cover_197 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4046 : List EndpointRow := (rows_190.map (prependEndpoint 8)) ++ (rows_191.map (prependEndpoint 8))

private theorem cover_4046 :
    PlainNodeCoverage [15,17] [] 1 0 0 1 8 rows_4046 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 0 0 1 8
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4046) Q7Query2475Cells01.cell_017
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 0 0 7 →
          prependEndpoint 8 row∈rows_4046
    intro row hRow
    have hMember : row∈rows_190 := cover_190 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 0 1 8 →
          prependEndpoint 8 row∈rows_4046
    intro row hRow
    have hMember : row∈rows_191 := cover_191 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4047 : List EndpointRow := (rows_4045.map (prependEndpoint 13)) ++ (rows_4046.map (prependEndpoint 13))

private theorem cover_4047 :
    PlainNodeCoverage [10,15,17] [] 1 0 1 0 3 rows_4047 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 0 1 0 3
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4047) Q7Query2475Cells01.cell_018
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4047
    intro row hRow
    have hMember : row∈rows_4045 := cover_4045 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4047
    intro row hRow
    have hMember : row∈rows_4046 := cover_4046 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4048 : List EndpointRow := (rows_184.map (prependEndpoint 13)) ++ (rows_185.map (prependEndpoint 13))

private theorem cover_4048 :
    PlainNodeCoverage [15,17] [] 1 1 1 0 6 rows_4048 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 1 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4048) Q7Query2475Cells01.cell_019
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_4048
    intro row hRow
    have hMember : row∈rows_184 := cover_184 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_4048
    intro row hRow
    have hMember : row∈rows_185 := cover_185 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4049 : List EndpointRow := (rows_187.map (prependEndpoint 18)) ++ (rows_188.map (prependEndpoint 18))

private theorem cover_4049 :
    PlainNodeCoverage [15,17] [] 1 1 1 1 7 rows_4049 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 1 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4049) Q7Query2475Cells01.cell_020
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 0 0 7 →
          prependEndpoint 18 row∈rows_4049
    intro row hRow
    have hMember : row∈rows_187 := cover_187 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 0 1 8 →
          prependEndpoint 18 row∈rows_4049
    intro row hRow
    have hMember : row∈rows_188 := cover_188 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4050 : List EndpointRow := (rows_4048.map (prependEndpoint 17)) ++ (rows_4049.map (prependEndpoint 17))

private theorem cover_4050 :
    PlainNodeCoverage [10,15,17] [] 1 0 1 1 4 rows_4050 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 0 1 1 4
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4050) Q7Query2475Cells01.cell_021
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4050
    intro row hRow
    have hMember : row∈rows_4048 := cover_4048 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4050
    intro row hRow
    have hMember : row∈rows_4049 := cover_4049 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4051 : List EndpointRow := (rows_4047.map (prependEndpoint 11)) ++ (rows_4050.map (prependEndpoint 11))

private theorem cover_4051 :
    PlainNodeCoverage [9,10,15,17] [] 0 0 1 0 6 rows_4051 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 0 0 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4051) Q7Query2174Cells02.cell_118
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_4051
    intro row hRow
    have hMember : row∈rows_4047 := cover_4047 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_4051
    intro row hRow
    have hMember : row∈rows_4050 := cover_4050 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4052 : List EndpointRow := (rows_200.map (prependEndpoint 4)) ++ (rows_201.map (prependEndpoint 4))

private theorem cover_4052 :
    PlainNodeCoverage [15,17] [] 0 0 0 0 7 rows_4052 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 0 0 0 7
    [(4,0,0),(4,0,1)] (fun row => row∈rows_4052) Q7Query2475Cells01.cell_022
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_4052
    intro row hRow
    have hMember : row∈rows_200 := cover_200 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_4052
    intro row hRow
    have hMember : row∈rows_201 := cover_201 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4053 : List EndpointRow := (rows_193.map (prependEndpoint 8)) ++ (rows_194.map (prependEndpoint 8))

private theorem cover_4053 :
    PlainNodeCoverage [15,17] [] 0 0 0 1 8 rows_4053 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 0 0 1 8
    [(8,1,0),(8,1,1)] (fun row => row∈rows_4053) Q7Query2475Cells01.cell_023
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_4053
    intro row hRow
    have hMember : row∈rows_193 := cover_193 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_4053
    intro row hRow
    have hMember : row∈rows_194 := cover_194 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4054 : List EndpointRow := (rows_4052.map (prependEndpoint 3)) ++ (rows_4053.map (prependEndpoint 3))

private theorem cover_4054 :
    PlainNodeCoverage [10,15,17] [] 1 1 0 0 2 rows_4054 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 1 0 0 2
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4054) Q7Query2475Cells01.cell_024
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4054
    intro row hRow
    have hMember : row∈rows_4052 := cover_4052 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4054
    intro row hRow
    have hMember : row∈rows_4053 := cover_4053 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4055 : List EndpointRow := (rows_331.map (prependEndpoint 14)) ++ (rows_332.map (prependEndpoint 14))

private theorem cover_4055 :
    PlainNodeCoverage [15,17] [] 0 1 1 0 6 rows_4055 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 1 1 0 6
    [(14,0,0),(14,0,1)] (fun row => row∈rows_4055) Q7Query2475Cells01.cell_025
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_4055
    intro row hRow
    have hMember : row∈rows_331 := cover_331 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_4055
    intro row hRow
    have hMember : row∈rows_332 := cover_332 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4056 : List EndpointRow := (rows_204.map (prependEndpoint 18)) ++ (rows_205.map (prependEndpoint 18))

private theorem cover_4056 :
    PlainNodeCoverage [15,17] [] 0 1 1 1 7 rows_4056 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 1 1 1 7
    [(18,1,0),(18,1,1)] (fun row => row∈rows_4056) Q7Query2475Cells01.cell_026
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_4056
    intro row hRow
    have hMember : row∈rows_204 := cover_204 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_4056
    intro row hRow
    have hMember : row∈rows_205 := cover_205 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4057 : List EndpointRow := (rows_4055.map (prependEndpoint 7)) ++ (rows_4056.map (prependEndpoint 7))

private theorem cover_4057 :
    PlainNodeCoverage [10,15,17] [] 1 1 0 1 3 rows_4057 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 1 0 1 3
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4057) Q7Query2475Cells01.cell_027
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4057
    intro row hRow
    have hMember : row∈rows_4055 := cover_4055 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4057
    intro row hRow
    have hMember : row∈rows_4056 := cover_4056 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4058 : List EndpointRow := (rows_4054.map (prependEndpoint 16)) ++ (rows_4057.map (prependEndpoint 16))

private theorem cover_4058 :
    PlainNodeCoverage [9,10,15,17] [] 0 0 1 1 7 rows_4058 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 0 0 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_4058) Q7Query2174Cells02.cell_119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_4058
    intro row hRow
    have hMember : row∈rows_4054 := cover_4054 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_4058
    intro row hRow
    have hMember : row∈rows_4057 := cover_4057 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4059 : List EndpointRow := (rows_4051.map (prependEndpoint 2)) ++ (rows_4058.map (prependEndpoint 2))

private theorem cover_4059 :
    PlainNodeCoverage [15,9,10,15,17] [] 1 0 0 0 9 rows_4059 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 1 0 0 0 9
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4059) Q7Query2475Cells01.cell_028
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4059
    intro row hRow
    have hMember : row∈rows_4051 := cover_4051 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4059
    intro row hRow
    have hMember : row∈rows_4058 := cover_4058 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4060 : List EndpointRow := (rows_4059.map (prependEndpoint 14))

private theorem cover_4060 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 0 1 0 8 rows_4060 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 0 1 0 8
    [(14,0,0)] (fun row => row∈rows_4060) Q7Query2475Cells01.cell_000
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 1 0 0 0 9 →
          prependEndpoint 14 row∈rows_4060
    intro row hRow
    have hMember : row∈rows_4059 := cover_4059 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_4061 : List EndpointRow := (rows_4052.map (prependEndpoint 3)) ++ (rows_4053.map (prependEndpoint 3))

private theorem cover_4061 :
    PlainNodeCoverage [10,15,17] [] 1 0 0 0 3 rows_4061 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 0 0 0 3
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4061) Q7Query2475Cells01.cell_029
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4061
    intro row hRow
    have hMember : row∈rows_4052 := cover_4052 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4061
    intro row hRow
    have hMember : row∈rows_4053 := cover_4053 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4062 : List EndpointRow := (rows_4055.map (prependEndpoint 7)) ++ (rows_4056.map (prependEndpoint 7))

private theorem cover_4062 :
    PlainNodeCoverage [10,15,17] [] 1 0 0 1 4 rows_4062 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 0 0 1 4
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4062) Q7Query2475Cells01.cell_030
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4062
    intro row hRow
    have hMember : row∈rows_4055 := cover_4055 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4062
    intro row hRow
    have hMember : row∈rows_4056 := cover_4056 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4063 : List EndpointRow := (rows_4061.map (prependEndpoint 11)) ++ (rows_4062.map (prependEndpoint 11))

private theorem cover_4063 :
    PlainNodeCoverage [9,10,15,17] [] 1 0 1 0 6 rows_4063 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 0 1 0 6
    [(11,0,0),(11,0,1)] (fun row => row∈rows_4063) Q7Query2174Cells02.cell_125
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_4063
    intro row hRow
    have hMember : row∈rows_4061 := cover_4061 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_4063
    intro row hRow
    have hMember : row∈rows_4062 := cover_4062 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4064 : List EndpointRow := (rows_4045.map (prependEndpoint 13)) ++ (rows_4046.map (prependEndpoint 13))

private theorem cover_4064 :
    PlainNodeCoverage [10,15,17] [] 1 1 1 0 2 rows_4064 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 1 1 0 2
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4064) Q7Query2475Cells01.cell_031
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4064
    intro row hRow
    have hMember : row∈rows_4045 := cover_4045 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4064
    intro row hRow
    have hMember : row∈rows_4046 := cover_4046 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4065 : List EndpointRow := (rows_4048.map (prependEndpoint 17)) ++ (rows_4049.map (prependEndpoint 17))

private theorem cover_4065 :
    PlainNodeCoverage [10,15,17] [] 1 1 1 1 3 rows_4065 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 1 1 1 1 3
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4065) Q7Query2475Cells01.cell_032
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4065
    intro row hRow
    have hMember : row∈rows_4048 := cover_4048 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4065
    intro row hRow
    have hMember : row∈rows_4049 := cover_4049 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4066 : List EndpointRow := (rows_4064.map (prependEndpoint 15)) ++ (rows_4065.map (prependEndpoint 15))

private theorem cover_4066 :
    PlainNodeCoverage [9,10,15,17] [] 1 0 1 1 7 rows_4066 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 0 1 1 7
    [(15,1,0),(15,1,1)] (fun row => row∈rows_4066) Q7Query2174Cells02.cell_126
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_4066
    intro row hRow
    have hMember : row∈rows_4064 := cover_4064 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_4066
    intro row hRow
    have hMember : row∈rows_4065 := cover_4065 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4067 : List EndpointRow := (rows_4063.map (prependEndpoint 12)) ++ (rows_4066.map (prependEndpoint 12))

private theorem cover_4067 :
    PlainNodeCoverage [15,9,10,15,17] [] 1 1 1 0 8 rows_4067 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 1 1 1 0 8
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4067) Q7Query2475Cells01.cell_033
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4067
    intro row hRow
    have hMember : row∈rows_4063 := cover_4063 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4067
    intro row hRow
    have hMember : row∈rows_4066 := cover_4066 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4068 : List EndpointRow := (rows_331.map (prependEndpoint 14)) ++ (rows_332.map (prependEndpoint 14))

private theorem cover_4068 :
    PlainNodeCoverage [15,17] [] 0 0 1 0 7 rows_4068 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 0 1 0 7
    [(14,0,0),(14,0,1)] (fun row => row∈rows_4068) Q7Query2475Cells01.cell_034
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_4068
    intro row hRow
    have hMember : row∈rows_331 := cover_331 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_4068
    intro row hRow
    have hMember : row∈rows_332 := cover_332 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4069 : List EndpointRow := (rows_204.map (prependEndpoint 18)) ++ (rows_205.map (prependEndpoint 18))

private theorem cover_4069 :
    PlainNodeCoverage [15,17] [] 0 0 1 1 8 rows_4069 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 0 1 1 8
    [(18,1,0),(18,1,1)] (fun row => row∈rows_4069) Q7Query2475Cells01.cell_035
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_4069
    intro row hRow
    have hMember : row∈rows_204 := cover_204 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_4069
    intro row hRow
    have hMember : row∈rows_205 := cover_205 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4070 : List EndpointRow := (rows_4068.map (prependEndpoint 3)) ++ (rows_4069.map (prependEndpoint 3))

private theorem cover_4070 :
    PlainNodeCoverage [10,15,17] [] 0 0 0 0 3 rows_4070 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 0 0 0 3
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4070) Q7Query2475Cells01.cell_036
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4070
    intro row hRow
    have hMember : row∈rows_4068 := cover_4068 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4070
    intro row hRow
    have hMember : row∈rows_4069 := cover_4069 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4071 : List EndpointRow := (rows_200.map (prependEndpoint 4)) ++ (rows_201.map (prependEndpoint 4))

private theorem cover_4071 :
    PlainNodeCoverage [15,17] [] 0 1 0 0 6 rows_4071 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 1 0 0 6
    [(4,0,0),(4,0,1)] (fun row => row∈rows_4071) Q7Query2475Cells01.cell_037
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_4071
    intro row hRow
    have hMember : row∈rows_200 := cover_200 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_4071
    intro row hRow
    have hMember : row∈rows_201 := cover_201 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4072 : List EndpointRow := (rows_193.map (prependEndpoint 8)) ++ (rows_194.map (prependEndpoint 8))

private theorem cover_4072 :
    PlainNodeCoverage [15,17] [] 0 1 0 1 7 rows_4072 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 0 1 0 1 7
    [(8,1,0),(8,1,1)] (fun row => row∈rows_4072) Q7Query2475Cells01.cell_038
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_4072
    intro row hRow
    have hMember : row∈rows_193 := cover_193 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_4072
    intro row hRow
    have hMember : row∈rows_194 := cover_194 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4073 : List EndpointRow := (rows_4071.map (prependEndpoint 8)) ++ (rows_4072.map (prependEndpoint 8))

private theorem cover_4073 :
    PlainNodeCoverage [10,15,17] [] 0 0 0 1 4 rows_4073 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 0 0 1 4
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4073) Q7Query2475Cells01.cell_039
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4073
    intro row hRow
    have hMember : row∈rows_4071 := cover_4071 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4073
    intro row hRow
    have hMember : row∈rows_4072 := cover_4072 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4074 : List EndpointRow := (rows_4070.map (prependEndpoint 1)) ++ (rows_4073.map (prependEndpoint 1))

private theorem cover_4074 :
    PlainNodeCoverage [9,10,15,17] [] 1 1 0 0 5 rows_4074 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 1 0 0 5
    [(1,0,0),(1,0,1)] (fun row => row∈rows_4074) Q7Query2174Cells02.cell_128
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_4074
    intro row hRow
    have hMember : row∈rows_4070 := cover_4070 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_4074
    intro row hRow
    have hMember : row∈rows_4073 := cover_4073 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4075 : List EndpointRow := (rows_184.map (prependEndpoint 13)) ++ (rows_185.map (prependEndpoint 13))

private theorem cover_4075 :
    PlainNodeCoverage [15,17] [] 1 0 1 0 7 rows_4075 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 0 1 0 7
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4075) Q7Query2475Cells01.cell_040
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_4075
    intro row hRow
    have hMember : row∈rows_184 := cover_184 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_4075
    intro row hRow
    have hMember : row∈rows_185 := cover_185 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4076 : List EndpointRow := (rows_187.map (prependEndpoint 18)) ++ (rows_188.map (prependEndpoint 18))

private theorem cover_4076 :
    PlainNodeCoverage [15,17] [] 1 0 1 1 8 rows_4076 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 0 1 1 8
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4076) Q7Query2475Cells01.cell_041
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 0 0 7 →
          prependEndpoint 18 row∈rows_4076
    intro row hRow
    have hMember : row∈rows_187 := cover_187 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 1 1 0 1 8 →
          prependEndpoint 18 row∈rows_4076
    intro row hRow
    have hMember : row∈rows_188 := cover_188 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4077 : List EndpointRow := (rows_4075.map (prependEndpoint 13)) ++ (rows_4076.map (prependEndpoint 13))

private theorem cover_4077 :
    PlainNodeCoverage [10,15,17] [] 0 1 1 0 2 rows_4077 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 1 1 0 2
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4077) Q7Query2475Cells01.cell_042
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4077
    intro row hRow
    have hMember : row∈rows_4075 := cover_4075 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4077
    intro row hRow
    have hMember : row∈rows_4076 := cover_4076 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4078 : List EndpointRow := (rows_196.map (prependEndpoint 3)) ++ (rows_197.map (prependEndpoint 3))

private theorem cover_4078 :
    PlainNodeCoverage [15,17] [] 1 1 0 0 6 rows_4078 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 1 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4078) Q7Query2475Cells01.cell_043
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈rows_4078
    intro row hRow
    have hMember : row∈rows_196 := cover_196 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈rows_4078
    intro row hRow
    have hMember : row∈rows_197 := cover_197 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4079 : List EndpointRow := (rows_190.map (prependEndpoint 8)) ++ (rows_191.map (prependEndpoint 8))

private theorem cover_4079 :
    PlainNodeCoverage [15,17] [] 1 1 0 1 7 rows_4079 := by
  apply prefix_cons_cover_of_edges 15 [17] [] 1 1 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4079) Q7Query2475Cells01.cell_044
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 0 0 7 →
          prependEndpoint 8 row∈rows_4079
    intro row hRow
    have hMember : row∈rows_190 := cover_190 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17] [] 0 1 0 1 8 →
          prependEndpoint 8 row∈rows_4079
    intro row hRow
    have hMember : row∈rows_191 := cover_191 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4080 : List EndpointRow := (rows_4078.map (prependEndpoint 18)) ++ (rows_4079.map (prependEndpoint 18))

private theorem cover_4080 :
    PlainNodeCoverage [10,15,17] [] 0 1 1 1 3 rows_4080 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 1 1 1 3
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4080) Q7Query2475Cells01.cell_045
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4080
    intro row hRow
    have hMember : row∈rows_4078 := cover_4078 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4080
    intro row hRow
    have hMember : row∈rows_4079 := cover_4079 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4081 : List EndpointRow := (rows_4077.map (prependEndpoint 5)) ++ (rows_4080.map (prependEndpoint 5))

private theorem cover_4081 :
    PlainNodeCoverage [9,10,15,17] [] 1 1 0 1 6 rows_4081 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 1 0 1 6
    [(5,1,0),(5,1,1)] (fun row => row∈rows_4081) Q7Query2174Cells02.cell_129
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_4081
    intro row hRow
    have hMember : row∈rows_4077 := cover_4077 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_4081
    intro row hRow
    have hMember : row∈rows_4080 := cover_4080 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4082 : List EndpointRow := (rows_4074.map (prependEndpoint 17)) ++ (rows_4081.map (prependEndpoint 17))

private theorem cover_4082 :
    PlainNodeCoverage [15,9,10,15,17] [] 1 1 1 1 9 rows_4082 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 1 1 1 1 9
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4082) Q7Query2475Cells01.cell_046
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4082
    intro row hRow
    have hMember : row∈rows_4074 := cover_4074 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4082
    intro row hRow
    have hMember : row∈rows_4081 := cover_4081 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4083 : List EndpointRow := (rows_4067.map (prependEndpoint 18)) ++ (rows_4082.map (prependEndpoint 18))

private theorem cover_4083 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 0 1 1 9 rows_4083 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 0 1 1 9
    [(18,1,0),(18,1,1)] (fun row => row∈rows_4083) Q7Query2475Cells01.cell_001
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_4083
    intro row hRow
    have hMember : row∈rows_4067 := cover_4067 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_4083
    intro row hRow
    have hMember : row∈rows_4082 := cover_4082 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4084 : List EndpointRow := (rows_4060.map (prependEndpoint 13)) ++ (rows_4083.map (prependEndpoint 13))

private theorem cover_4084 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 0 1 0 4 rows_4084 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 0 1 0 4
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4084) Q7Query2475Cells01.cell_047
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_4084
    intro row hRow
    have hMember : row∈rows_4060 := cover_4060 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_4084
    intro row hRow
    have hMember : row∈rows_4083 := cover_4083 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4085 : List EndpointRow := []

private theorem cover_4085 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 1 0 0 7 rows_4085 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 1 0 0 7
    [] (fun row => row∈rows_4085) Q7Query2475Cells01.cell_002
  intro edge hEdge
  cases hEdge

private def rows_4086 : List EndpointRow := (rows_4070.map (prependEndpoint 1)) ++ (rows_4073.map (prependEndpoint 1))

private theorem cover_4086 :
    PlainNodeCoverage [9,10,15,17] [] 1 0 0 0 6 rows_4086 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 0 0 0 6
    [(1,0,0),(1,0,1)] (fun row => row∈rows_4086) Q7Query2174Cells02.cell_140
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_4086
    intro row hRow
    have hMember : row∈rows_4070 := cover_4070 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_4086
    intro row hRow
    have hMember : row∈rows_4073 := cover_4073 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4087 : List EndpointRow := (rows_4077.map (prependEndpoint 5)) ++ (rows_4080.map (prependEndpoint 5))

private theorem cover_4087 :
    PlainNodeCoverage [9,10,15,17] [] 1 0 0 1 7 rows_4087 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 0 0 1 7
    [(5,1,0),(5,1,1)] (fun row => row∈rows_4087) Q7Query2174Cells02.cell_141
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_4087
    intro row hRow
    have hMember : row∈rows_4077 := cover_4077 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_4087
    intro row hRow
    have hMember : row∈rows_4080 := cover_4080 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4088 : List EndpointRow := (rows_4086.map (prependEndpoint 13)) ++ (rows_4087.map (prependEndpoint 13))

private theorem cover_4088 :
    PlainNodeCoverage [15,9,10,15,17] [] 0 1 1 0 8 rows_4088 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 0 1 1 0 8
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4088) Q7Query2475Cells01.cell_048
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4088
    intro row hRow
    have hMember : row∈rows_4086 := cover_4086 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4088
    intro row hRow
    have hMember : row∈rows_4087 := cover_4087 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4089 : List EndpointRow := (rows_4061.map (prependEndpoint 11)) ++ (rows_4062.map (prependEndpoint 11))

private theorem cover_4089 :
    PlainNodeCoverage [9,10,15,17] [] 1 1 1 0 5 rows_4089 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 1 1 0 5
    [(11,0,0),(11,0,1)] (fun row => row∈rows_4089) Q7Query2174Cells02.cell_143
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_4089
    intro row hRow
    have hMember : row∈rows_4061 := cover_4061 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_4089
    intro row hRow
    have hMember : row∈rows_4062 := cover_4062 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4090 : List EndpointRow := (rows_4064.map (prependEndpoint 15)) ++ (rows_4065.map (prependEndpoint 15))

private theorem cover_4090 :
    PlainNodeCoverage [9,10,15,17] [] 1 1 1 1 6 rows_4090 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 1 1 1 1 6
    [(15,1,0),(15,1,1)] (fun row => row∈rows_4090) Q7Query2174Cells02.cell_144
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_4090
    intro row hRow
    have hMember : row∈rows_4064 := cover_4064 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_4090
    intro row hRow
    have hMember : row∈rows_4065 := cover_4065 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4091 : List EndpointRow := (rows_4089.map (prependEndpoint 17)) ++ (rows_4090.map (prependEndpoint 17))

private theorem cover_4091 :
    PlainNodeCoverage [15,9,10,15,17] [] 0 1 1 1 9 rows_4091 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 0 1 1 1 9
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4091) Q7Query2475Cells01.cell_049
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4091
    intro row hRow
    have hMember : row∈rows_4089 := cover_4089 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4091
    intro row hRow
    have hMember : row∈rows_4090 := cover_4090 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4092 : List EndpointRow := (rows_4088.map (prependEndpoint 8)) ++ (rows_4091.map (prependEndpoint 8))

private theorem cover_4092 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 1 0 1 8 rows_4092 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 1 0 1 8
    [(8,1,0),(8,1,1)] (fun row => row∈rows_4092) Q7Query2475Cells01.cell_003
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_4092
    intro row hRow
    have hMember : row∈rows_4088 := cover_4088 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_4092
    intro row hRow
    have hMember : row∈rows_4091 := cover_4091 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4093 : List EndpointRow := (rows_4085.map (prependEndpoint 18)) ++ (rows_4092.map (prependEndpoint 18))

private theorem cover_4093 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 0 1 1 5 rows_4093 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 0 1 1 5
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4093) Q7Query2475Cells01.cell_050
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 0 0 7 →
          prependEndpoint 18 row∈rows_4093
    intro row hRow
    have hMember : row∈rows_4085 := cover_4085 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 0 1 8 →
          prependEndpoint 18 row∈rows_4093
    intro row hRow
    have hMember : row∈rows_4092 := cover_4092 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4094 : List EndpointRow := (rows_4084.map (prependEndpoint 11)) ++ (rows_4093.map (prependEndpoint 11))

private theorem cover_4094 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 1 0 1 0 6 rows_4094 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 1 0 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4094) Q7Query2174Cells01.cell_032
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_4094
    intro row hRow
    have hMember : row∈rows_4084 := cover_4084 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_4094
    intro row hRow
    have hMember : row∈rows_4093 := cover_4093 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4095 : List EndpointRow := (rows_4086.map (prependEndpoint 13)) ++ (rows_4087.map (prependEndpoint 13))

private theorem cover_4095 :
    PlainNodeCoverage [15,9,10,15,17] [] 0 0 1 0 9 rows_4095 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 0 0 1 0 9
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4095) Q7Query2475Cells01.cell_051
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4095
    intro row hRow
    have hMember : row∈rows_4086 := cover_4086 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4095
    intro row hRow
    have hMember : row∈rows_4087 := cover_4087 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4096 : List EndpointRow := (rows_4063.map (prependEndpoint 12)) ++ (rows_4066.map (prependEndpoint 12))

private theorem cover_4096 :
    PlainNodeCoverage [15,9,10,15,17] [] 1 0 1 0 9 rows_4096 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 1 0 1 0 9
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4096) Q7Query2475Cells01.cell_052
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4096
    intro row hRow
    have hMember : row∈rows_4063 := cover_4063 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4096
    intro row hRow
    have hMember : row∈rows_4066 := cover_4066 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4097 : List EndpointRow := (rows_4095.map (prependEndpoint 9)) ++ (rows_4096.map (prependEndpoint 14))

private theorem cover_4097 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 0 1 0 8 rows_4097 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 0 1 0 8
    [(9,1,0),(14,1,0)] (fun row => row∈rows_4097) Q7Query2475Cells01.cell_008
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 0 1 0 9 →
          prependEndpoint 9 row∈rows_4097
    intro row hRow
    have hMember : row∈rows_4095 := cover_4095 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 1 0 1 0 9 →
          prependEndpoint 14 row∈rows_4097
    intro row hRow
    have hMember : row∈rows_4096 := cover_4096 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4098 : List EndpointRow := []

private theorem cover_4098 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 0 1 1 9 rows_4098 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 0 1 1 9
    [] (fun row => row∈rows_4098) Q7Query2475Cells01.cell_009
  intro edge hEdge
  cases hEdge

private def rows_4099 : List EndpointRow := (rows_4097.map (prependEndpoint 3)) ++ (rows_4098.map (prependEndpoint 3))

private theorem cover_4099 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 1 0 0 3 rows_4099 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 1 0 0 3
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4099) Q7Query2475Cells01.cell_053
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈rows_4099
    intro row hRow
    have hMember : row∈rows_4097 := cover_4097 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈rows_4099
    intro row hRow
    have hMember : row∈rows_4098 := cover_4098 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4100 : List EndpointRow := []

private theorem cover_4100 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 1 0 0 7 rows_4100 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 1 0 0 7
    [] (fun row => row∈rows_4100) Q7Query2475Cells01.cell_004
  intro edge hEdge
  cases hEdge

private def rows_4101 : List EndpointRow := (rows_4075.map (prependEndpoint 13)) ++ (rows_4076.map (prependEndpoint 13))

private theorem cover_4101 :
    PlainNodeCoverage [10,15,17] [] 0 0 1 0 3 rows_4101 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 0 1 0 3
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4101) Q7Query2475Cells01.cell_054
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4101
    intro row hRow
    have hMember : row∈rows_4075 := cover_4075 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4101
    intro row hRow
    have hMember : row∈rows_4076 := cover_4076 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4102 : List EndpointRow := (rows_4078.map (prependEndpoint 18)) ++ (rows_4079.map (prependEndpoint 18))

private theorem cover_4102 :
    PlainNodeCoverage [10,15,17] [] 0 0 1 1 4 rows_4102 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 0 1 1 4
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4102) Q7Query2475Cells01.cell_055
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4102
    intro row hRow
    have hMember : row∈rows_4078 := cover_4078 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4102
    intro row hRow
    have hMember : row∈rows_4079 := cover_4079 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4103 : List EndpointRow := (rows_4101.map (prependEndpoint 1)) ++ (rows_4102.map (prependEndpoint 1))

private theorem cover_4103 :
    PlainNodeCoverage [9,10,15,17] [] 0 0 0 0 6 rows_4103 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 0 0 0 0 6
    [(1,1,0),(1,1,1)] (fun row => row∈rows_4103) Q7Query2174Cells02.cell_133
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_4103
    intro row hRow
    have hMember : row∈rows_4101 := cover_4101 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_4103
    intro row hRow
    have hMember : row∈rows_4102 := cover_4102 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4104 : List EndpointRow := (rows_4068.map (prependEndpoint 3)) ++ (rows_4069.map (prependEndpoint 3))

private theorem cover_4104 :
    PlainNodeCoverage [10,15,17] [] 0 1 0 0 2 rows_4104 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 1 0 0 2
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4104) Q7Query2475Cells01.cell_056
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4104
    intro row hRow
    have hMember : row∈rows_4068 := cover_4068 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4104
    intro row hRow
    have hMember : row∈rows_4069 := cover_4069 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4105 : List EndpointRow := (rows_4071.map (prependEndpoint 8)) ++ (rows_4072.map (prependEndpoint 8))

private theorem cover_4105 :
    PlainNodeCoverage [10,15,17] [] 0 1 0 1 3 rows_4105 := by
  apply prefix_cons_cover_of_edges 10 [15,17] [] 0 1 0 1 3
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4105) Q7Query2475Cells01.cell_057
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4105
    intro row hRow
    have hMember : row∈rows_4071 := cover_4071 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,17] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4105
    intro row hRow
    have hMember : row∈rows_4072 := cover_4072 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4106 : List EndpointRow := (rows_4104.map (prependEndpoint 6)) ++ (rows_4105.map (prependEndpoint 6))

private theorem cover_4106 :
    PlainNodeCoverage [9,10,15,17] [] 0 0 0 1 7 rows_4106 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 0 0 0 1 7
    [(6,0,0),(6,0,1)] (fun row => row∈rows_4106) Q7Query2174Cells02.cell_134
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_4106
    intro row hRow
    have hMember : row∈rows_4104 := cover_4104 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_4106
    intro row hRow
    have hMember : row∈rows_4105 := cover_4105 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4107 : List EndpointRow := (rows_4103.map (prependEndpoint 3)) ++ (rows_4106.map (prependEndpoint 3))

private theorem cover_4107 :
    PlainNodeCoverage [15,9,10,15,17] [] 0 1 0 0 8 rows_4107 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 0 1 0 0 8
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4107) Q7Query2475Cells01.cell_058
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4107
    intro row hRow
    have hMember : row∈rows_4103 := cover_4103 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4107
    intro row hRow
    have hMember : row∈rows_4106 := cover_4106 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4108 : List EndpointRow := (rows_4047.map (prependEndpoint 11)) ++ (rows_4050.map (prependEndpoint 11))

private theorem cover_4108 :
    PlainNodeCoverage [9,10,15,17] [] 0 1 1 0 5 rows_4108 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 0 1 1 0 5
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4108) Q7Query2174Cells02.cell_136
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_4108
    intro row hRow
    have hMember : row∈rows_4047 := cover_4047 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_4108
    intro row hRow
    have hMember : row∈rows_4050 := cover_4050 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4109 : List EndpointRow := (rows_4054.map (prependEndpoint 16)) ++ (rows_4057.map (prependEndpoint 16))

private theorem cover_4109 :
    PlainNodeCoverage [9,10,15,17] [] 0 1 1 1 6 rows_4109 := by
  apply prefix_cons_cover_of_edges 9 [10,15,17] [] 0 1 1 1 6
    [(16,0,0),(16,0,1)] (fun row => row∈rows_4109) Q7Query2174Cells02.cell_137
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_4109
    intro row hRow
    have hMember : row∈rows_4054 := cover_4054 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,15,17] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_4109
    intro row hRow
    have hMember : row∈rows_4057 := cover_4057 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4110 : List EndpointRow := (rows_4108.map (prependEndpoint 7)) ++ (rows_4109.map (prependEndpoint 7))

private theorem cover_4110 :
    PlainNodeCoverage [15,9,10,15,17] [] 0 1 0 1 9 rows_4110 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 0 1 0 1 9
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4110) Q7Query2475Cells01.cell_059
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4110
    intro row hRow
    have hMember : row∈rows_4108 := cover_4108 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4110
    intro row hRow
    have hMember : row∈rows_4109 := cover_4109 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4111 : List EndpointRow := (rows_4107.map (prependEndpoint 9)) ++ (rows_4110.map (prependEndpoint 9))

private theorem cover_4111 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 1 0 1 8 rows_4111 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 1 0 1 8
    [(9,0,0),(9,0,1)] (fun row => row∈rows_4111) Q7Query2475Cells01.cell_005
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_4111
    intro row hRow
    have hMember : row∈rows_4107 := cover_4107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_4111
    intro row hRow
    have hMember : row∈rows_4110 := cover_4110 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4112 : List EndpointRow := (rows_4100.map (prependEndpoint 8)) ++ (rows_4111.map (prependEndpoint 8))

private theorem cover_4112 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 1 0 1 4 rows_4112 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 1 0 1 4
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4112) Q7Query2475Cells01.cell_060
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 0 0 7 →
          prependEndpoint 8 row∈rows_4112
    intro row hRow
    have hMember : row∈rows_4100 := cover_4100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 0 1 8 →
          prependEndpoint 8 row∈rows_4112
    intro row hRow
    have hMember : row∈rows_4111 := cover_4111 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4113 : List EndpointRow := (rows_4099.map (prependEndpoint 16)) ++ (rows_4112.map (prependEndpoint 16))

private theorem cover_4113 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 1 0 1 1 7 rows_4113 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 1 0 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_4113) Q7Query2174Cells01.cell_041
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_4113
    intro row hRow
    have hMember : row∈rows_4099 := cover_4099 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_4113
    intro row hRow
    have hMember : row∈rows_4112 := cover_4112 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4114 : List EndpointRow := (rows_4094.map (prependEndpoint 12)) ++ (rows_4113.map (prependEndpoint 12))

private theorem cover_4114 :
    PlainNodeCoverage [13,10,12,17,15,9,10,15,17] [] 1 0 1 0 7 rows_4114 := by
  apply prefix_cons_cover_of_edges 13 [10,12,17,15,9,10,15,17] [] 1 0 1 0 7
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4114) Q7Query2174Cells02.cell_076
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4114
    intro row hRow
    have hMember : row∈rows_4094 := cover_4094 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4114
    intro row hRow
    have hMember : row∈rows_4113 := cover_4113 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4115 : List EndpointRow := (rows_4103.map (prependEndpoint 3)) ++ (rows_4106.map (prependEndpoint 3))

private theorem cover_4115 :
    PlainNodeCoverage [15,9,10,15,17] [] 0 0 0 0 9 rows_4115 := by
  apply prefix_cons_cover_of_edges 15 [9,10,15,17] [] 0 0 0 0 9
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4115) Q7Query2475Cells01.cell_061
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4115
    intro row hRow
    have hMember : row∈rows_4103 := cover_4103 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,10,15,17] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4115
    intro row hRow
    have hMember : row∈rows_4106 := cover_4106 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4116 : List EndpointRow := (rows_4115.map (prependEndpoint 4)) ++ (rows_4059.map (prependEndpoint 9))

private theorem cover_4116 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 0 0 0 8 rows_4116 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 0 0 0 8
    [(4,0,0),(9,0,0)] (fun row => row∈rows_4116) Q7Query2475Cells01.cell_014
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 0 0 0 9 →
          prependEndpoint 4 row∈rows_4116
    intro row hRow
    have hMember : row∈rows_4115 := cover_4115 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 1 0 0 0 9 →
          prependEndpoint 9 row∈rows_4116
    intro row hRow
    have hMember : row∈rows_4059 := cover_4059 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4117 : List EndpointRow := (rows_4088.map (prependEndpoint 8)) ++ (rows_4091.map (prependEndpoint 8))

private theorem cover_4117 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 0 0 1 9 rows_4117 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 0 0 1 9
    [(8,1,0),(8,1,1)] (fun row => row∈rows_4117) Q7Query2475Cells01.cell_015
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_4117
    intro row hRow
    have hMember : row∈rows_4088 := cover_4088 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_4117
    intro row hRow
    have hMember : row∈rows_4091 := cover_4091 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4118 : List EndpointRow := (rows_4116.map (prependEndpoint 14)) ++ (rows_4117.map (prependEndpoint 14))

private theorem cover_4118 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 0 1 0 4 rows_4118 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 0 1 0 4
    [(14,0,0),(14,0,1)] (fun row => row∈rows_4118) Q7Query2475Cells01.cell_062
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_4118
    intro row hRow
    have hMember : row∈rows_4116 := cover_4116 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_4118
    intro row hRow
    have hMember : row∈rows_4117 := cover_4117 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4119 : List EndpointRow := []

private theorem cover_4119 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 1 1 0 7 rows_4119 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 1 1 0 7
    [] (fun row => row∈rows_4119) Q7Query2475Cells01.cell_012
  intro edge hEdge
  cases hEdge

private def rows_4120 : List EndpointRow := (rows_4067.map (prependEndpoint 18)) ++ (rows_4082.map (prependEndpoint 18))

private theorem cover_4120 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 1 1 1 1 8 rows_4120 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 1 1 1 1 8
    [(18,1,0),(18,1,1)] (fun row => row∈rows_4120) Q7Query2475Cells01.cell_013
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_4120
    intro row hRow
    have hMember : row∈rows_4067 := cover_4067 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_4120
    intro row hRow
    have hMember : row∈rows_4082 := cover_4082 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4121 : List EndpointRow := (rows_4119.map (prependEndpoint 18)) ++ (rows_4120.map (prependEndpoint 18))

private theorem cover_4121 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 0 1 1 5 rows_4121 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 0 1 1 5
    [(18,1,0),(18,1,1)] (fun row => row∈rows_4121) Q7Query2475Cells01.cell_063
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_4121
    intro row hRow
    have hMember : row∈rows_4119 := cover_4119 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_4121
    intro row hRow
    have hMember : row∈rows_4120 := cover_4120 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4122 : List EndpointRow := (rows_4118.map (prependEndpoint 1)) ++ (rows_4121.map (prependEndpoint 1))

private theorem cover_4122 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 1 1 0 0 5 rows_4122 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 1 1 0 0 5
    [(1,1,0),(1,1,1)] (fun row => row∈rows_4122) Q7Query2174Cells01.cell_049
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_4122
    intro row hRow
    have hMember : row∈rows_4118 := cover_4118 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_4122
    intro row hRow
    have hMember : row∈rows_4121 := cover_4121 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4123 : List EndpointRow := (rows_4095.map (prependEndpoint 4))

private theorem cover_4123 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 0 0 0 8 rows_4123 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 0 0 0 8
    [(4,1,0)] (fun row => row∈rows_4123) Q7Query2475Cells01.cell_010
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 0 1 0 9 →
          prependEndpoint 4 row∈rows_4123
    intro row hRow
    have hMember : row∈rows_4095 := cover_4095 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_4124 : List EndpointRow := (rows_4107.map (prependEndpoint 9)) ++ (rows_4110.map (prependEndpoint 9))

private theorem cover_4124 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 0 0 1 9 rows_4124 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 0 0 1 9
    [(9,0,0),(9,0,1)] (fun row => row∈rows_4124) Q7Query2475Cells01.cell_011
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_4124
    intro row hRow
    have hMember : row∈rows_4107 := cover_4107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [15,9,10,15,17] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_4124
    intro row hRow
    have hMember : row∈rows_4110 := cover_4110 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4125 : List EndpointRow := (rows_4123.map (prependEndpoint 4)) ++ (rows_4124.map (prependEndpoint 4))

private theorem cover_4125 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 1 0 0 3 rows_4125 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 1 0 0 3
    [(4,0,0),(4,0,1)] (fun row => row∈rows_4125) Q7Query2475Cells01.cell_064
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_4125
    intro row hRow
    have hMember : row∈rows_4123 := cover_4123 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_4125
    intro row hRow
    have hMember : row∈rows_4124 := cover_4124 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4126 : List EndpointRow := []

private theorem cover_4126 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 1 1 0 7 rows_4126 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 1 1 0 7
    [] (fun row => row∈rows_4126) Q7Query2475Cells01.cell_006
  intro edge hEdge
  cases hEdge

private def rows_4127 : List EndpointRow := []

private theorem cover_4127 :
    PlainNodeCoverage [17,15,9,10,15,17] [] 0 1 1 1 8 rows_4127 := by
  apply prefix_cons_cover_of_edges 17 [15,9,10,15,17] [] 0 1 1 1 8
    [] (fun row => row∈rows_4127) Q7Query2475Cells01.cell_007
  intro edge hEdge
  cases hEdge

private def rows_4128 : List EndpointRow := (rows_4126.map (prependEndpoint 8)) ++ (rows_4127.map (prependEndpoint 8))

private theorem cover_4128 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 1 0 1 4 rows_4128 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 1 0 1 4
    [(8,1,0),(8,1,1)] (fun row => row∈rows_4128) Q7Query2475Cells01.cell_065
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_4128
    intro row hRow
    have hMember : row∈rows_4126 := cover_4126 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_4128
    intro row hRow
    have hMember : row∈rows_4127 := cover_4127 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4129 : List EndpointRow := (rows_4125.map (prependEndpoint 6)) ++ (rows_4128.map (prependEndpoint 6))

private theorem cover_4129 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 1 1 0 1 6 rows_4129 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 1 1 0 1 6
    [(6,0,0),(6,0,1)] (fun row => row∈rows_4129) Q7Query2174Cells01.cell_059
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_4129
    intro row hRow
    have hMember : row∈rows_4125 := cover_4125 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_4129
    intro row hRow
    have hMember : row∈rows_4128 := cover_4128 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4130 : List EndpointRow := (rows_4122.map (prependEndpoint 17)) ++ (rows_4129.map (prependEndpoint 17))

private theorem cover_4130 :
    PlainNodeCoverage [13,10,12,17,15,9,10,15,17] [] 1 0 1 1 8 rows_4130 := by
  apply prefix_cons_cover_of_edges 13 [10,12,17,15,9,10,15,17] [] 1 0 1 1 8
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4130) Q7Query2174Cells02.cell_089
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4130
    intro row hRow
    have hMember : row∈rows_4122 := cover_4122 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4130
    intro row hRow
    have hMember : row∈rows_4129 := cover_4129 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4131 : List EndpointRow := (rows_4114.map (prependEndpoint 13)) ++ (rows_4130.map (prependEndpoint 13))

private theorem cover_4131 :
    PlainNodeCoverage [15,13,10,12,17,15,9,10,15,17] [] 0 1 1 0 7 rows_4131 := by
  apply prefix_cons_cover_of_edges 15 [13,10,12,17,15,9,10,15,17] [] 0 1 1 0 7
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4131) Q7Query2174Cells02.cell_090
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,12,17,15,9,10,15,17] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4131
    intro row hRow
    have hMember : row∈rows_4114 := cover_4114 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,12,17,15,9,10,15,17] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4131
    intro row hRow
    have hMember : row∈rows_4130 := cover_4130 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4132 : List EndpointRow := (rows_4097.map (prependEndpoint 3)) ++ (rows_4098.map (prependEndpoint 3))

private theorem cover_4132 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 0 0 0 4 rows_4132 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 0 0 0 4
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4132) Q7Query2475Cells01.cell_066
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈rows_4132
    intro row hRow
    have hMember : row∈rows_4097 := cover_4097 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈rows_4132
    intro row hRow
    have hMember : row∈rows_4098 := cover_4098 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4133 : List EndpointRow := (rows_4100.map (prependEndpoint 8)) ++ (rows_4111.map (prependEndpoint 8))

private theorem cover_4133 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 0 0 1 5 rows_4133 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 0 0 1 5
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4133) Q7Query2475Cells01.cell_067
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 0 0 7 →
          prependEndpoint 8 row∈rows_4133
    intro row hRow
    have hMember : row∈rows_4100 := cover_4100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 0 1 8 →
          prependEndpoint 8 row∈rows_4133
    intro row hRow
    have hMember : row∈rows_4111 := cover_4111 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4134 : List EndpointRow := (rows_4132.map (prependEndpoint 12)) ++ (rows_4133.map (prependEndpoint 12))

private theorem cover_4134 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 0 0 1 0 6 rows_4134 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 0 0 1 0 6
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4134) Q7Query2174Cells01.cell_063
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_4134
    intro row hRow
    have hMember : row∈rows_4132 := cover_4132 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_4134
    intro row hRow
    have hMember : row∈rows_4133 := cover_4133 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4135 : List EndpointRow := (rows_4060.map (prependEndpoint 13)) ++ (rows_4083.map (prependEndpoint 13))

private theorem cover_4135 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 1 1 0 3 rows_4135 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 1 1 0 3
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4135) Q7Query2475Cells01.cell_068
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_4135
    intro row hRow
    have hMember : row∈rows_4060 := cover_4060 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_4135
    intro row hRow
    have hMember : row∈rows_4083 := cover_4083 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4136 : List EndpointRow := (rows_4085.map (prependEndpoint 18)) ++ (rows_4092.map (prependEndpoint 18))

private theorem cover_4136 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 1 1 1 1 4 rows_4136 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 1 1 1 1 4
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4136) Q7Query2475Cells01.cell_069
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 0 0 7 →
          prependEndpoint 18 row∈rows_4136
    intro row hRow
    have hMember : row∈rows_4085 := cover_4085 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 0 1 8 →
          prependEndpoint 18 row∈rows_4136
    intro row hRow
    have hMember : row∈rows_4092 := cover_4092 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4137 : List EndpointRow := (rows_4135.map (prependEndpoint 16)) ++ (rows_4136.map (prependEndpoint 16))

private theorem cover_4137 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 0 0 1 1 7 rows_4137 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 0 0 1 1 7
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4137) Q7Query2174Cells01.cell_066
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_4137
    intro row hRow
    have hMember : row∈rows_4135 := cover_4135 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_4137
    intro row hRow
    have hMember : row∈rows_4136 := cover_4136 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4138 : List EndpointRow := (rows_4134.map (prependEndpoint 2)) ++ (rows_4137.map (prependEndpoint 2))

private theorem cover_4138 :
    PlainNodeCoverage [13,10,12,17,15,9,10,15,17] [] 1 1 0 0 6 rows_4138 := by
  apply prefix_cons_cover_of_edges 13 [10,12,17,15,9,10,15,17] [] 1 1 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4138) Q7Query2174Cells02.cell_095
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4138
    intro row hRow
    have hMember : row∈rows_4134 := cover_4134 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4138
    intro row hRow
    have hMember : row∈rows_4137 := cover_4137 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4139 : List EndpointRow := (rows_4123.map (prependEndpoint 4)) ++ (rows_4124.map (prependEndpoint 4))

private theorem cover_4139 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 0 0 0 4 rows_4139 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 0 0 0 4
    [(4,0,0),(4,0,1)] (fun row => row∈rows_4139) Q7Query2475Cells01.cell_070
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_4139
    intro row hRow
    have hMember : row∈rows_4123 := cover_4123 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_4139
    intro row hRow
    have hMember : row∈rows_4124 := cover_4124 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4140 : List EndpointRow := (rows_4126.map (prependEndpoint 8)) ++ (rows_4127.map (prependEndpoint 8))

private theorem cover_4140 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 0 0 1 5 rows_4140 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 0 0 1 5
    [(8,1,0),(8,1,1)] (fun row => row∈rows_4140) Q7Query2475Cells01.cell_071
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_4140
    intro row hRow
    have hMember : row∈rows_4126 := cover_4126 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_4140
    intro row hRow
    have hMember : row∈rows_4127 := cover_4127 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4141 : List EndpointRow := (rows_4139.map (prependEndpoint 2)) ++ (rows_4140.map (prependEndpoint 2))

private theorem cover_4141 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 0 1 0 0 5 rows_4141 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 0 1 0 0 5
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4141) Q7Query2174Cells01.cell_070
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_4141
    intro row hRow
    have hMember : row∈rows_4139 := cover_4139 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_4141
    intro row hRow
    have hMember : row∈rows_4140 := cover_4140 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4142 : List EndpointRow := (rows_4116.map (prependEndpoint 14)) ++ (rows_4117.map (prependEndpoint 14))

private theorem cover_4142 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 1 1 0 3 rows_4142 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 1 1 0 3
    [(14,0,0),(14,0,1)] (fun row => row∈rows_4142) Q7Query2475Cells01.cell_072
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_4142
    intro row hRow
    have hMember : row∈rows_4116 := cover_4116 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_4142
    intro row hRow
    have hMember : row∈rows_4117 := cover_4117 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4143 : List EndpointRow := (rows_4119.map (prependEndpoint 18)) ++ (rows_4120.map (prependEndpoint 18))

private theorem cover_4143 :
    PlainNodeCoverage [12,17,15,9,10,15,17] [] 0 1 1 1 4 rows_4143 := by
  apply prefix_cons_cover_of_edges 12 [17,15,9,10,15,17] [] 0 1 1 1 4
    [(18,1,0),(18,1,1)] (fun row => row∈rows_4143) Q7Query2475Cells01.cell_073
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_4143
    intro row hRow
    have hMember : row∈rows_4119 := cover_4119 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,15,9,10,15,17] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_4143
    intro row hRow
    have hMember : row∈rows_4120 := cover_4120 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4144 : List EndpointRow := (rows_4142.map (prependEndpoint 6)) ++ (rows_4143.map (prependEndpoint 6))

private theorem cover_4144 :
    PlainNodeCoverage [10,12,17,15,9,10,15,17] [] 0 1 0 1 6 rows_4144 := by
  apply prefix_cons_cover_of_edges 10 [12,17,15,9,10,15,17] [] 0 1 0 1 6
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4144) Q7Query2174Cells01.cell_074
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_4144
    intro row hRow
    have hMember : row∈rows_4142 := cover_4142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,17,15,9,10,15,17] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_4144
    intro row hRow
    have hMember : row∈rows_4143 := cover_4143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4145 : List EndpointRow := (rows_4141.map (prependEndpoint 7)) ++ (rows_4144.map (prependEndpoint 7))

private theorem cover_4145 :
    PlainNodeCoverage [13,10,12,17,15,9,10,15,17] [] 1 1 0 1 7 rows_4145 := by
  apply prefix_cons_cover_of_edges 13 [10,12,17,15,9,10,15,17] [] 1 1 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4145) Q7Query2174Cells02.cell_100
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_4145
    intro row hRow
    have hMember : row∈rows_4141 := cover_4141 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,17,15,9,10,15,17] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_4145
    intro row hRow
    have hMember : row∈rows_4144 := cover_4144 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4146 : List EndpointRow := (rows_4138.map (prependEndpoint 18)) ++ (rows_4145.map (prependEndpoint 18))

private theorem cover_4146 :
    PlainNodeCoverage [15,13,10,12,17,15,9,10,15,17] [] 0 1 1 1 8 rows_4146 := by
  apply prefix_cons_cover_of_edges 15 [13,10,12,17,15,9,10,15,17] [] 0 1 1 1 8
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4146) Q7Query2174Cells02.cell_101
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,12,17,15,9,10,15,17] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4146
    intro row hRow
    have hMember : row∈rows_4138 := cover_4138 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,10,12,17,15,9,10,15,17] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4146
    intro row hRow
    have hMember : row∈rows_4145 := cover_4145 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_4131++rows_4146

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈phase7AnnotatedRows savedTarget → row∈memoRows := by
  intro row hRow
  change row∈prefixPreimagesWithPorts savedTarget [] 0 1 1 0 7 ++
    prefixPreimagesWithPorts savedTarget [] 0 1 1 1 8 at hRow
  rcases List.mem_append.mp hRow with hZero | hOne
  · exact List.mem_append.mpr (Or.inl (cover_4131 row hZero))
  · exact List.mem_append.mpr (Or.inr (cover_4146 row hOne))

theorem memo_terminal_cover_all :
    memoRows.all (fun row => if phase7AnnotatedTerminalPossible row.1 row.2.1 row.2.2=true
      then decide (row∈savedOutputs) else true)=true := by
  decide

theorem saved_query2475_memoized_coverage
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
#print axioms cover_184
#print axioms cover_185
#print axioms cover_187
#print axioms cover_188
#print axioms cover_190
#print axioms cover_191
#print axioms cover_193
#print axioms cover_194
#print axioms cover_196
#print axioms cover_197
#print axioms cover_200
#print axioms cover_201
#print axioms cover_204
#print axioms cover_205
#print axioms cover_331
#print axioms cover_332
#print axioms cover_4045
#print axioms cover_4046
#print axioms cover_4047
#print axioms cover_4048
#print axioms cover_4049
#print axioms cover_4050
#print axioms cover_4051
#print axioms cover_4052
#print axioms cover_4053
#print axioms cover_4054
#print axioms cover_4055
#print axioms cover_4056
#print axioms cover_4057
#print axioms cover_4058
#print axioms cover_4059
#print axioms cover_4060
#print axioms cover_4061
#print axioms cover_4062
#print axioms cover_4063
#print axioms cover_4064
#print axioms cover_4065
#print axioms cover_4066
#print axioms cover_4067
#print axioms cover_4068
#print axioms cover_4069
#print axioms cover_4070
#print axioms cover_4071
#print axioms cover_4072
#print axioms cover_4073
#print axioms cover_4074
#print axioms cover_4075
#print axioms cover_4076
#print axioms cover_4077
#print axioms cover_4078
#print axioms cover_4079
#print axioms cover_4080
#print axioms cover_4081
#print axioms cover_4082
#print axioms cover_4083
#print axioms cover_4084
#print axioms cover_4085
#print axioms cover_4086
#print axioms cover_4087
#print axioms cover_4088
#print axioms cover_4089
#print axioms cover_4090
#print axioms cover_4091
#print axioms cover_4092
#print axioms cover_4093
#print axioms cover_4094
#print axioms cover_4095
#print axioms cover_4096
#print axioms cover_4097
#print axioms cover_4098
#print axioms cover_4099
#print axioms cover_4100
#print axioms cover_4101
#print axioms cover_4102
#print axioms cover_4103
#print axioms cover_4104
#print axioms cover_4105
#print axioms cover_4106
#print axioms cover_4107
#print axioms cover_4108
#print axioms cover_4109
#print axioms cover_4110
#print axioms cover_4111
#print axioms cover_4112
#print axioms cover_4113
#print axioms cover_4114
#print axioms cover_4115
#print axioms cover_4116
#print axioms cover_4117
#print axioms cover_4118
#print axioms cover_4119
#print axioms cover_4120
#print axioms cover_4121
#print axioms cover_4122
#print axioms cover_4123
#print axioms cover_4124
#print axioms cover_4125
#print axioms cover_4126
#print axioms cover_4127
#print axioms cover_4128
#print axioms cover_4129
#print axioms cover_4130
#print axioms cover_4131
#print axioms cover_4132
#print axioms cover_4133
#print axioms cover_4134
#print axioms cover_4135
#print axioms cover_4136
#print axioms cover_4137
#print axioms cover_4138
#print axioms cover_4139
#print axioms cover_4140
#print axioms cover_4141
#print axioms cover_4142
#print axioms cover_4143
#print axioms cover_4144
#print axioms cover_4145
#print axioms cover_4146
#print axioms memo_plain_cover
#print axioms memo_terminal_cover_all
#print axioms saved_query2475_memoized_coverage

end Q7MemoizedFilteredQuery2475
end UniformCapLeftTailDynamics
