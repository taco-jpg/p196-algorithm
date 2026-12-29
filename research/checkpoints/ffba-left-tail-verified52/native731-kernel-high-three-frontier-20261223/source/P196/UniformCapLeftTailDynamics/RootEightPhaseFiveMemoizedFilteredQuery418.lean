import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells03
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original saved q5 query418 coverage.
All original edges, duplicate paths and endpoint coordinates are retained.
Both original image-carry roots are retained literally.
The finite Boolean cover is a new Lean obligation, not an executed diagnostic.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q5MemoizedFilteredQuery418

def savedTarget : List Nat := [8,13,12,16,8,9,7,11,13,8]
def savedOutputs : List EndpointRow := [([3,7,13,9,8,10,7,12,8,9],1,0)]

private def rows_8 : List EndpointRow := [([],0,0)]

private theorem cover_8 :
    PlainNodeCoverage [] [] 1 1 0 0 9 rows_8 :=
  plain_node_nil [] 1 1 0 0 9 rows_8 List.mem_cons_self

private def rows_9 : List EndpointRow := [([],1,0)]

private theorem cover_9 :
    PlainNodeCoverage [] [] 0 1 1 0 9 rows_9 :=
  plain_node_nil [] 0 1 1 0 9 rows_9 List.mem_cons_self

private def rows_10 : List EndpointRow := [([],1,0)]

private theorem cover_10 :
    PlainNodeCoverage [] [] 1 1 1 0 9 rows_10 :=
  plain_node_nil [] 1 1 1 0 9 rows_10 List.mem_cons_self

private def rows_6040 : List EndpointRow := []

private theorem cover_6040 :
    PlainNodeCoverage [8] [] 0 0 1 0 9 rows_6040 := by
  apply prefix_cons_cover_of_edges 8 [] [] 0 0 1 0 9
    [] (fun row => row∈rows_6040) Q7Query2475Cells02.cell_146
  intro edge hEdge
  cases hEdge

private def rows_6042 : List EndpointRow := (rows_9.map (prependEndpoint 4))

private theorem cover_6042 :
    PlainNodeCoverage [8] [] 0 1 0 0 8 rows_6042 := by
  apply prefix_cons_cover_of_edges 8 [] [] 0 1 0 0 8
    [(4,1,0)] (fun row => row∈rows_6042) Q7Query2475Cells02.cell_147
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_6042
    intro row hRow
    have hMember : row∈rows_9 := cover_9 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_6043 : List EndpointRow := []

private theorem cover_6043 :
    PlainNodeCoverage [8] [] 0 1 0 1 9 rows_6043 := by
  apply prefix_cons_cover_of_edges 8 [] [] 0 1 0 1 9
    [] (fun row => row∈rows_6043) Q7Query2475Cells02.cell_148
  intro edge hEdge
  cases hEdge

private def rows_6048 : List EndpointRow := []

private theorem cover_6048 :
    PlainNodeCoverage [8] [] 0 0 0 0 9 rows_6048 := by
  apply prefix_cons_cover_of_edges 8 [] [] 0 0 0 0 9
    [] (fun row => row∈rows_6048) Q7Query2475Cells02.cell_149
  intro edge hEdge
  cases hEdge

private def rows_6049 : List EndpointRow := []

private theorem cover_6049 :
    PlainNodeCoverage [8] [] 1 0 0 0 9 rows_6049 := by
  apply prefix_cons_cover_of_edges 8 [] [] 1 0 0 0 9
    [] (fun row => row∈rows_6049) Q7Query2475Cells02.cell_150
  intro edge hEdge
  cases hEdge

private def rows_6051 : List EndpointRow := (rows_9.map (prependEndpoint 9)) ++ (rows_10.map (prependEndpoint 14))

private theorem cover_6051 :
    PlainNodeCoverage [8] [] 0 1 1 0 8 rows_6051 := by
  apply prefix_cons_cover_of_edges 8 [] [] 0 1 1 0 8
    [(9,1,0),(14,1,0)] (fun row => row∈rows_6051) Q7Query2475Cells02.cell_151
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_6051
    intro row hRow
    have hMember : row∈rows_9 := cover_9 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_6051
    intro row hRow
    have hMember : row∈rows_10 := cover_10 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6052 : List EndpointRow := []

private theorem cover_6052 :
    PlainNodeCoverage [8] [] 0 1 1 1 9 rows_6052 := by
  apply prefix_cons_cover_of_edges 8 [] [] 0 1 1 1 9
    [] (fun row => row∈rows_6052) Q7Query2475Cells03.cell_152
  intro edge hEdge
  cases hEdge

private def rows_6056 : List EndpointRow := (rows_8.map (prependEndpoint 14))

private theorem cover_6056 :
    PlainNodeCoverage [8] [] 1 1 1 0 8 rows_6056 := by
  apply prefix_cons_cover_of_edges 8 [] [] 1 1 1 0 8
    [(14,0,0)] (fun row => row∈rows_6056) Q7Query2475Cells03.cell_153
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_6056
    intro row hRow
    have hMember : row∈rows_8 := cover_8 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_6057 : List EndpointRow := []

private theorem cover_6057 :
    PlainNodeCoverage [8] [] 1 1 1 1 9 rows_6057 := by
  apply prefix_cons_cover_of_edges 8 [] [] 1 1 1 1 9
    [] (fun row => row∈rows_6057) Q7Query2475Cells03.cell_154
  intro edge hEdge
  cases hEdge

private def rows_6983 : List EndpointRow := []

private theorem cover_6983 :
    PlainNodeCoverage [8] [] 1 0 1 0 9 rows_6983 := by
  apply prefix_cons_cover_of_edges 8 [] [] 1 0 1 0 9
    [] (fun row => row∈rows_6983) Q7Query2475Cells03.cell_155
  intro edge hEdge
  cases hEdge

private def rows_8227 : List EndpointRow := []

private theorem cover_8227 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 0 0 0 6 rows_8227 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 0 0 0 6
    [] (fun row => row∈rows_8227) Q7Query2475Cells02.cell_090
  intro edge hEdge
  cases hEdge

private def rows_8228 : List EndpointRow := []

private theorem cover_8228 :
    PlainNodeCoverage [8,9,7,11,13,8] [] 0 0 1 1 0 rows_8228 := by
  apply prefix_cons_cover_of_edges 8 [9,7,11,13,8] [] 0 0 1 1 0
    [] (fun row => row∈rows_8228) Q7Query2475Cells02.cell_091
  intro edge hEdge
  cases hEdge

private def rows_8229 : List EndpointRow := (rows_8228.map (prependEndpoint 4))

private theorem cover_8229 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 0 0 1 7 rows_8229 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 0 0 1 7
    [(4,1,1)] (fun row => row∈rows_8229) Q7Query2475Cells02.cell_092
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,7,11,13,8] [] 0 0 1 1 0 →
          prependEndpoint 4 row∈rows_8229
    intro row hRow
    have hMember : row∈rows_8228 := cover_8228 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_8230 : List EndpointRow := (rows_8227.map (prependEndpoint 3)) ++ (rows_8229.map (prependEndpoint 3))

private theorem cover_8230 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 0 0 0 0 6 rows_8230 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_8230) Q7Query2174Cells03.cell_180
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_8230
    intro row hRow
    have hMember : row∈rows_8227 := cover_8227 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_8230
    intro row hRow
    have hMember : row∈rows_8229 := cover_8229 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8231 : List EndpointRow := []

private theorem cover_8231 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 1 1 0 5 rows_8231 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 1 1 0 5
    [] (fun row => row∈rows_8231) Q7Query2475Cells02.cell_093
  intro edge hEdge
  cases hEdge

private def rows_8232 : List EndpointRow := []

private theorem cover_8232 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 1 1 1 6 rows_8232 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 1 1 1 6
    [] (fun row => row∈rows_8232) Q7Query2475Cells02.cell_094
  intro edge hEdge
  cases hEdge

private def rows_8233 : List EndpointRow := (rows_8231.map (prependEndpoint 7)) ++ (rows_8232.map (prependEndpoint 7))

private theorem cover_8233 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 0 0 0 1 7 rows_8233 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_8233) Q7Query2174Cells03.cell_195
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_8233
    intro row hRow
    have hMember : row∈rows_8231 := cover_8231 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_8233
    intro row hRow
    have hMember : row∈rows_8232 := cover_8232 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8234 : List EndpointRow := (rows_8230.map (prependEndpoint 3)) ++ (rows_8233.map (prependEndpoint 3))

private theorem cover_8234 :
    PlainNodeCoverage [13,12,16,8,9,7,11,13,8] [] 0 0 0 0 7 rows_8234 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,7,11,13,8] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun row => row∈rows_8234) Q7Query2174Cells03.cell_196
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_8234
    intro row hRow
    have hMember : row∈rows_8230 := cover_8230 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_8234
    intro row hRow
    have hMember : row∈rows_8233 := cover_8233 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8235 : List EndpointRow := []

private theorem cover_8235 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 0 0 0 6 rows_8235 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 0 0 0 6
    [] (fun row => row∈rows_8235) Q7Query2475Cells02.cell_095
  intro edge hEdge
  cases hEdge

private def rows_8236 : List EndpointRow := (rows_6048.map (prependEndpoint 4)) ++ (rows_6049.map (prependEndpoint 9))

private theorem cover_8236 :
    PlainNodeCoverage [13,8] [] 1 0 0 0 4 rows_8236 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 0 0 0 4
    [(4,0,0),(9,0,0)] (fun row => row∈rows_8236) Q7Query2475Cells03.cell_156
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 0 0 0 9 →
          prependEndpoint 4 row∈rows_8236
    intro row hRow
    have hMember : row∈rows_6048 := cover_6048 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 1 0 0 0 9 →
          prependEndpoint 9 row∈rows_8236
    intro row hRow
    have hMember : row∈rows_6049 := cover_6049 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8237 : List EndpointRow := (rows_6051.map (prependEndpoint 8)) ++ (rows_6052.map (prependEndpoint 8))

private theorem cover_8237 :
    PlainNodeCoverage [13,8] [] 1 0 0 1 5 rows_8237 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 0 0 1 5
    [(8,1,0),(8,1,1)] (fun row => row∈rows_8237) Q7Query2475Cells03.cell_157
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_8237
    intro row hRow
    have hMember : row∈rows_6051 := cover_6051 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_8237
    intro row hRow
    have hMember : row∈rows_6052 := cover_6052 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8238 : List EndpointRow := (rows_8236.map (prependEndpoint 12)) ++ (rows_8237.map (prependEndpoint 12))

private theorem cover_8238 :
    PlainNodeCoverage [11,13,8] [] 0 0 1 0 7 rows_8238 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 0 1 0 7
    [(12,0,0),(12,0,1)] (fun row => row∈rows_8238) Q7Query2174Cells03.cell_167
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_8238
    intro row hRow
    have hMember : row∈rows_8236 := cover_8236 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_8238
    intro row hRow
    have hMember : row∈rows_8237 := cover_8237 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8239 : List EndpointRow := []

private theorem cover_8239 :
    PlainNodeCoverage [13,8] [] 1 1 1 0 3 rows_8239 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 1 1 0 3
    [] (fun row => row∈rows_8239) Q7Query2475Cells03.cell_158
  intro edge hEdge
  cases hEdge

private def rows_8240 : List EndpointRow := (rows_6056.map (prependEndpoint 18)) ++ (rows_6057.map (prependEndpoint 18))

private theorem cover_8240 :
    PlainNodeCoverage [13,8] [] 1 1 1 1 4 rows_8240 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 1 1 1 4
    [(18,1,0),(18,1,1)] (fun row => row∈rows_8240) Q7Query2475Cells03.cell_159
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_8240
    intro row hRow
    have hMember : row∈rows_6056 := cover_6056 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_8240
    intro row hRow
    have hMember : row∈rows_6057 := cover_6057 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8241 : List EndpointRow := (rows_8239.map (prependEndpoint 16)) ++ (rows_8240.map (prependEndpoint 16))

private theorem cover_8241 :
    PlainNodeCoverage [11,13,8] [] 0 0 1 1 8 rows_8241 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 0 1 1 8
    [(16,1,0),(16,1,1)] (fun row => row∈rows_8241) Q7Query2174Cells03.cell_170
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_8241
    intro row hRow
    have hMember : row∈rows_8239 := cover_8239 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_8241
    intro row hRow
    have hMember : row∈rows_8240 := cover_8240 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8242 : List EndpointRow := (rows_8238.map (prependEndpoint 3)) ++ (rows_8241.map (prependEndpoint 3))

private theorem cover_8242 :
    PlainNodeCoverage [7,11,13,8] [] 0 0 0 0 0 rows_8242 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 0 0 0 0 0
    [(3,1,0),(3,1,1)] (fun row => row∈rows_8242) Q7Query2475Cells03.cell_160
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_8242
    intro row hRow
    have hMember : row∈rows_8238 := cover_8238 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_8242
    intro row hRow
    have hMember : row∈rows_8241 := cover_8241 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8243 : List EndpointRow := (rows_6040.map (prependEndpoint 4))

private theorem cover_8243 :
    PlainNodeCoverage [13,8] [] 0 0 0 0 4 rows_8243 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 0 0 0 4
    [(4,1,0)] (fun row => row∈rows_8243) Q7Query2475Cells03.cell_161
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 0 1 0 9 →
          prependEndpoint 4 row∈rows_8243
    intro row hRow
    have hMember : row∈rows_6040 := cover_6040 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_8244 : List EndpointRow := (rows_6042.map (prependEndpoint 9)) ++ (rows_6043.map (prependEndpoint 9))

private theorem cover_8244 :
    PlainNodeCoverage [13,8] [] 0 0 0 1 5 rows_8244 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 0 0 1 5
    [(9,0,0),(9,0,1)] (fun row => row∈rows_8244) Q7Query2475Cells03.cell_162
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_8244
    intro row hRow
    have hMember : row∈rows_6042 := cover_6042 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_8244
    intro row hRow
    have hMember : row∈rows_6043 := cover_6043 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8245 : List EndpointRow := (rows_8243.map (prependEndpoint 2)) ++ (rows_8244.map (prependEndpoint 2))

private theorem cover_8245 :
    PlainNodeCoverage [11,13,8] [] 0 1 0 0 6 rows_8245 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 1 0 0 6
    [(2,0,0),(2,0,1)] (fun row => row∈rows_8245) Q7Query2174Cells03.cell_174
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_8245
    intro row hRow
    have hMember : row∈rows_8243 := cover_8243 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_8245
    intro row hRow
    have hMember : row∈rows_8244 := cover_8244 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8246 : List EndpointRow := []

private theorem cover_8246 :
    PlainNodeCoverage [13,8] [] 0 1 1 0 3 rows_8246 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 1 1 0 3
    [] (fun row => row∈rows_8246) Q7Query2475Cells03.cell_163
  intro edge hEdge
  cases hEdge

private def rows_8247 : List EndpointRow := []

private theorem cover_8247 :
    PlainNodeCoverage [13,8] [] 0 1 1 1 4 rows_8247 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 1 1 1 4
    [] (fun row => row∈rows_8247) Q7Query2475Cells03.cell_164
  intro edge hEdge
  cases hEdge

private def rows_8248 : List EndpointRow := (rows_8246.map (prependEndpoint 6)) ++ (rows_8247.map (prependEndpoint 6))

private theorem cover_8248 :
    PlainNodeCoverage [11,13,8] [] 0 1 0 1 7 rows_8248 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 1 0 1 7
    [(6,1,0),(6,1,1)] (fun row => row∈rows_8248) Q7Query2174Cells03.cell_177
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_8248
    intro row hRow
    have hMember : row∈rows_8246 := cover_8246 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_8248
    intro row hRow
    have hMember : row∈rows_8247 := cover_8247 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8249 : List EndpointRow := (rows_8245.map (prependEndpoint 8)) ++ (rows_8248.map (prependEndpoint 8))

private theorem cover_8249 :
    PlainNodeCoverage [7,11,13,8] [] 0 0 0 1 1 rows_8249 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 0 0 0 1 1
    [(8,0,0),(8,0,1)] (fun row => row∈rows_8249) Q7Query2475Cells03.cell_165
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_8249
    intro row hRow
    have hMember : row∈rows_8245 := cover_8245 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_8249
    intro row hRow
    have hMember : row∈rows_8248 := cover_8248 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8250 : List EndpointRow := (rows_8242.map (prependEndpoint 0)) ++ (rows_8249.map (prependEndpoint 0))

private theorem cover_8250 :
    PlainNodeCoverage [9,7,11,13,8] [] 0 1 0 0 8 rows_8250 := by
  apply prefix_cons_cover_of_edges 9 [7,11,13,8] [] 0 1 0 0 8
    [(0,0,0),(0,0,1)] (fun row => row∈rows_8250) Q7Query2475Cells02.cell_108
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_8250
    intro row hRow
    have hMember : row∈rows_8242 := cover_8242 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_8250
    intro row hRow
    have hMember : row∈rows_8249 := cover_8249 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8251 : List EndpointRow := (rows_6040.map (prependEndpoint 9)) ++ (rows_6983.map (prependEndpoint 14))

private theorem cover_8251 :
    PlainNodeCoverage [13,8] [] 0 0 1 0 4 rows_8251 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 0 1 0 4
    [(9,1,0),(14,1,0)] (fun row => row∈rows_8251) Q7Query2475Cells03.cell_166
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 0 1 0 9 →
          prependEndpoint 9 row∈rows_8251
    intro row hRow
    have hMember : row∈rows_6040 := cover_6040 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 1 0 1 0 9 →
          prependEndpoint 14 row∈rows_8251
    intro row hRow
    have hMember : row∈rows_6983 := cover_6983 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8252 : List EndpointRow := []

private theorem cover_8252 :
    PlainNodeCoverage [13,8] [] 0 0 1 1 5 rows_8252 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 0 1 1 5
    [] (fun row => row∈rows_8252) Q7Query2475Cells03.cell_167
  intro edge hEdge
  cases hEdge

private def rows_8253 : List EndpointRow := (rows_8251.map (prependEndpoint 1)) ++ (rows_8252.map (prependEndpoint 1))

private theorem cover_8253 :
    PlainNodeCoverage [11,13,8] [] 1 1 0 0 6 rows_8253 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 1 1 0 0 6
    [(1,1,0),(1,1,1)] (fun row => row∈rows_8253) Q7Query2174Cells03.cell_155
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_8253
    intro row hRow
    have hMember : row∈rows_8251 := cover_8251 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_8253
    intro row hRow
    have hMember : row∈rows_8252 := cover_8252 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8254 : List EndpointRow := []

private theorem cover_8254 :
    PlainNodeCoverage [13,8] [] 0 1 0 0 3 rows_8254 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 1 0 0 3
    [] (fun row => row∈rows_8254) Q7Query2475Cells03.cell_168
  intro edge hEdge
  cases hEdge

private def rows_8255 : List EndpointRow := (rows_6042.map (prependEndpoint 9)) ++ (rows_6043.map (prependEndpoint 9))

private theorem cover_8255 :
    PlainNodeCoverage [13,8] [] 0 1 0 1 4 rows_8255 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 0 1 0 1 4
    [(9,0,0),(9,0,1)] (fun row => row∈rows_8255) Q7Query2475Cells03.cell_169
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_8255
    intro row hRow
    have hMember : row∈rows_6042 := cover_6042 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_8255
    intro row hRow
    have hMember : row∈rows_6043 := cover_6043 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8256 : List EndpointRow := (rows_8254.map (prependEndpoint 6)) ++ (rows_8255.map (prependEndpoint 6))

private theorem cover_8256 :
    PlainNodeCoverage [11,13,8] [] 1 1 0 1 7 rows_8256 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 1 1 0 1 7
    [(6,0,0),(6,0,1)] (fun row => row∈rows_8256) Q7Query2174Cells03.cell_162
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_8256
    intro row hRow
    have hMember : row∈rows_8254 := cover_8254 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_8256
    intro row hRow
    have hMember : row∈rows_8255 := cover_8255 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8257 : List EndpointRow := (rows_8253.map (prependEndpoint 18)) ++ (rows_8256.map (prependEndpoint 18))

private theorem cover_8257 :
    PlainNodeCoverage [7,11,13,8] [] 0 1 1 1 0 rows_8257 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 0 1 1 1 0
    [(18,0,0),(18,0,1)] (fun row => row∈rows_8257) Q7Query2475Cells03.cell_170
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_8257
    intro row hRow
    have hMember : row∈rows_8253 := cover_8253 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_8257
    intro row hRow
    have hMember : row∈rows_8256 := cover_8256 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8258 : List EndpointRow := (rows_8257.map (prependEndpoint 4))

private theorem cover_8258 :
    PlainNodeCoverage [9,7,11,13,8] [] 0 1 0 1 9 rows_8258 := by
  apply prefix_cons_cover_of_edges 9 [7,11,13,8] [] 0 1 0 1 9
    [(4,1,1)] (fun row => row∈rows_8258) Q7Query2475Cells02.cell_115
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 0 1 1 1 0 →
          prependEndpoint 4 row∈rows_8258
    intro row hRow
    have hMember : row∈rows_8257 := cover_8257 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_8259 : List EndpointRow := (rows_8250.map (prependEndpoint 9)) ++ (rows_8258.map (prependEndpoint 9))

private theorem cover_8259 :
    PlainNodeCoverage [8,9,7,11,13,8] [] 0 0 0 1 0 rows_8259 := by
  apply prefix_cons_cover_of_edges 8 [9,7,11,13,8] [] 0 0 0 1 0
    [(9,0,0),(9,0,1)] (fun row => row∈rows_8259) Q7Query2475Cells02.cell_116
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,7,11,13,8] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_8259
    intro row hRow
    have hMember : row∈rows_8250 := cover_8250 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,7,11,13,8] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_8259
    intro row hRow
    have hMember : row∈rows_8258 := cover_8258 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8260 : List EndpointRow := (rows_8243.map (prependEndpoint 2)) ++ (rows_8244.map (prependEndpoint 2))

private theorem cover_8260 :
    PlainNodeCoverage [11,13,8] [] 0 0 0 0 7 rows_8260 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 0 0 0 7
    [(2,0,0),(2,0,1)] (fun row => row∈rows_8260) Q7Query2174Cells03.cell_188
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_8260
    intro row hRow
    have hMember : row∈rows_8243 := cover_8243 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_8260
    intro row hRow
    have hMember : row∈rows_8244 := cover_8244 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8261 : List EndpointRow := (rows_8246.map (prependEndpoint 6)) ++ (rows_8247.map (prependEndpoint 6))

private theorem cover_8261 :
    PlainNodeCoverage [11,13,8] [] 0 0 0 1 8 rows_8261 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 0 0 1 8
    [(6,1,0),(6,1,1)] (fun row => row∈rows_8261) Q7Query2174Cells03.cell_189
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_8261
    intro row hRow
    have hMember : row∈rows_8246 := cover_8246 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_8261
    intro row hRow
    have hMember : row∈rows_8247 := cover_8247 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8262 : List EndpointRow := (rows_8260.map (prependEndpoint 3)) ++ (rows_8261.map (prependEndpoint 3))

private theorem cover_8262 :
    PlainNodeCoverage [7,11,13,8] [] 1 0 0 0 0 rows_8262 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 1 0 0 0 0
    [(3,0,0),(3,0,1)] (fun row => row∈rows_8262) Q7Query2475Cells03.cell_171
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_8262
    intro row hRow
    have hMember : row∈rows_8260 := cover_8260 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_8262
    intro row hRow
    have hMember : row∈rows_8261 := cover_8261 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8263 : List EndpointRow := (rows_8236.map (prependEndpoint 12)) ++ (rows_8237.map (prependEndpoint 12))

private theorem cover_8263 :
    PlainNodeCoverage [11,13,8] [] 0 1 1 0 6 rows_8263 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 1 1 0 6
    [(12,0,0),(12,0,1)] (fun row => row∈rows_8263) Q7Query2174Cells03.cell_191
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_8263
    intro row hRow
    have hMember : row∈rows_8236 := cover_8236 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_8263
    intro row hRow
    have hMember : row∈rows_8237 := cover_8237 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8264 : List EndpointRow := (rows_8239.map (prependEndpoint 16)) ++ (rows_8240.map (prependEndpoint 16))

private theorem cover_8264 :
    PlainNodeCoverage [11,13,8] [] 0 1 1 1 7 rows_8264 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 0 1 1 1 7
    [(16,1,0),(16,1,1)] (fun row => row∈rows_8264) Q7Query2174Cells03.cell_192
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_8264
    intro row hRow
    have hMember : row∈rows_8239 := cover_8239 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_8264
    intro row hRow
    have hMember : row∈rows_8240 := cover_8240 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8265 : List EndpointRow := (rows_8263.map (prependEndpoint 7)) ++ (rows_8264.map (prependEndpoint 7))

private theorem cover_8265 :
    PlainNodeCoverage [7,11,13,8] [] 1 0 0 1 1 rows_8265 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 1 0 0 1 1
    [(7,1,0),(7,1,1)] (fun row => row∈rows_8265) Q7Query2475Cells03.cell_172
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_8265
    intro row hRow
    have hMember : row∈rows_8263 := cover_8263 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_8265
    intro row hRow
    have hMember : row∈rows_8264 := cover_8264 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8266 : List EndpointRow := (rows_8262.map (prependEndpoint 10)) ++ (rows_8265.map (prependEndpoint 10))

private theorem cover_8266 :
    PlainNodeCoverage [9,7,11,13,8] [] 0 1 1 0 8 rows_8266 := by
  apply prefix_cons_cover_of_edges 9 [7,11,13,8] [] 0 1 1 0 8
    [(10,0,0),(10,0,1)] (fun row => row∈rows_8266) Q7Query2475Cells02.cell_121
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_8266
    intro row hRow
    have hMember : row∈rows_8262 := cover_8262 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_8266
    intro row hRow
    have hMember : row∈rows_8265 := cover_8265 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8267 : List EndpointRow := (rows_6049.map (prependEndpoint 14))

private theorem cover_8267 :
    PlainNodeCoverage [13,8] [] 1 0 1 0 4 rows_8267 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 0 1 0 4
    [(14,0,0)] (fun row => row∈rows_8267) Q7Query2475Cells03.cell_173
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 1 0 0 0 9 →
          prependEndpoint 14 row∈rows_8267
    intro row hRow
    have hMember : row∈rows_6049 := cover_6049 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_8268 : List EndpointRow := (rows_6056.map (prependEndpoint 18)) ++ (rows_6057.map (prependEndpoint 18))

private theorem cover_8268 :
    PlainNodeCoverage [13,8] [] 1 0 1 1 5 rows_8268 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 0 1 1 5
    [(18,1,0),(18,1,1)] (fun row => row∈rows_8268) Q7Query2475Cells03.cell_174
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_8268
    intro row hRow
    have hMember : row∈rows_6056 := cover_6056 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_8268
    intro row hRow
    have hMember : row∈rows_6057 := cover_6057 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8269 : List EndpointRow := (rows_8267.map (prependEndpoint 11)) ++ (rows_8268.map (prependEndpoint 11))

private theorem cover_8269 :
    PlainNodeCoverage [11,13,8] [] 1 1 1 0 6 rows_8269 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 1 1 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_8269) Q7Query2174Cells03.cell_184
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_8269
    intro row hRow
    have hMember : row∈rows_8267 := cover_8267 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_8269
    intro row hRow
    have hMember : row∈rows_8268 := cover_8268 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8270 : List EndpointRow := []

private theorem cover_8270 :
    PlainNodeCoverage [13,8] [] 1 1 0 0 3 rows_8270 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 1 0 0 3
    [] (fun row => row∈rows_8270) Q7Query2475Cells03.cell_175
  intro edge hEdge
  cases hEdge

private def rows_8271 : List EndpointRow := (rows_6051.map (prependEndpoint 8)) ++ (rows_6052.map (prependEndpoint 8))

private theorem cover_8271 :
    PlainNodeCoverage [13,8] [] 1 1 0 1 4 rows_8271 := by
  apply prefix_cons_cover_of_edges 13 [8] [] 1 1 0 1 4
    [(8,1,0),(8,1,1)] (fun row => row∈rows_8271) Q7Query2475Cells03.cell_176
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_8271
    intro row hRow
    have hMember : row∈rows_6051 := cover_6051 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_8271
    intro row hRow
    have hMember : row∈rows_6052 := cover_6052 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8272 : List EndpointRow := (rows_8270.map (prependEndpoint 16)) ++ (rows_8271.map (prependEndpoint 16))

private theorem cover_8272 :
    PlainNodeCoverage [11,13,8] [] 1 1 1 1 7 rows_8272 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 1 1 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_8272) Q7Query2174Cells03.cell_185
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_8272
    intro row hRow
    have hMember : row∈rows_8270 := cover_8270 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_8272
    intro row hRow
    have hMember : row∈rows_8271 := cover_8271 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8273 : List EndpointRow := (rows_8269.map (prependEndpoint 17)) ++ (rows_8272.map (prependEndpoint 17))

private theorem cover_8273 :
    PlainNodeCoverage [7,11,13,8] [] 1 1 1 1 0 rows_8273 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 1 1 1 1 0
    [(17,1,0),(17,1,1)] (fun row => row∈rows_8273) Q7Query2475Cells03.cell_177
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_8273
    intro row hRow
    have hMember : row∈rows_8269 := cover_8269 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_8273
    intro row hRow
    have hMember : row∈rows_8272 := cover_8272 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8274 : List EndpointRow := (rows_8257.map (prependEndpoint 9)) ++ (rows_8273.map (prependEndpoint 14))

private theorem cover_8274 :
    PlainNodeCoverage [9,7,11,13,8] [] 0 1 1 1 9 rows_8274 := by
  apply prefix_cons_cover_of_edges 9 [7,11,13,8] [] 0 1 1 1 9
    [(9,1,1),(14,1,1)] (fun row => row∈rows_8274) Q7Query2475Cells02.cell_128
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 0 1 1 1 0 →
          prependEndpoint 9 row∈rows_8274
    intro row hRow
    have hMember : row∈rows_8257 := cover_8257 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 1 1 1 1 0 →
          prependEndpoint 14 row∈rows_8274
    intro row hRow
    have hMember : row∈rows_8273 := cover_8273 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8275 : List EndpointRow := (rows_8266.map (prependEndpoint 8)) ++ (rows_8274.map (prependEndpoint 8))

private theorem cover_8275 :
    PlainNodeCoverage [8,9,7,11,13,8] [] 1 0 0 1 0 rows_8275 := by
  apply prefix_cons_cover_of_edges 8 [9,7,11,13,8] [] 1 0 0 1 0
    [(8,1,0),(8,1,1)] (fun row => row∈rows_8275) Q7Query2475Cells02.cell_129
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,7,11,13,8] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_8275
    intro row hRow
    have hMember : row∈rows_8266 := cover_8266 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,7,11,13,8] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_8275
    intro row hRow
    have hMember : row∈rows_8274 := cover_8274 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8276 : List EndpointRow := (rows_8259.map (prependEndpoint 4)) ++ (rows_8275.map (prependEndpoint 9))

private theorem cover_8276 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 0 0 1 7 rows_8276 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 0 0 1 7
    [(4,0,1),(9,0,1)] (fun row => row∈rows_8276) Q7Query2475Cells02.cell_130
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,7,11,13,8] [] 0 0 0 1 0 →
          prependEndpoint 4 row∈rows_8276
    intro row hRow
    have hMember : row∈rows_8259 := cover_8259 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,7,11,13,8] [] 1 0 0 1 0 →
          prependEndpoint 9 row∈rows_8276
    intro row hRow
    have hMember : row∈rows_8275 := cover_8275 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8277 : List EndpointRow := (rows_8235.map (prependEndpoint 13)) ++ (rows_8276.map (prependEndpoint 13))

private theorem cover_8277 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 0 1 1 0 5 rows_8277 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_8277) Q7Query2174Cells03.cell_203
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_8277
    intro row hRow
    have hMember : row∈rows_8235 := cover_8235 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_8277
    intro row hRow
    have hMember : row∈rows_8276 := cover_8276 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8278 : List EndpointRow := []

private theorem cover_8278 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 1 1 0 5 rows_8278 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 1 1 0 5
    [] (fun row => row∈rows_8278) Q7Query2475Cells02.cell_131
  intro edge hEdge
  cases hEdge

private def rows_8279 : List EndpointRow := []

private theorem cover_8279 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 1 1 1 6 rows_8279 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 1 1 1 6
    [] (fun row => row∈rows_8279) Q7Query2475Cells02.cell_132
  intro edge hEdge
  cases hEdge

private def rows_8280 : List EndpointRow := (rows_8278.map (prependEndpoint 17)) ++ (rows_8279.map (prependEndpoint 17))

private theorem cover_8280 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 0 1 1 1 6 rows_8280 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_8280) Q7Query2174Cells03.cell_210
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_8280
    intro row hRow
    have hMember : row∈rows_8278 := cover_8278 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_8280
    intro row hRow
    have hMember : row∈rows_8279 := cover_8279 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8281 : List EndpointRow := (rows_8277.map (prependEndpoint 7)) ++ (rows_8280.map (prependEndpoint 7))

private theorem cover_8281 :
    PlainNodeCoverage [13,12,16,8,9,7,11,13,8] [] 0 0 0 1 8 rows_8281 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,7,11,13,8] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun row => row∈rows_8281) Q7Query2174Cells03.cell_211
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_8281
    intro row hRow
    have hMember : row∈rows_8277 := cover_8277 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_8281
    intro row hRow
    have hMember : row∈rows_8280 := cover_8280 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8282 : List EndpointRow := (rows_8234.map (prependEndpoint 3)) ++ (rows_8281.map (prependEndpoint 3))

private theorem cover_8282 :
    PlainNodeCoverage [8,13,12,16,8,9,7,11,13,8] [] 1 0 0 0 1 rows_8282 := by
  apply prefix_cons_cover_of_edges 8 [13,12,16,8,9,7,11,13,8] [] 1 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈rows_8282) Q7Query2174Cells03.cell_212
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,7,11,13,8] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_8282
    intro row hRow
    have hMember : row∈rows_8234 := cover_8234 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,7,11,13,8] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_8282
    intro row hRow
    have hMember : row∈rows_8281 := cover_8281 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8283 : List EndpointRow := []

private theorem cover_8283 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 0 1 0 6 rows_8283 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 0 1 0 6
    [] (fun row => row∈rows_8283) Q7Query2475Cells02.cell_133
  intro edge hEdge
  cases hEdge

private def rows_8284 : List EndpointRow := (rows_8251.map (prependEndpoint 1)) ++ (rows_8252.map (prependEndpoint 1))

private theorem cover_8284 :
    PlainNodeCoverage [11,13,8] [] 1 0 0 0 7 rows_8284 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 1 0 0 0 7
    [(1,1,0),(1,1,1)] (fun row => row∈rows_8284) Q7Query2174Cells03.cell_181
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_8284
    intro row hRow
    have hMember : row∈rows_8251 := cover_8251 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_8284
    intro row hRow
    have hMember : row∈rows_8252 := cover_8252 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8285 : List EndpointRow := (rows_8254.map (prependEndpoint 6)) ++ (rows_8255.map (prependEndpoint 6))

private theorem cover_8285 :
    PlainNodeCoverage [11,13,8] [] 1 0 0 1 8 rows_8285 := by
  apply prefix_cons_cover_of_edges 11 [13,8] [] 1 0 0 1 8
    [(6,0,0),(6,0,1)] (fun row => row∈rows_8285) Q7Query2174Cells03.cell_182
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_8285
    intro row hRow
    have hMember : row∈rows_8254 := cover_8254 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,8] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_8285
    intro row hRow
    have hMember : row∈rows_8255 := cover_8255 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8286 : List EndpointRow := (rows_8284.map (prependEndpoint 13)) ++ (rows_8285.map (prependEndpoint 13))

private theorem cover_8286 :
    PlainNodeCoverage [7,11,13,8] [] 1 0 1 0 0 rows_8286 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 1 0 1 0 0
    [(13,0,0),(13,0,1)] (fun row => row∈rows_8286) Q7Query2475Cells03.cell_178
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_8286
    intro row hRow
    have hMember : row∈rows_8284 := cover_8284 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_8286
    intro row hRow
    have hMember : row∈rows_8285 := cover_8285 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8287 : List EndpointRow := (rows_8269.map (prependEndpoint 17)) ++ (rows_8272.map (prependEndpoint 17))

private theorem cover_8287 :
    PlainNodeCoverage [7,11,13,8] [] 1 0 1 1 1 rows_8287 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 1 0 1 1 1
    [(17,1,0),(17,1,1)] (fun row => row∈rows_8287) Q7Query2475Cells03.cell_179
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_8287
    intro row hRow
    have hMember : row∈rows_8269 := cover_8269 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_8287
    intro row hRow
    have hMember : row∈rows_8272 := cover_8272 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8288 : List EndpointRow := (rows_8286.map (prependEndpoint 9)) ++ (rows_8287.map (prependEndpoint 9))

private theorem cover_8288 :
    PlainNodeCoverage [9,7,11,13,8] [] 1 1 1 0 8 rows_8288 := by
  apply prefix_cons_cover_of_edges 9 [7,11,13,8] [] 1 1 1 0 8
    [(9,1,0),(9,1,1)] (fun row => row∈rows_8288) Q7Query2475Cells02.cell_136
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_8288
    intro row hRow
    have hMember : row∈rows_8286 := cover_8286 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_8288
    intro row hRow
    have hMember : row∈rows_8287 := cover_8287 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8289 : List EndpointRow := (rows_8263.map (prependEndpoint 7)) ++ (rows_8264.map (prependEndpoint 7))

private theorem cover_8289 :
    PlainNodeCoverage [7,11,13,8] [] 1 1 0 1 0 rows_8289 := by
  apply prefix_cons_cover_of_edges 7 [11,13,8] [] 1 1 0 1 0
    [(7,1,0),(7,1,1)] (fun row => row∈rows_8289) Q7Query2475Cells03.cell_180
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_8289
    intro row hRow
    have hMember : row∈rows_8263 := cover_8263 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,13,8] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_8289
    intro row hRow
    have hMember : row∈rows_8264 := cover_8264 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8290 : List EndpointRow := (rows_8289.map (prependEndpoint 14))

private theorem cover_8290 :
    PlainNodeCoverage [9,7,11,13,8] [] 1 1 1 1 9 rows_8290 := by
  apply prefix_cons_cover_of_edges 9 [7,11,13,8] [] 1 1 1 1 9
    [(14,0,1)] (fun row => row∈rows_8290) Q7Query2475Cells02.cell_137
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,11,13,8] [] 1 1 0 1 0 →
          prependEndpoint 14 row∈rows_8290
    intro row hRow
    have hMember : row∈rows_8289 := cover_8289 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_8291 : List EndpointRow := (rows_8288.map (prependEndpoint 18)) ++ (rows_8290.map (prependEndpoint 18))

private theorem cover_8291 :
    PlainNodeCoverage [8,9,7,11,13,8] [] 1 0 1 1 0 rows_8291 := by
  apply prefix_cons_cover_of_edges 8 [9,7,11,13,8] [] 1 0 1 1 0
    [(18,1,0),(18,1,1)] (fun row => row∈rows_8291) Q7Query2475Cells02.cell_138
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,7,11,13,8] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_8291
    intro row hRow
    have hMember : row∈rows_8288 := cover_8288 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,7,11,13,8] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_8291
    intro row hRow
    have hMember : row∈rows_8290 := cover_8290 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8292 : List EndpointRow := (rows_8228.map (prependEndpoint 9)) ++ (rows_8291.map (prependEndpoint 14))

private theorem cover_8292 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 0 1 1 7 rows_8292 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 0 1 1 7
    [(9,1,1),(14,1,1)] (fun row => row∈rows_8292) Q7Query2475Cells02.cell_139
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,7,11,13,8] [] 0 0 1 1 0 →
          prependEndpoint 9 row∈rows_8292
    intro row hRow
    have hMember : row∈rows_8228 := cover_8228 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,7,11,13,8] [] 1 0 1 1 0 →
          prependEndpoint 14 row∈rows_8292
    intro row hRow
    have hMember : row∈rows_8291 := cover_8291 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8293 : List EndpointRow := (rows_8283.map (prependEndpoint 2)) ++ (rows_8292.map (prependEndpoint 2))

private theorem cover_8293 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 1 0 0 0 6 rows_8293 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_8293) Q7Query2174Cells03.cell_215
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_8293
    intro row hRow
    have hMember : row∈rows_8283 := cover_8283 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_8293
    intro row hRow
    have hMember : row∈rows_8292 := cover_8292 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8294 : List EndpointRow := []

private theorem cover_8294 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 1 0 0 5 rows_8294 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 1 0 0 5
    [] (fun row => row∈rows_8294) Q7Query2475Cells02.cell_140
  intro edge hEdge
  cases hEdge

private def rows_8295 : List EndpointRow := []

private theorem cover_8295 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 0 1 0 1 6 rows_8295 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 0 1 0 1 6
    [] (fun row => row∈rows_8295) Q7Query2475Cells02.cell_141
  intro edge hEdge
  cases hEdge

private def rows_8296 : List EndpointRow := (rows_8294.map (prependEndpoint 7)) ++ (rows_8295.map (prependEndpoint 7))

private theorem cover_8296 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 1 0 0 1 7 rows_8296 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_8296) Q7Query2174Cells03.cell_218
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_8296
    intro row hRow
    have hMember : row∈rows_8294 := cover_8294 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_8296
    intro row hRow
    have hMember : row∈rows_8295 := cover_8295 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8297 : List EndpointRow := (rows_8293.map (prependEndpoint 13)) ++ (rows_8296.map (prependEndpoint 13))

private theorem cover_8297 :
    PlainNodeCoverage [13,12,16,8,9,7,11,13,8] [] 0 1 1 0 6 rows_8297 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,7,11,13,8] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_8297) Q7Query2174Cells03.cell_219
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_8297
    intro row hRow
    have hMember : row∈rows_8293 := cover_8293 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_8297
    intro row hRow
    have hMember : row∈rows_8296 := cover_8296 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8298 : List EndpointRow := []

private theorem cover_8298 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 0 1 0 6 rows_8298 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 0 1 0 6
    [] (fun row => row∈rows_8298) Q7Query2475Cells02.cell_142
  intro edge hEdge
  cases hEdge

private def rows_8299 : List EndpointRow := (rows_8275.map (prependEndpoint 14))

private theorem cover_8299 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 0 1 1 7 rows_8299 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 0 1 1 7
    [(14,0,1)] (fun row => row∈rows_8299) Q7Query2475Cells02.cell_143
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,7,11,13,8] [] 1 0 0 1 0 →
          prependEndpoint 14 row∈rows_8299
    intro row hRow
    have hMember : row∈rows_8275 := cover_8275 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_8300 : List EndpointRow := (rows_8298.map (prependEndpoint 12)) ++ (rows_8299.map (prependEndpoint 12))

private theorem cover_8300 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 1 1 1 0 5 rows_8300 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_8300) Q7Query2174Cells03.cell_222
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_8300
    intro row hRow
    have hMember : row∈rows_8298 := cover_8298 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_8300
    intro row hRow
    have hMember : row∈rows_8299 := cover_8299 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8301 : List EndpointRow := []

private theorem cover_8301 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 1 0 0 5 rows_8301 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 1 0 0 5
    [] (fun row => row∈rows_8301) Q7Query2475Cells02.cell_144
  intro edge hEdge
  cases hEdge

private def rows_8302 : List EndpointRow := []

private theorem cover_8302 :
    PlainNodeCoverage [16,8,9,7,11,13,8] [] 1 1 0 1 6 rows_8302 := by
  apply prefix_cons_cover_of_edges 16 [8,9,7,11,13,8] [] 1 1 0 1 6
    [] (fun row => row∈rows_8302) Q7Query2475Cells02.cell_145
  intro edge hEdge
  cases hEdge

private def rows_8303 : List EndpointRow := (rows_8301.map (prependEndpoint 17)) ++ (rows_8302.map (prependEndpoint 17))

private theorem cover_8303 :
    PlainNodeCoverage [12,16,8,9,7,11,13,8] [] 1 1 1 1 6 rows_8303 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,7,11,13,8] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_8303) Q7Query2174Cells03.cell_225
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_8303
    intro row hRow
    have hMember : row∈rows_8301 := cover_8301 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,7,11,13,8] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_8303
    intro row hRow
    have hMember : row∈rows_8302 := cover_8302 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8304 : List EndpointRow := (rows_8300.map (prependEndpoint 17)) ++ (rows_8303.map (prependEndpoint 17))

private theorem cover_8304 :
    PlainNodeCoverage [13,12,16,8,9,7,11,13,8] [] 0 1 1 1 7 rows_8304 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,7,11,13,8] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_8304) Q7Query2174Cells03.cell_226
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_8304
    intro row hRow
    have hMember : row∈rows_8300 := cover_8300 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,7,11,13,8] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_8304
    intro row hRow
    have hMember : row∈rows_8303 := cover_8303 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8305 : List EndpointRow := (rows_8297.map (prependEndpoint 7)) ++ (rows_8304.map (prependEndpoint 7))

private theorem cover_8305 :
    PlainNodeCoverage [8,13,12,16,8,9,7,11,13,8] [] 1 0 0 1 2 rows_8305 := by
  apply prefix_cons_cover_of_edges 8 [13,12,16,8,9,7,11,13,8] [] 1 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈rows_8305) Q7Query2174Cells03.cell_227
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,7,11,13,8] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_8305
    intro row hRow
    have hMember : row∈rows_8297 := cover_8297 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,7,11,13,8] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_8305
    intro row hRow
    have hMember : row∈rows_8304 := cover_8304 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_8282++rows_8305

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈invWithPorts savedTarget [] 1 0 1 → row∈memoRows := by
  apply inv_with_ports_cover savedTarget [] 1 0 1 (fun row => row∈memoRows)
  · intro row hRow
    exact List.mem_append.mpr (Or.inl (cover_8282 row hRow))
  · intro row hRow
    exact List.mem_append.mpr (Or.inr (cover_8305 row hRow))

theorem memo_terminal_cover_all :
    memoRows.all (fun row => if terminal16ExactPrefixPossible row.1 1 row.2.1=true
      then decide (row∈savedOutputs) else true)=true := by
  decide

theorem saved_query418_memoized_coverage :
    FilteredEndpointCoverage [8,13,12,16,8,9,7,11,13,8] [] 1 0 1 1 savedOutputs := by
  intro row hRow hCheck
  have hFinite : row∈memoRows := memo_plain_cover row hRow
  have hDecision := (List.all_eq_true.mp memo_terminal_cover_all) row hFinite
  rw [if_pos hCheck] at hDecision
  exact of_decide_eq_true hDecision

#print axioms cover_8
#print axioms cover_9
#print axioms cover_10
#print axioms cover_6040
#print axioms cover_6042
#print axioms cover_6043
#print axioms cover_6048
#print axioms cover_6049
#print axioms cover_6051
#print axioms cover_6052
#print axioms cover_6056
#print axioms cover_6057
#print axioms cover_6983
#print axioms cover_8227
#print axioms cover_8228
#print axioms cover_8229
#print axioms cover_8230
#print axioms cover_8231
#print axioms cover_8232
#print axioms cover_8233
#print axioms cover_8234
#print axioms cover_8235
#print axioms cover_8236
#print axioms cover_8237
#print axioms cover_8238
#print axioms cover_8239
#print axioms cover_8240
#print axioms cover_8241
#print axioms cover_8242
#print axioms cover_8243
#print axioms cover_8244
#print axioms cover_8245
#print axioms cover_8246
#print axioms cover_8247
#print axioms cover_8248
#print axioms cover_8249
#print axioms cover_8250
#print axioms cover_8251
#print axioms cover_8252
#print axioms cover_8253
#print axioms cover_8254
#print axioms cover_8255
#print axioms cover_8256
#print axioms cover_8257
#print axioms cover_8258
#print axioms cover_8259
#print axioms cover_8260
#print axioms cover_8261
#print axioms cover_8262
#print axioms cover_8263
#print axioms cover_8264
#print axioms cover_8265
#print axioms cover_8266
#print axioms cover_8267
#print axioms cover_8268
#print axioms cover_8269
#print axioms cover_8270
#print axioms cover_8271
#print axioms cover_8272
#print axioms cover_8273
#print axioms cover_8274
#print axioms cover_8275
#print axioms cover_8276
#print axioms cover_8277
#print axioms cover_8278
#print axioms cover_8279
#print axioms cover_8280
#print axioms cover_8281
#print axioms cover_8282
#print axioms cover_8283
#print axioms cover_8284
#print axioms cover_8285
#print axioms cover_8286
#print axioms cover_8287
#print axioms cover_8288
#print axioms cover_8289
#print axioms cover_8290
#print axioms cover_8291
#print axioms cover_8292
#print axioms cover_8293
#print axioms cover_8294
#print axioms cover_8295
#print axioms cover_8296
#print axioms cover_8297
#print axioms cover_8298
#print axioms cover_8299
#print axioms cover_8300
#print axioms cover_8301
#print axioms cover_8302
#print axioms cover_8303
#print axioms cover_8304
#print axioms cover_8305
#print axioms memo_plain_cover
#print axioms memo_terminal_cover_all
#print axioms saved_query418_memoized_coverage

end Q5MemoizedFilteredQuery418
end UniformCapLeftTailDynamics
