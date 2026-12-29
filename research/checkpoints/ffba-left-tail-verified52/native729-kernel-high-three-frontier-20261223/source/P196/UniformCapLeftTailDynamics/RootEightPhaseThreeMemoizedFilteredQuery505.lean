import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFiltered1035Cells
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q3 query505 coverage from saved child records.
Both reflected-image root branches and all endpoint triples are retained.
No computational mask or row count is a proof premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open Q3MemoizedFiltered1035Cells
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q3MemoizedFilteredQuery505

def savedTarget : List Nat := [3,3,7,12,13,14,6,14,4,4]
def savedOutputs : List EndpointRow := []

private def rows_10417 : List EndpointRow := [([],1,0)]

private theorem cover_10417 :
    PlainNodeCoverage [] [] 0 1 1 0 3 rows_10417 :=
  plain_node_nil [] 0 1 1 0 3 rows_10417 List.mem_cons_self

private def rows_10418 : List EndpointRow := [([],1,1)]

private theorem cover_10418 :
    PlainNodeCoverage [] [] 0 1 1 1 4 rows_10418 :=
  plain_node_nil [] 0 1 1 1 4 rows_10418 List.mem_cons_self

private def rows_10420 : List EndpointRow := [([],0,0)]

private theorem cover_10420 :
    PlainNodeCoverage [] [] 0 1 0 0 3 rows_10420 :=
  plain_node_nil [] 0 1 0 0 3 rows_10420 List.mem_cons_self

private def rows_10421 : List EndpointRow := [([],0,1)]

private theorem cover_10421 :
    PlainNodeCoverage [] [] 0 1 0 1 4 rows_10421 :=
  plain_node_nil [] 0 1 0 1 4 rows_10421 List.mem_cons_self

private def rows_10434 : List EndpointRow := [([],0,0)]

private theorem cover_10434 :
    PlainNodeCoverage [] [] 1 1 0 0 3 rows_10434 :=
  plain_node_nil [] 1 1 0 0 3 rows_10434 List.mem_cons_self

private def rows_10435 : List EndpointRow := [([],0,1)]

private theorem cover_10435 :
    PlainNodeCoverage [] [] 1 1 0 1 4 rows_10435 :=
  plain_node_nil [] 1 1 0 1 4 rows_10435 List.mem_cons_self

private def rows_16309 : List EndpointRow := [([],0,0)]

private theorem cover_16309 :
    PlainNodeCoverage [] [] 0 0 0 0 4 rows_16309 :=
  plain_node_nil [] 0 0 0 0 4 rows_16309 List.mem_cons_self

private def rows_16310 : List EndpointRow := [([],0,1)]

private theorem cover_16310 :
    PlainNodeCoverage [] [] 0 0 0 1 5 rows_16310 :=
  plain_node_nil [] 0 0 0 1 5 rows_16310 List.mem_cons_self

private def rows_16311 : List EndpointRow := (rows_16309.map (prependEndpoint 2)) ++ (rows_16310.map (prependEndpoint 2))

private theorem cover_16311 :
    PlainNodeCoverage [4] [] 0 0 0 0 0 rows_16311 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 0 0
    [(2,0,0),(2,0,1)] (fun row => row∈rows_16311) cell_0
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_16311
    intro row hRow
    have hMember : row∈rows_16309 := cover_16309 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_16311
    intro row hRow
    have hMember : row∈rows_16310 := cover_16310 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16312 : List EndpointRow := (rows_10417.map (prependEndpoint 6)) ++ (rows_10418.map (prependEndpoint 6))

private theorem cover_16312 :
    PlainNodeCoverage [4] [] 0 0 0 1 1 rows_16312 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 1 1
    [(6,1,0),(6,1,1)] (fun row => row∈rows_16312) cell_1
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_16312
    intro row hRow
    have hMember : row∈rows_10417 := cover_10417 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_16312
    intro row hRow
    have hMember : row∈rows_10418 := cover_10418 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16336 : List EndpointRow := [([],1,0)]

private theorem cover_16336 :
    PlainNodeCoverage [] [] 1 0 1 0 4 rows_16336 :=
  plain_node_nil [] 1 0 1 0 4 rows_16336 List.mem_cons_self

private def rows_16337 : List EndpointRow := [([],1,1)]

private theorem cover_16337 :
    PlainNodeCoverage [] [] 1 0 1 1 5 rows_16337 :=
  plain_node_nil [] 1 0 1 1 5 rows_16337 List.mem_cons_self

private def rows_16338 : List EndpointRow := (rows_16336.map (prependEndpoint 11)) ++ (rows_16337.map (prependEndpoint 11))

private theorem cover_16338 :
    PlainNodeCoverage [4] [] 1 0 1 0 0 rows_16338 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 0 0
    [(11,1,0),(11,1,1)] (fun row => row∈rows_16338) cell_2
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_16338
    intro row hRow
    have hMember : row∈rows_16336 := cover_16336 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_16338
    intro row hRow
    have hMember : row∈rows_16337 := cover_16337 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16339 : List EndpointRow := (rows_10434.map (prependEndpoint 16)) ++ (rows_10435.map (prependEndpoint 16))

private theorem cover_16339 :
    PlainNodeCoverage [4] [] 1 0 1 1 1 rows_16339 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 1 1
    [(16,0,0),(16,0,1)] (fun row => row∈rows_16339) cell_3
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_16339
    intro row hRow
    have hMember : row∈rows_10434 := cover_10434 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_16339
    intro row hRow
    have hMember : row∈rows_10435 := cover_10435 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_17255 : List EndpointRow := [([],1,0)]

private theorem cover_17255 :
    PlainNodeCoverage [] [] 0 0 1 0 4 rows_17255 :=
  plain_node_nil [] 0 0 1 0 4 rows_17255 List.mem_cons_self

private def rows_17256 : List EndpointRow := [([],1,1)]

private theorem cover_17256 :
    PlainNodeCoverage [] [] 0 0 1 1 5 rows_17256 :=
  plain_node_nil [] 0 0 1 1 5 rows_17256 List.mem_cons_self

private def rows_17257 : List EndpointRow := (rows_17255.map (prependEndpoint 1)) ++ (rows_17256.map (prependEndpoint 1))

private theorem cover_17257 :
    PlainNodeCoverage [4] [] 1 0 0 0 0 rows_17257 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 0 0
    [(1,1,0),(1,1,1)] (fun row => row∈rows_17257) cell_4
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_17257
    intro row hRow
    have hMember : row∈rows_17255 := cover_17255 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_17257
    intro row hRow
    have hMember : row∈rows_17256 := cover_17256 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_17258 : List EndpointRow := (rows_10420.map (prependEndpoint 6)) ++ (rows_10421.map (prependEndpoint 6))

private theorem cover_17258 :
    PlainNodeCoverage [4] [] 1 0 0 1 1 rows_17258 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 1 1
    [(6,0,0),(6,0,1)] (fun row => row∈rows_17258) cell_5
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_17258
    intro row hRow
    have hMember : row∈rows_10420 := cover_10420 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_17258
    intro row hRow
    have hMember : row∈rows_10421 := cover_10421 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_18632 : List EndpointRow := (rows_16311.map (prependEndpoint 0)) ++ (rows_16312.map (prependEndpoint 0))

private theorem cover_18632 :
    PlainNodeCoverage [4,4] [] 0 0 0 0 4 rows_18632 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 0 0 0 0 4
    [(0,0,0),(0,0,1)] (fun row => row∈rows_18632) cell_6
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_18632
    intro row hRow
    have hMember : row∈rows_16311 := cover_16311 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_18632
    intro row hRow
    have hMember : row∈rows_16312 := cover_16312 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_18633 : List EndpointRow := []

private theorem cover_18633 :
    PlainNodeCoverage [4,4] [] 0 0 0 1 5 rows_18633 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 0 0 0 1 5
    [] (fun row => row∈rows_18633) cell_7
  intro edge hEdge
  cases hEdge

private def rows_18639 : List EndpointRow := []

private theorem cover_18639 :
    PlainNodeCoverage [4,4] [] 1 0 0 0 4 rows_18639 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 1 0 0 0 4
    [] (fun row => row∈rows_18639) cell_8
  intro edge hEdge
  cases hEdge

private def rows_18640 : List EndpointRow := []

private theorem cover_18640 :
    PlainNodeCoverage [4,4] [] 1 0 0 1 5 rows_18640 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 1 0 0 1 5
    [] (fun row => row∈rows_18640) cell_9
  intro edge hEdge
  cases hEdge

private def rows_18647 : List EndpointRow := (rows_17257.map (prependEndpoint 10)) ++ (rows_17258.map (prependEndpoint 10))

private theorem cover_18647 :
    PlainNodeCoverage [4,4] [] 0 0 1 0 4 rows_18647 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 0 0 1 0 4
    [(10,0,0),(10,0,1)] (fun row => row∈rows_18647) cell_10
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_18647
    intro row hRow
    have hMember : row∈rows_17257 := cover_17257 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_18647
    intro row hRow
    have hMember : row∈rows_17258 := cover_17258 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_18648 : List EndpointRow := []

private theorem cover_18648 :
    PlainNodeCoverage [4,4] [] 0 0 1 1 5 rows_18648 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 0 0 1 1 5
    [] (fun row => row∈rows_18648) cell_11
  intro edge hEdge
  cases hEdge

private def rows_18654 : List EndpointRow := (rows_16338.map (prependEndpoint 9)) ++ (rows_16339.map (prependEndpoint 9))

private theorem cover_18654 :
    PlainNodeCoverage [4,4] [] 1 0 1 0 4 rows_18654 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 1 0 1 0 4
    [(9,1,0),(9,1,1)] (fun row => row∈rows_18654) cell_12
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_18654
    intro row hRow
    have hMember : row∈rows_16338 := cover_16338 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_18654
    intro row hRow
    have hMember : row∈rows_16339 := cover_16339 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_18655 : List EndpointRow := []

private theorem cover_18655 :
    PlainNodeCoverage [4,4] [] 1 0 1 1 5 rows_18655 := by
  apply prefix_cons_cover_of_edges 4 [4] [] 1 0 1 1 5
    [] (fun row => row∈rows_18655) cell_13
  intro edge hEdge
  cases hEdge

private def rows_19248 : List EndpointRow := []

private theorem cover_19248 :
    PlainNodeCoverage [6,14,4,4] [] 0 0 1 0 7 rows_19248 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 0 1 0 7
    [] (fun row => row∈rows_19248) cell_14
  intro edge hEdge
  cases hEdge

private def rows_19249 : List EndpointRow := []

private theorem cover_19249 :
    PlainNodeCoverage [6,14,4,4] [] 0 0 1 1 8 rows_19249 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 0 1 1 8
    [] (fun row => row∈rows_19249) cell_15
  intro edge hEdge
  cases hEdge

private def rows_19250 : List EndpointRow := (rows_19248.map (prependEndpoint 3)) ++ (rows_19249.map (prependEndpoint 3))

private theorem cover_19250 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 0 0 0 7 rows_19250 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 0 0 0 7
    [(3,1,0),(3,1,1)] (fun row => row∈rows_19250) cell_16
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_19250
    intro row hRow
    have hMember : row∈rows_19248 := cover_19248 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_19250
    intro row hRow
    have hMember : row∈rows_19249 := cover_19249 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19251 : List EndpointRow := (rows_18639.map (prependEndpoint 12)) ++ (rows_18640.map (prependEndpoint 12))

private theorem cover_19251 :
    PlainNodeCoverage [14,4,4] [] 0 1 1 0 9 rows_19251 := by
  apply prefix_cons_cover_of_edges 14 [4,4] [] 0 1 1 0 9
    [(12,0,0),(12,0,1)] (fun row => row∈rows_19251) cell_17
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_19251
    intro row hRow
    have hMember : row∈rows_18639 := cover_18639 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_19251
    intro row hRow
    have hMember : row∈rows_18640 := cover_18640 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19252 : List EndpointRow := (rows_19251.map (prependEndpoint 4))

private theorem cover_19252 :
    PlainNodeCoverage [6,14,4,4] [] 0 1 0 0 6 rows_19252 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 1 0 0 6
    [(4,1,0)] (fun row => row∈rows_19252) cell_18
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,4,4] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_19252
    intro row hRow
    have hMember : row∈rows_19251 := cover_19251 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_19253 : List EndpointRow := []

private theorem cover_19253 :
    PlainNodeCoverage [6,14,4,4] [] 0 1 0 1 7 rows_19253 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 1 0 1 7
    [] (fun row => row∈rows_19253) cell_19
  intro edge hEdge
  cases hEdge

private def rows_19254 : List EndpointRow := (rows_19252.map (prependEndpoint 8)) ++ (rows_19253.map (prependEndpoint 8))

private theorem cover_19254 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 0 0 1 8 rows_19254 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 0 0 1 8
    [(8,0,0),(8,0,1)] (fun row => row∈rows_19254) cell_20
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_19254
    intro row hRow
    have hMember : row∈rows_19252 := cover_19252 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_19254
    intro row hRow
    have hMember : row∈rows_19253 := cover_19253 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19255 : List EndpointRow := (rows_19250.map (prependEndpoint 3)) ++ (rows_19254.map (prependEndpoint 3))

private theorem cover_19255 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 0 0 0 6 rows_19255 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_19255) cell_21
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_19255
    intro row hRow
    have hMember : row∈rows_19250 := cover_19250 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_19255
    intro row hRow
    have hMember : row∈rows_19254 := cover_19254 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19256 : List EndpointRow := []

private theorem cover_19256 :
    PlainNodeCoverage [6,14,4,4] [] 1 0 1 0 7 rows_19256 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 0 1 0 7
    [] (fun row => row∈rows_19256) cell_22
  intro edge hEdge
  cases hEdge

private def rows_19257 : List EndpointRow := []

private theorem cover_19257 :
    PlainNodeCoverage [6,14,4,4] [] 1 0 1 1 8 rows_19257 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 0 1 1 8
    [] (fun row => row∈rows_19257) cell_23
  intro edge hEdge
  cases hEdge

private def rows_19258 : List EndpointRow := (rows_19256.map (prependEndpoint 13)) ++ (rows_19257.map (prependEndpoint 13))

private theorem cover_19258 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 1 1 0 6 rows_19258 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 1 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈rows_19258) cell_24
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_19258
    intro row hRow
    have hMember : row∈rows_19256 := cover_19256 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_19258
    intro row hRow
    have hMember : row∈rows_19257 := cover_19257 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19259 : List EndpointRow := (rows_18632.map (prependEndpoint 2)) ++ (rows_18633.map (prependEndpoint 2))

private theorem cover_19259 :
    PlainNodeCoverage [14,4,4] [] 0 1 0 0 9 rows_19259 := by
  apply prefix_cons_cover_of_edges 14 [4,4] [] 0 1 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_19259) cell_25
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_19259
    intro row hRow
    have hMember : row∈rows_18632 := cover_18632 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_19259
    intro row hRow
    have hMember : row∈rows_18633 := cover_18633 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19260 : List EndpointRow := (rows_18647.map (prependEndpoint 1)) ++ (rows_18648.map (prependEndpoint 1))

private theorem cover_19260 :
    PlainNodeCoverage [14,4,4] [] 1 1 0 0 9 rows_19260 := by
  apply prefix_cons_cover_of_edges 14 [4,4] [] 1 1 0 0 9
    [(1,1,0),(1,1,1)] (fun row => row∈rows_19260) cell_26
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_19260
    intro row hRow
    have hMember : row∈rows_18647 := cover_18647 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_19260
    intro row hRow
    have hMember : row∈rows_18648 := cover_18648 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19261 : List EndpointRow := (rows_19259.map (prependEndpoint 4)) ++ (rows_19260.map (prependEndpoint 9))

private theorem cover_19261 :
    PlainNodeCoverage [6,14,4,4] [] 1 1 0 0 6 rows_19261 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 1 0 0 6
    [(4,0,0),(9,0,0)] (fun row => row∈rows_19261) cell_27
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,4,4] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_19261
    intro row hRow
    have hMember : row∈rows_19259 := cover_19259 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,4,4] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_19261
    intro row hRow
    have hMember : row∈rows_19260 := cover_19260 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19262 : List EndpointRow := []

private theorem cover_19262 :
    PlainNodeCoverage [6,14,4,4] [] 1 1 0 1 7 rows_19262 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 1 0 1 7
    [] (fun row => row∈rows_19262) cell_28
  intro edge hEdge
  cases hEdge

private def rows_19263 : List EndpointRow := (rows_19261.map (prependEndpoint 18)) ++ (rows_19262.map (prependEndpoint 18))

private theorem cover_19263 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 1 1 1 7 rows_19263 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 1 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈rows_19263) cell_29
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_19263
    intro row hRow
    have hMember : row∈rows_19261 := cover_19261 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_19263
    intro row hRow
    have hMember : row∈rows_19262 := cover_19262 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19264 : List EndpointRow := (rows_19258.map (prependEndpoint 7)) ++ (rows_19263.map (prependEndpoint 7))

private theorem cover_19264 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 0 0 1 7 rows_19264 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_19264) cell_30
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_19264
    intro row hRow
    have hMember : row∈rows_19258 := cover_19258 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_19264
    intro row hRow
    have hMember : row∈rows_19263 := cover_19263 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19265 : List EndpointRow := (rows_19255.map (prependEndpoint 13)) ++ (rows_19264.map (prependEndpoint 13))

private theorem cover_19265 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 0 1 0 6 rows_19265 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_19265) cell_31
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_19265
    intro row hRow
    have hMember : row∈rows_19255 := cover_19255 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_19265
    intro row hRow
    have hMember : row∈rows_19264 := cover_19264 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19266 : List EndpointRow := []

private theorem cover_19266 :
    PlainNodeCoverage [6,14,4,4] [] 0 0 0 0 7 rows_19266 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 0 0 0 7
    [] (fun row => row∈rows_19266) cell_32
  intro edge hEdge
  cases hEdge

private def rows_19267 : List EndpointRow := []

private theorem cover_19267 :
    PlainNodeCoverage [6,14,4,4] [] 0 0 0 1 8 rows_19267 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 0 0 1 8
    [] (fun row => row∈rows_19267) cell_33
  intro edge hEdge
  cases hEdge

private def rows_19268 : List EndpointRow := (rows_19266.map (prependEndpoint 3)) ++ (rows_19267.map (prependEndpoint 3))

private theorem cover_19268 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 0 0 0 7 rows_19268 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 0 0 0 7
    [(3,0,0),(3,0,1)] (fun row => row∈rows_19268) cell_34
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_19268
    intro row hRow
    have hMember : row∈rows_19266 := cover_19266 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_19268
    intro row hRow
    have hMember : row∈rows_19267 := cover_19267 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19269 : List EndpointRow := (rows_18654.map (prependEndpoint 11)) ++ (rows_18655.map (prependEndpoint 11))

private theorem cover_19269 :
    PlainNodeCoverage [14,4,4] [] 1 1 1 0 9 rows_19269 := by
  apply prefix_cons_cover_of_edges 14 [4,4] [] 1 1 1 0 9
    [(11,1,0),(11,1,1)] (fun row => row∈rows_19269) cell_35
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_19269
    intro row hRow
    have hMember : row∈rows_18654 := cover_18654 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,4] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_19269
    intro row hRow
    have hMember : row∈rows_18655 := cover_18655 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19270 : List EndpointRow := (rows_19251.map (prependEndpoint 9)) ++ (rows_19269.map (prependEndpoint 14))

private theorem cover_19270 :
    PlainNodeCoverage [6,14,4,4] [] 0 1 1 0 6 rows_19270 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 1 1 0 6
    [(9,1,0),(14,1,0)] (fun row => row∈rows_19270) cell_36
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,4,4] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_19270
    intro row hRow
    have hMember : row∈rows_19251 := cover_19251 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,4,4] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_19270
    intro row hRow
    have hMember : row∈rows_19269 := cover_19269 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19271 : List EndpointRow := []

private theorem cover_19271 :
    PlainNodeCoverage [6,14,4,4] [] 0 1 1 1 7 rows_19271 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 0 1 1 1 7
    [] (fun row => row∈rows_19271) cell_37
  intro edge hEdge
  cases hEdge

private def rows_19272 : List EndpointRow := (rows_19270.map (prependEndpoint 7)) ++ (rows_19271.map (prependEndpoint 7))

private theorem cover_19272 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 0 0 1 8 rows_19272 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 0 0 1 8
    [(7,1,0),(7,1,1)] (fun row => row∈rows_19272) cell_38
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_19272
    intro row hRow
    have hMember : row∈rows_19270 := cover_19270 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_19272
    intro row hRow
    have hMember : row∈rows_19271 := cover_19271 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19273 : List EndpointRow := (rows_19268.map (prependEndpoint 13)) ++ (rows_19272.map (prependEndpoint 13))

private theorem cover_19273 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 1 1 0 5 rows_19273 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_19273) cell_39
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_19273
    intro row hRow
    have hMember : row∈rows_19268 := cover_19268 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_19273
    intro row hRow
    have hMember : row∈rows_19272 := cover_19272 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19274 : List EndpointRow := []

private theorem cover_19274 :
    PlainNodeCoverage [6,14,4,4] [] 1 0 0 0 7 rows_19274 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 0 0 0 7
    [] (fun row => row∈rows_19274) cell_40
  intro edge hEdge
  cases hEdge

private def rows_19275 : List EndpointRow := []

private theorem cover_19275 :
    PlainNodeCoverage [6,14,4,4] [] 1 0 0 1 8 rows_19275 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 0 0 1 8
    [] (fun row => row∈rows_19275) cell_41
  intro edge hEdge
  cases hEdge

private def rows_19276 : List EndpointRow := (rows_19274.map (prependEndpoint 13)) ++ (rows_19275.map (prependEndpoint 13))

private theorem cover_19276 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 1 1 0 6 rows_19276 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 1 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_19276) cell_42
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_19276
    intro row hRow
    have hMember : row∈rows_19274 := cover_19274 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_19276
    intro row hRow
    have hMember : row∈rows_19275 := cover_19275 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19277 : List EndpointRow := (rows_19260.map (prependEndpoint 14))

private theorem cover_19277 :
    PlainNodeCoverage [6,14,4,4] [] 1 1 1 0 6 rows_19277 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 1 1 0 6
    [(14,0,0)] (fun row => row∈rows_19277) cell_43
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,4,4] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_19277
    intro row hRow
    have hMember : row∈rows_19260 := cover_19260 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_19278 : List EndpointRow := []

private theorem cover_19278 :
    PlainNodeCoverage [6,14,4,4] [] 1 1 1 1 7 rows_19278 := by
  apply prefix_cons_cover_of_edges 6 [14,4,4] [] 1 1 1 1 7
    [] (fun row => row∈rows_19278) cell_44
  intro edge hEdge
  cases hEdge

private def rows_19279 : List EndpointRow := (rows_19277.map (prependEndpoint 17)) ++ (rows_19278.map (prependEndpoint 17))

private theorem cover_19279 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 1 1 1 7 rows_19279 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 1 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_19279) cell_45
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_19279
    intro row hRow
    have hMember : row∈rows_19277 := cover_19277 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_19279
    intro row hRow
    have hMember : row∈rows_19278 := cover_19278 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19280 : List EndpointRow := (rows_19276.map (prependEndpoint 17)) ++ (rows_19279.map (prependEndpoint 17))

private theorem cover_19280 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 1 1 1 6 rows_19280 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_19280) cell_46
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_19280
    intro row hRow
    have hMember : row∈rows_19276 := cover_19276 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_19280
    intro row hRow
    have hMember : row∈rows_19279 := cover_19279 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19281 : List EndpointRow := (rows_19273.map (prependEndpoint 17)) ++ (rows_19280.map (prependEndpoint 17))

private theorem cover_19281 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 0 1 1 7 rows_19281 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_19281) cell_47
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_19281
    intro row hRow
    have hMember : row∈rows_19273 := cover_19273 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_19281
    intro row hRow
    have hMember : row∈rows_19280 := cover_19280 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19282 : List EndpointRow := (rows_19265.map (prependEndpoint 2)) ++ (rows_19281.map (prependEndpoint 2))

private theorem cover_19282 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 1 0 0 0 1 rows_19282 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 1 0 0 0 1
    [(2,1,0),(2,1,1)] (fun row => row∈rows_19282) cell_48
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_19282
    intro row hRow
    have hMember : row∈rows_19265 := cover_19265 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_19282
    intro row hRow
    have hMember : row∈rows_19281 := cover_19281 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19283 : List EndpointRow := (rows_19256.map (prependEndpoint 13)) ++ (rows_19257.map (prependEndpoint 13))

private theorem cover_19283 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 0 1 0 7 rows_19283 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 0 1 0 7
    [(13,1,0),(13,1,1)] (fun row => row∈rows_19283) cell_49
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_19283
    intro row hRow
    have hMember : row∈rows_19256 := cover_19256 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_19283
    intro row hRow
    have hMember : row∈rows_19257 := cover_19257 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19284 : List EndpointRow := (rows_19261.map (prependEndpoint 18)) ++ (rows_19262.map (prependEndpoint 18))

private theorem cover_19284 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 0 1 1 8 rows_19284 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 0 1 1 8
    [(18,0,0),(18,0,1)] (fun row => row∈rows_19284) cell_50
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_19284
    intro row hRow
    have hMember : row∈rows_19261 := cover_19261 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_19284
    intro row hRow
    have hMember : row∈rows_19262 := cover_19262 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19285 : List EndpointRow := (rows_19283.map (prependEndpoint 3)) ++ (rows_19284.map (prependEndpoint 3))

private theorem cover_19285 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 0 0 0 6 rows_19285 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 0 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈rows_19285) cell_51
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_19285
    intro row hRow
    have hMember : row∈rows_19283 := cover_19283 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_19285
    intro row hRow
    have hMember : row∈rows_19284 := cover_19284 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19286 : List EndpointRow := (rows_19248.map (prependEndpoint 3)) ++ (rows_19249.map (prependEndpoint 3))

private theorem cover_19286 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 1 0 0 6 rows_19286 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 1 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈rows_19286) cell_52
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_19286
    intro row hRow
    have hMember : row∈rows_19248 := cover_19248 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_19286
    intro row hRow
    have hMember : row∈rows_19249 := cover_19249 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19287 : List EndpointRow := (rows_19252.map (prependEndpoint 8)) ++ (rows_19253.map (prependEndpoint 8))

private theorem cover_19287 :
    PlainNodeCoverage [14,6,14,4,4] [] 0 1 0 1 7 rows_19287 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 0 1 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈rows_19287) cell_53
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_19287
    intro row hRow
    have hMember : row∈rows_19252 := cover_19252 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_19287
    intro row hRow
    have hMember : row∈rows_19253 := cover_19253 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19288 : List EndpointRow := (rows_19286.map (prependEndpoint 8)) ++ (rows_19287.map (prependEndpoint 8))

private theorem cover_19288 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 0 0 1 7 rows_19288 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 0 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈rows_19288) cell_54
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_19288
    intro row hRow
    have hMember : row∈rows_19286 := cover_19286 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_19288
    intro row hRow
    have hMember : row∈rows_19287 := cover_19287 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19289 : List EndpointRow := (rows_19285.map (prependEndpoint 3)) ++ (rows_19288.map (prependEndpoint 3))

private theorem cover_19289 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 1 0 0 5 rows_19289 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_19289) cell_55
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_19289
    intro row hRow
    have hMember : row∈rows_19285 := cover_19285 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_19289
    intro row hRow
    have hMember : row∈rows_19288 := cover_19288 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19290 : List EndpointRow := (rows_19274.map (prependEndpoint 13)) ++ (rows_19275.map (prependEndpoint 13))

private theorem cover_19290 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 0 1 0 7 rows_19290 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 0 1 0 7
    [(13,0,0),(13,0,1)] (fun row => row∈rows_19290) cell_56
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_19290
    intro row hRow
    have hMember : row∈rows_19274 := cover_19274 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_19290
    intro row hRow
    have hMember : row∈rows_19275 := cover_19275 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19291 : List EndpointRow := (rows_19277.map (prependEndpoint 17)) ++ (rows_19278.map (prependEndpoint 17))

private theorem cover_19291 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 0 1 1 8 rows_19291 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 0 1 1 8
    [(17,1,0),(17,1,1)] (fun row => row∈rows_19291) cell_57
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_19291
    intro row hRow
    have hMember : row∈rows_19277 := cover_19277 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_19291
    intro row hRow
    have hMember : row∈rows_19278 := cover_19278 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19292 : List EndpointRow := (rows_19290.map (prependEndpoint 13)) ++ (rows_19291.map (prependEndpoint 13))

private theorem cover_19292 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 1 1 0 5 rows_19292 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 1 1 0 5
    [(13,1,0),(13,1,1)] (fun row => row∈rows_19292) cell_58
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_19292
    intro row hRow
    have hMember : row∈rows_19290 := cover_19290 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_19292
    intro row hRow
    have hMember : row∈rows_19291 := cover_19291 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19293 : List EndpointRow := (rows_19266.map (prependEndpoint 3)) ++ (rows_19267.map (prependEndpoint 3))

private theorem cover_19293 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 1 0 0 6 rows_19293 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 1 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_19293) cell_59
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_19293
    intro row hRow
    have hMember : row∈rows_19266 := cover_19266 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_19293
    intro row hRow
    have hMember : row∈rows_19267 := cover_19267 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19294 : List EndpointRow := (rows_19270.map (prependEndpoint 7)) ++ (rows_19271.map (prependEndpoint 7))

private theorem cover_19294 :
    PlainNodeCoverage [14,6,14,4,4] [] 1 1 0 1 7 rows_19294 := by
  apply prefix_cons_cover_of_edges 14 [6,14,4,4] [] 1 1 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_19294) cell_60
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_19294
    intro row hRow
    have hMember : row∈rows_19270 := cover_19270 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,4,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_19294
    intro row hRow
    have hMember : row∈rows_19271 := cover_19271 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19295 : List EndpointRow := (rows_19293.map (prependEndpoint 18)) ++ (rows_19294.map (prependEndpoint 18))

private theorem cover_19295 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 1 1 1 6 rows_19295 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 1 1 1 6
    [(18,0,0),(18,0,1)] (fun row => row∈rows_19295) cell_61
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_19295
    intro row hRow
    have hMember : row∈rows_19293 := cover_19293 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_19295
    intro row hRow
    have hMember : row∈rows_19294 := cover_19294 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19296 : List EndpointRow := (rows_19292.map (prependEndpoint 7)) ++ (rows_19295.map (prependEndpoint 7))

private theorem cover_19296 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 1 0 1 6 rows_19296 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_19296) cell_62
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_19296
    intro row hRow
    have hMember : row∈rows_19292 := cover_19292 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_19296
    intro row hRow
    have hMember : row∈rows_19295 := cover_19295 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19297 : List EndpointRow := (rows_19289.map (prependEndpoint 7)) ++ (rows_19296.map (prependEndpoint 7))

private theorem cover_19297 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 1 0 0 1 2 rows_19297 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 1 0 0 1 2
    [(7,0,0),(7,0,1)] (fun row => row∈rows_19297) cell_63
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_19297
    intro row hRow
    have hMember : row∈rows_19289 := cover_19289 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_19297
    intro row hRow
    have hMember : row∈rows_19296 := cover_19296 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19298 : List EndpointRow := (rows_19282.map (prependEndpoint 10)) ++ (rows_19297.map (prependEndpoint 10))

private theorem cover_19298 :
    PlainNodeCoverage [3,7,12,13,14,6,14,4,4] [] 1 0 1 0 2 rows_19298 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,4,4] [] 1 0 1 0 2
    [(10,0,0),(10,0,1)] (fun row => row∈rows_19298) cell_64
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈rows_19298
    intro row hRow
    have hMember : row∈rows_19282 := cover_19282 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈rows_19298
    intro row hRow
    have hMember : row∈rows_19297 := cover_19297 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19299 : List EndpointRow := (rows_19268.map (prependEndpoint 13)) ++ (rows_19272.map (prependEndpoint 13))

private theorem cover_19299 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 0 1 0 6 rows_19299 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_19299) cell_65
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_19299
    intro row hRow
    have hMember : row∈rows_19268 := cover_19268 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_19299
    intro row hRow
    have hMember : row∈rows_19272 := cover_19272 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19300 : List EndpointRow := (rows_19276.map (prependEndpoint 17)) ++ (rows_19279.map (prependEndpoint 17))

private theorem cover_19300 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 0 1 1 7 rows_19300 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_19300) cell_66
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_19300
    intro row hRow
    have hMember : row∈rows_19276 := cover_19276 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_19300
    intro row hRow
    have hMember : row∈rows_19279 := cover_19279 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19301 : List EndpointRow := (rows_19299.map (prependEndpoint 12)) ++ (rows_19300.map (prependEndpoint 12))

private theorem cover_19301 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 0 1 0 6 rows_19301 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 0 1 0 6
    [(12,1,0),(12,1,1)] (fun row => row∈rows_19301) cell_67
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_19301
    intro row hRow
    have hMember : row∈rows_19299 := cover_19299 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_19301
    intro row hRow
    have hMember : row∈rows_19300 := cover_19300 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19302 : List EndpointRow := (rows_19250.map (prependEndpoint 3)) ++ (rows_19254.map (prependEndpoint 3))

private theorem cover_19302 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 1 0 0 5 rows_19302 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_19302) cell_68
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_19302
    intro row hRow
    have hMember : row∈rows_19250 := cover_19250 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_19302
    intro row hRow
    have hMember : row∈rows_19254 := cover_19254 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19303 : List EndpointRow := (rows_19258.map (prependEndpoint 7)) ++ (rows_19263.map (prependEndpoint 7))

private theorem cover_19303 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 1 1 0 1 6 rows_19303 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 1 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_19303) cell_69
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_19303
    intro row hRow
    have hMember : row∈rows_19258 := cover_19258 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_19303
    intro row hRow
    have hMember : row∈rows_19263 := cover_19263 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19304 : List EndpointRow := (rows_19302.map (prependEndpoint 17)) ++ (rows_19303.map (prependEndpoint 17))

private theorem cover_19304 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 0 1 1 7 rows_19304 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 0 1 1 7
    [(17,0,0),(17,0,1)] (fun row => row∈rows_19304) cell_70
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_19304
    intro row hRow
    have hMember : row∈rows_19302 := cover_19302 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_19304
    intro row hRow
    have hMember : row∈rows_19303 := cover_19303 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19305 : List EndpointRow := (rows_19301.map (prependEndpoint 12)) ++ (rows_19304.map (prependEndpoint 12))

private theorem cover_19305 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 1 1 1 0 0 rows_19305 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 1 1 1 0 0
    [(12,1,0),(12,1,1)] (fun row => row∈rows_19305) cell_71
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_19305
    intro row hRow
    have hMember : row∈rows_19301 := cover_19301 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_19305
    intro row hRow
    have hMember : row∈rows_19304 := cover_19304 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19306 : List EndpointRow := (rows_19290.map (prependEndpoint 13)) ++ (rows_19291.map (prependEndpoint 13))

private theorem cover_19306 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 0 1 0 6 rows_19306 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 0 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈rows_19306) cell_72
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_19306
    intro row hRow
    have hMember : row∈rows_19290 := cover_19290 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_19306
    intro row hRow
    have hMember : row∈rows_19291 := cover_19291 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19307 : List EndpointRow := (rows_19293.map (prependEndpoint 18)) ++ (rows_19294.map (prependEndpoint 18))

private theorem cover_19307 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 0 1 1 7 rows_19307 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 0 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈rows_19307) cell_73
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_19307
    intro row hRow
    have hMember : row∈rows_19293 := cover_19293 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_19307
    intro row hRow
    have hMember : row∈rows_19294 := cover_19294 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19308 : List EndpointRow := (rows_19306.map (prependEndpoint 2)) ++ (rows_19307.map (prependEndpoint 2))

private theorem cover_19308 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 1 0 0 5 rows_19308 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 1 0 0 5
    [(2,1,0),(2,1,1)] (fun row => row∈rows_19308) cell_74
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_19308
    intro row hRow
    have hMember : row∈rows_19306 := cover_19306 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_19308
    intro row hRow
    have hMember : row∈rows_19307 := cover_19307 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19309 : List EndpointRow := (rows_19283.map (prependEndpoint 3)) ++ (rows_19284.map (prependEndpoint 3))

private theorem cover_19309 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 1 0 0 5 rows_19309 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 1 0 0 5
    [(3,1,0),(3,1,1)] (fun row => row∈rows_19309) cell_75
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_19309
    intro row hRow
    have hMember : row∈rows_19283 := cover_19283 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_19309
    intro row hRow
    have hMember : row∈rows_19284 := cover_19284 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19310 : List EndpointRow := (rows_19286.map (prependEndpoint 8)) ++ (rows_19287.map (prependEndpoint 8))

private theorem cover_19310 :
    PlainNodeCoverage [13,14,6,14,4,4] [] 0 1 0 1 6 rows_19310 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,4,4] [] 0 1 0 1 6
    [(8,0,0),(8,0,1)] (fun row => row∈rows_19310) cell_76
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_19310
    intro row hRow
    have hMember : row∈rows_19286 := cover_19286 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,4,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_19310
    intro row hRow
    have hMember : row∈rows_19287 := cover_19287 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19311 : List EndpointRow := (rows_19309.map (prependEndpoint 7)) ++ (rows_19310.map (prependEndpoint 7))

private theorem cover_19311 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 1 0 1 6 rows_19311 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 1 0 1 6
    [(7,0,0),(7,0,1)] (fun row => row∈rows_19311) cell_77
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_19311
    intro row hRow
    have hMember : row∈rows_19309 := cover_19309 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_19311
    intro row hRow
    have hMember : row∈rows_19310 := cover_19310 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19312 : List EndpointRow := (rows_19308.map (prependEndpoint 17)) ++ (rows_19311.map (prependEndpoint 17))

private theorem cover_19312 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 1 1 1 1 1 rows_19312 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 1 1 1 1 1
    [(17,0,0),(17,0,1)] (fun row => row∈rows_19312) cell_78
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_19312
    intro row hRow
    have hMember : row∈rows_19308 := cover_19308 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_19312
    intro row hRow
    have hMember : row∈rows_19311 := cover_19311 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19313 : List EndpointRow := (rows_19305.map (prependEndpoint 14)) ++ (rows_19312.map (prependEndpoint 14))

private theorem cover_19313 :
    PlainNodeCoverage [3,7,12,13,14,6,14,4,4] [] 1 0 1 1 3 rows_19313 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,4,4] [] 1 0 1 1 3
    [(14,1,0),(14,1,1)] (fun row => row∈rows_19313) cell_79
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈rows_19313
    intro row hRow
    have hMember : row∈rows_19305 := cover_19305 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈rows_19313
    intro row hRow
    have hMember : row∈rows_19312 := cover_19312 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19314 : List EndpointRow := (rows_19298.map (prependEndpoint 10)) ++ (rows_19313.map (prependEndpoint 10))

private theorem cover_19314 :
    PlainNodeCoverage [3,3,7,12,13,14,6,14,4,4] [] 1 0 1 0 1 rows_19314 := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,14,4,4] [] 1 0 1 0 1
    [(10,1,0),(10,1,1)] (fun row => row∈rows_19314) cell_80
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,4,4] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_19314
    intro row hRow
    have hMember : row∈rows_19298 := cover_19298 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,4,4] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_19314
    intro row hRow
    have hMember : row∈rows_19313 := cover_19313 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19315 : List EndpointRow := (rows_19285.map (prependEndpoint 3)) ++ (rows_19288.map (prependEndpoint 3))

private theorem cover_19315 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 0 0 0 6 rows_19315 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_19315) cell_81
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_19315
    intro row hRow
    have hMember : row∈rows_19285 := cover_19285 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_19315
    intro row hRow
    have hMember : row∈rows_19288 := cover_19288 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19316 : List EndpointRow := (rows_19292.map (prependEndpoint 7)) ++ (rows_19295.map (prependEndpoint 7))

private theorem cover_19316 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 0 0 1 7 rows_19316 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_19316) cell_82
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_19316
    intro row hRow
    have hMember : row∈rows_19292 := cover_19292 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_19316
    intro row hRow
    have hMember : row∈rows_19295 := cover_19295 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19317 : List EndpointRow := (rows_19315.map (prependEndpoint 3)) ++ (rows_19316.map (prependEndpoint 3))

private theorem cover_19317 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 0 0 0 0 1 rows_19317 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 0 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈rows_19317) cell_83
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_19317
    intro row hRow
    have hMember : row∈rows_19315 := cover_19315 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_19317
    intro row hRow
    have hMember : row∈rows_19316 := cover_19316 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19318 : List EndpointRow := (rows_19255.map (prependEndpoint 13)) ++ (rows_19264.map (prependEndpoint 13))

private theorem cover_19318 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 1 1 0 5 rows_19318 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_19318) cell_84
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_19318
    intro row hRow
    have hMember : row∈rows_19255 := cover_19255 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_19318
    intro row hRow
    have hMember : row∈rows_19264 := cover_19264 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19319 : List EndpointRow := (rows_19273.map (prependEndpoint 17)) ++ (rows_19280.map (prependEndpoint 17))

private theorem cover_19319 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 0 1 1 1 6 rows_19319 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_19319) cell_85
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_19319
    intro row hRow
    have hMember : row∈rows_19273 := cover_19273 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_19319
    intro row hRow
    have hMember : row∈rows_19280 := cover_19280 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19320 : List EndpointRow := (rows_19318.map (prependEndpoint 7)) ++ (rows_19319.map (prependEndpoint 7))

private theorem cover_19320 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 0 0 0 1 2 rows_19320 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 0 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈rows_19320) cell_86
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_19320
    intro row hRow
    have hMember : row∈rows_19318 := cover_19318 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_19320
    intro row hRow
    have hMember : row∈rows_19319 := cover_19319 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19321 : List EndpointRow := (rows_19317.map (prependEndpoint 0)) ++ (rows_19320.map (prependEndpoint 0))

private theorem cover_19321 :
    PlainNodeCoverage [3,7,12,13,14,6,14,4,4] [] 1 1 0 0 1 rows_19321 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,4,4] [] 1 1 0 0 1
    [(0,0,0),(0,0,1)] (fun row => row∈rows_19321) cell_87
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈rows_19321
    intro row hRow
    have hMember : row∈rows_19317 := cover_19317 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈rows_19321
    intro row hRow
    have hMember : row∈rows_19320 := cover_19320 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19322 : List EndpointRow := (rows_19306.map (prependEndpoint 2)) ++ (rows_19307.map (prependEndpoint 2))

private theorem cover_19322 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 0 0 0 6 rows_19322 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_19322) cell_88
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_19322
    intro row hRow
    have hMember : row∈rows_19306 := cover_19306 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_19322
    intro row hRow
    have hMember : row∈rows_19307 := cover_19307 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19323 : List EndpointRow := (rows_19309.map (prependEndpoint 7)) ++ (rows_19310.map (prependEndpoint 7))

private theorem cover_19323 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 0 0 1 7 rows_19323 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_19323) cell_89
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_19323
    intro row hRow
    have hMember : row∈rows_19309 := cover_19309 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_19323
    intro row hRow
    have hMember : row∈rows_19310 := cover_19310 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19324 : List EndpointRow := (rows_19322.map (prependEndpoint 13)) ++ (rows_19323.map (prependEndpoint 13))

private theorem cover_19324 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 0 1 1 0 0 rows_19324 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 0 1 1 0 0
    [(13,0,0),(13,0,1)] (fun row => row∈rows_19324) cell_90
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_19324
    intro row hRow
    have hMember : row∈rows_19322 := cover_19322 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_19324
    intro row hRow
    have hMember : row∈rows_19323 := cover_19323 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19325 : List EndpointRow := (rows_19299.map (prependEndpoint 12)) ++ (rows_19300.map (prependEndpoint 12))

private theorem cover_19325 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 1 1 0 5 rows_19325 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_19325) cell_91
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_19325
    intro row hRow
    have hMember : row∈rows_19299 := cover_19299 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_19325
    intro row hRow
    have hMember : row∈rows_19300 := cover_19300 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19326 : List EndpointRow := (rows_19302.map (prependEndpoint 17)) ++ (rows_19303.map (prependEndpoint 17))

private theorem cover_19326 :
    PlainNodeCoverage [12,13,14,6,14,4,4] [] 1 1 1 1 6 rows_19326 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,4,4] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_19326) cell_92
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_19326
    intro row hRow
    have hMember : row∈rows_19302 := cover_19302 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,4,4] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_19326
    intro row hRow
    have hMember : row∈rows_19303 := cover_19303 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19327 : List EndpointRow := (rows_19325.map (prependEndpoint 17)) ++ (rows_19326.map (prependEndpoint 17))

private theorem cover_19327 :
    PlainNodeCoverage [7,12,13,14,6,14,4,4] [] 0 1 1 1 1 rows_19327 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,4,4] [] 0 1 1 1 1
    [(17,1,0),(17,1,1)] (fun row => row∈rows_19327) cell_93
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_19327
    intro row hRow
    have hMember : row∈rows_19325 := cover_19325 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,4,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_19327
    intro row hRow
    have hMember : row∈rows_19326 := cover_19326 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19328 : List EndpointRow := (rows_19324.map (prependEndpoint 4)) ++ (rows_19327.map (prependEndpoint 4))

private theorem cover_19328 :
    PlainNodeCoverage [3,7,12,13,14,6,14,4,4] [] 1 1 0 1 2 rows_19328 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,4,4] [] 1 1 0 1 2
    [(4,1,0),(4,1,1)] (fun row => row∈rows_19328) cell_94
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈rows_19328
    intro row hRow
    have hMember : row∈rows_19324 := cover_19324 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,4,4] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈rows_19328
    intro row hRow
    have hMember : row∈rows_19327 := cover_19327 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_19329 : List EndpointRow := (rows_19321.map (prependEndpoint 15)) ++ (rows_19328.map (prependEndpoint 15))

private theorem cover_19329 :
    PlainNodeCoverage [3,3,7,12,13,14,6,14,4,4] [] 1 0 1 1 2 rows_19329 := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,14,4,4] [] 1 0 1 1 2
    [(15,0,0),(15,0,1)] (fun row => row∈rows_19329) cell_95
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,4,4] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈rows_19329
    intro row hRow
    have hMember : row∈rows_19321 := cover_19321 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,4,4] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈rows_19329
    intro row hRow
    have hMember : row∈rows_19328 := cover_19328 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_19314++rows_19329

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈invWithPorts savedTarget [] 1 1 1 → row∈memoRows := by
  apply inv_with_ports_cover savedTarget [] 1 1 1 (fun row => row∈memoRows)
  · intro row hRow
    exact List.mem_append.mpr (Or.inl (cover_19314 row hRow))
  · intro row hRow
    exact List.mem_append.mpr (Or.inr (cover_19329 row hRow))

theorem memo_terminal_filter_exact :
    memoRows.filter (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=savedOutputs := by
  decide

theorem saved_query505_memoized_coverage :
    FilteredEndpointCoverage [3,3,7,12,13,14,6,14,4,4] [] 1 1 1 4 savedOutputs := by
  intro row hRow hCheck
  have hFinite : row∈memoRows := memo_plain_cover row hRow
  have hFiltered : row∈memoRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [memo_terminal_filter_exact] at hFiltered
  exact hFiltered

#print axioms cover_10417
#print axioms cover_10418
#print axioms cover_10420
#print axioms cover_10421
#print axioms cover_10434
#print axioms cover_10435
#print axioms cover_16309
#print axioms cover_16310
#print axioms cover_16311
#print axioms cover_16312
#print axioms cover_16336
#print axioms cover_16337
#print axioms cover_16338
#print axioms cover_16339
#print axioms cover_17255
#print axioms cover_17256
#print axioms cover_17257
#print axioms cover_17258
#print axioms cover_18632
#print axioms cover_18633
#print axioms cover_18639
#print axioms cover_18640
#print axioms cover_18647
#print axioms cover_18648
#print axioms cover_18654
#print axioms cover_18655
#print axioms cover_19248
#print axioms cover_19249
#print axioms cover_19250
#print axioms cover_19251
#print axioms cover_19252
#print axioms cover_19253
#print axioms cover_19254
#print axioms cover_19255
#print axioms cover_19256
#print axioms cover_19257
#print axioms cover_19258
#print axioms cover_19259
#print axioms cover_19260
#print axioms cover_19261
#print axioms cover_19262
#print axioms cover_19263
#print axioms cover_19264
#print axioms cover_19265
#print axioms cover_19266
#print axioms cover_19267
#print axioms cover_19268
#print axioms cover_19269
#print axioms cover_19270
#print axioms cover_19271
#print axioms cover_19272
#print axioms cover_19273
#print axioms cover_19274
#print axioms cover_19275
#print axioms cover_19276
#print axioms cover_19277
#print axioms cover_19278
#print axioms cover_19279
#print axioms cover_19280
#print axioms cover_19281
#print axioms cover_19282
#print axioms cover_19283
#print axioms cover_19284
#print axioms cover_19285
#print axioms cover_19286
#print axioms cover_19287
#print axioms cover_19288
#print axioms cover_19289
#print axioms cover_19290
#print axioms cover_19291
#print axioms cover_19292
#print axioms cover_19293
#print axioms cover_19294
#print axioms cover_19295
#print axioms cover_19296
#print axioms cover_19297
#print axioms cover_19298
#print axioms cover_19299
#print axioms cover_19300
#print axioms cover_19301
#print axioms cover_19302
#print axioms cover_19303
#print axioms cover_19304
#print axioms cover_19305
#print axioms cover_19306
#print axioms cover_19307
#print axioms cover_19308
#print axioms cover_19309
#print axioms cover_19310
#print axioms cover_19311
#print axioms cover_19312
#print axioms cover_19313
#print axioms cover_19314
#print axioms cover_19315
#print axioms cover_19316
#print axioms cover_19317
#print axioms cover_19318
#print axioms cover_19319
#print axioms cover_19320
#print axioms cover_19321
#print axioms cover_19322
#print axioms cover_19323
#print axioms cover_19324
#print axioms cover_19325
#print axioms cover_19326
#print axioms cover_19327
#print axioms cover_19328
#print axioms cover_19329
#print axioms memo_plain_cover
#print axioms memo_terminal_filter_exact
#print axioms saved_query505_memoized_coverage

end Q3MemoizedFilteredQuery505
end UniformCapLeftTailDynamics
