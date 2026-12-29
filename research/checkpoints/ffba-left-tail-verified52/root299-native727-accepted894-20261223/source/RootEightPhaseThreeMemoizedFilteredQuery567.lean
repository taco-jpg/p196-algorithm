import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFiltered1035Cells
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q3 query567 coverage from saved child records.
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
namespace Q3MemoizedFilteredQuery567

def savedTarget : List Nat := [3,3,7,12,13,14,6,14,9,4]
def savedOutputs : List EndpointRow := [([10,14,12,12,13,7,9,12,6,9],1,0)]

private def rows_0 : List EndpointRow := [([],1,0)]

private theorem cover_0 :
    PlainNodeCoverage [] [] 0 1 1 0 9 rows_0 :=
  plain_node_nil [] 0 1 1 0 9 rows_0 List.mem_cons_self

private def rows_1 : List EndpointRow := [([],1,0)]

private theorem cover_1 :
    PlainNodeCoverage [] [] 1 1 1 0 9 rows_1 :=
  plain_node_nil [] 1 1 1 0 9 rows_1 List.mem_cons_self

private def rows_2 : List EndpointRow := [([],0,0)]

private theorem cover_2 :
    PlainNodeCoverage [] [] 0 1 0 0 9 rows_2 :=
  plain_node_nil [] 0 1 0 0 9 rows_2 List.mem_cons_self

private def rows_3 : List EndpointRow := [([],0,0)]

private theorem cover_3 :
    PlainNodeCoverage [] [] 1 1 0 0 9 rows_3 :=
  plain_node_nil [] 1 1 0 0 9 rows_3 List.mem_cons_self

private def rows_138 : List EndpointRow := (rows_0.map (prependEndpoint 9)) ++ (rows_1.map (prependEndpoint 14))

private theorem cover_138 :
    PlainNodeCoverage [4] [] 0 1 1 0 4 rows_138 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 1 0 4
    [(9,1,0),(14,1,0)] (fun row => row∈rows_138) cell_96
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_138
    intro row hRow
    have hMember : row∈rows_0 := cover_0 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_138
    intro row hRow
    have hMember : row∈rows_1 := cover_1 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_139 : List EndpointRow := []

private theorem cover_139 :
    PlainNodeCoverage [4] [] 0 1 1 1 5 rows_139 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 1 1 5
    [] (fun row => row∈rows_139) cell_97
  intro edge hEdge
  cases hEdge

private def rows_140 : List EndpointRow := (rows_2.map (prependEndpoint 4)) ++ (rows_3.map (prependEndpoint 9))

private theorem cover_140 :
    PlainNodeCoverage [4] [] 1 1 0 0 4 rows_140 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 0 0 4
    [(4,0,0),(9,0,0)] (fun row => row∈rows_140) cell_98
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_140
    intro row hRow
    have hMember : row∈rows_2 := cover_2 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_140
    intro row hRow
    have hMember : row∈rows_3 := cover_3 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_141 : List EndpointRow := []

private theorem cover_141 :
    PlainNodeCoverage [4] [] 1 1 0 1 5 rows_141 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 0 1 5
    [] (fun row => row∈rows_141) cell_99
  intro edge hEdge
  cases hEdge

private def rows_142 : List EndpointRow := (rows_3.map (prependEndpoint 14))

private theorem cover_142 :
    PlainNodeCoverage [4] [] 1 1 1 0 4 rows_142 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 1 0 4
    [(14,0,0)] (fun row => row∈rows_142) cell_100
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_142
    intro row hRow
    have hMember : row∈rows_3 := cover_3 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_143 : List EndpointRow := []

private theorem cover_143 :
    PlainNodeCoverage [4] [] 1 1 1 1 5 rows_143 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 1 1 5
    [] (fun row => row∈rows_143) cell_101
  intro edge hEdge
  cases hEdge

private def rows_144 : List EndpointRow := (rows_0.map (prependEndpoint 4))

private theorem cover_144 :
    PlainNodeCoverage [4] [] 0 1 0 0 4 rows_144 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 0 0 4
    [(4,1,0)] (fun row => row∈rows_144) cell_102
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_144
    intro row hRow
    have hMember : row∈rows_0 := cover_0 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_145 : List EndpointRow := []

private theorem cover_145 :
    PlainNodeCoverage [4] [] 0 1 0 1 5 rows_145 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 0 1 5
    [] (fun row => row∈rows_145) cell_103
  intro edge hEdge
  cases hEdge

private def rows_714 : List EndpointRow := []

private theorem cover_714 :
    PlainNodeCoverage [4] [] 0 0 0 0 5 rows_714 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 0 5
    [] (fun row => row∈rows_714) cell_104
  intro edge hEdge
  cases hEdge

private def rows_715 : List EndpointRow := []

private theorem cover_715 :
    PlainNodeCoverage [4] [] 0 0 0 1 6 rows_715 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 1 6
    [] (fun row => row∈rows_715) cell_105
  intro edge hEdge
  cases hEdge

private def rows_719 : List EndpointRow := []

private theorem cover_719 :
    PlainNodeCoverage [4] [] 1 0 0 0 5 rows_719 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 0 5
    [] (fun row => row∈rows_719) cell_106
  intro edge hEdge
  cases hEdge

private def rows_720 : List EndpointRow := []

private theorem cover_720 :
    PlainNodeCoverage [4] [] 1 0 0 1 6 rows_720 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 1 6
    [] (fun row => row∈rows_720) cell_107
  intro edge hEdge
  cases hEdge

private def rows_725 : List EndpointRow := []

private theorem cover_725 :
    PlainNodeCoverage [4] [] 0 0 1 0 5 rows_725 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 1 0 5
    [] (fun row => row∈rows_725) cell_108
  intro edge hEdge
  cases hEdge

private def rows_726 : List EndpointRow := []

private theorem cover_726 :
    PlainNodeCoverage [4] [] 0 0 1 1 6 rows_726 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 1 1 6
    [] (fun row => row∈rows_726) cell_109
  intro edge hEdge
  cases hEdge

private def rows_730 : List EndpointRow := []

private theorem cover_730 :
    PlainNodeCoverage [4] [] 1 0 1 0 5 rows_730 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 0 5
    [] (fun row => row∈rows_730) cell_110
  intro edge hEdge
  cases hEdge

private def rows_731 : List EndpointRow := []

private theorem cover_731 :
    PlainNodeCoverage [4] [] 1 0 1 1 6 rows_731 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 1 6
    [] (fun row => row∈rows_731) cell_111
  intro edge hEdge
  cases hEdge

private def rows_4402 : List EndpointRow := []

private theorem cover_4402 :
    PlainNodeCoverage [6,14,9,4] [] 0 0 1 0 7 rows_4402 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 0 1 0 7
    [] (fun row => row∈rows_4402) cell_14
  intro edge hEdge
  cases hEdge

private def rows_4403 : List EndpointRow := []

private theorem cover_4403 :
    PlainNodeCoverage [6,14,9,4] [] 0 0 1 1 8 rows_4403 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 0 1 1 8
    [] (fun row => row∈rows_4403) cell_15
  intro edge hEdge
  cases hEdge

private def rows_4404 : List EndpointRow := (rows_4402.map (prependEndpoint 3)) ++ (rows_4403.map (prependEndpoint 3))

private theorem cover_4404 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 0 0 0 7 rows_4404 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 0 0 0 7
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4404) cell_16
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4404
    intro row hRow
    have hMember : row∈rows_4402 := cover_4402 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4404
    intro row hRow
    have hMember : row∈rows_4403 := cover_4403 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4405 : List EndpointRow := (rows_714.map (prependEndpoint 2)) ++ (rows_715.map (prependEndpoint 2))

private theorem cover_4405 :
    PlainNodeCoverage [9,4] [] 1 0 0 0 4 rows_4405 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 1 0 0 0 4
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4405) cell_112
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_4405
    intro row hRow
    have hMember : row∈rows_714 := cover_714 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_4405
    intro row hRow
    have hMember : row∈rows_715 := cover_715 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4406 : List EndpointRow := (rows_138.map (prependEndpoint 6)) ++ (rows_139.map (prependEndpoint 6))

private theorem cover_4406 :
    PlainNodeCoverage [9,4] [] 1 0 0 1 5 rows_4406 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 1 0 0 1 5
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4406) cell_113
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_4406
    intro row hRow
    have hMember : row∈rows_138 := cover_138 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_4406
    intro row hRow
    have hMember : row∈rows_139 := cover_139 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4407 : List EndpointRow := (rows_4405.map (prependEndpoint 12)) ++ (rows_4406.map (prependEndpoint 12))

private theorem cover_4407 :
    PlainNodeCoverage [14,9,4] [] 0 1 1 0 9 rows_4407 := by
  apply prefix_cons_cover_of_edges 14 [9,4] [] 0 1 1 0 9
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4407) cell_17
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_4407
    intro row hRow
    have hMember : row∈rows_4405 := cover_4405 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_4407
    intro row hRow
    have hMember : row∈rows_4406 := cover_4406 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4408 : List EndpointRow := (rows_4407.map (prependEndpoint 4))

private theorem cover_4408 :
    PlainNodeCoverage [6,14,9,4] [] 0 1 0 0 6 rows_4408 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 1 0 0 6
    [(4,1,0)] (fun row => row∈rows_4408) cell_18
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,4] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_4408
    intro row hRow
    have hMember : row∈rows_4407 := cover_4407 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_4409 : List EndpointRow := []

private theorem cover_4409 :
    PlainNodeCoverage [6,14,9,4] [] 0 1 0 1 7 rows_4409 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 1 0 1 7
    [] (fun row => row∈rows_4409) cell_19
  intro edge hEdge
  cases hEdge

private def rows_4410 : List EndpointRow := (rows_4408.map (prependEndpoint 8)) ++ (rows_4409.map (prependEndpoint 8))

private theorem cover_4410 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 0 0 1 8 rows_4410 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 0 0 1 8
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4410) cell_20
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4410
    intro row hRow
    have hMember : row∈rows_4408 := cover_4408 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4410
    intro row hRow
    have hMember : row∈rows_4409 := cover_4409 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4411 : List EndpointRow := (rows_4404.map (prependEndpoint 3)) ++ (rows_4410.map (prependEndpoint 3))

private theorem cover_4411 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 0 0 0 6 rows_4411 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4411) cell_21
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4411
    intro row hRow
    have hMember : row∈rows_4404 := cover_4404 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4411
    intro row hRow
    have hMember : row∈rows_4410 := cover_4410 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4412 : List EndpointRow := []

private theorem cover_4412 :
    PlainNodeCoverage [6,14,9,4] [] 1 0 1 0 7 rows_4412 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 0 1 0 7
    [] (fun row => row∈rows_4412) cell_22
  intro edge hEdge
  cases hEdge

private def rows_4413 : List EndpointRow := []

private theorem cover_4413 :
    PlainNodeCoverage [6,14,9,4] [] 1 0 1 1 8 rows_4413 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 0 1 1 8
    [] (fun row => row∈rows_4413) cell_23
  intro edge hEdge
  cases hEdge

private def rows_4414 : List EndpointRow := (rows_4412.map (prependEndpoint 13)) ++ (rows_4413.map (prependEndpoint 13))

private theorem cover_4414 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 1 1 0 6 rows_4414 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 1 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4414) cell_24
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4414
    intro row hRow
    have hMember : row∈rows_4412 := cover_4412 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4414
    intro row hRow
    have hMember : row∈rows_4413 := cover_4413 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4415 : List EndpointRow := (rows_725.map (prependEndpoint 2)) ++ (rows_726.map (prependEndpoint 2))

private theorem cover_4415 :
    PlainNodeCoverage [9,4] [] 0 0 0 0 4 rows_4415 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 0 0 0 0 4
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4415) cell_114
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_4415
    intro row hRow
    have hMember : row∈rows_725 := cover_725 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_4415
    intro row hRow
    have hMember : row∈rows_726 := cover_726 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4416 : List EndpointRow := (rows_144.map (prependEndpoint 7)) ++ (rows_145.map (prependEndpoint 7))

private theorem cover_4416 :
    PlainNodeCoverage [9,4] [] 0 0 0 1 5 rows_4416 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 0 0 0 1 5
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4416) cell_115
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_4416
    intro row hRow
    have hMember : row∈rows_144 := cover_144 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_4416
    intro row hRow
    have hMember : row∈rows_145 := cover_145 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4417 : List EndpointRow := (rows_4415.map (prependEndpoint 2)) ++ (rows_4416.map (prependEndpoint 2))

private theorem cover_4417 :
    PlainNodeCoverage [14,9,4] [] 0 1 0 0 9 rows_4417 := by
  apply prefix_cons_cover_of_edges 14 [9,4] [] 0 1 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4417) cell_25
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_4417
    intro row hRow
    have hMember : row∈rows_4415 := cover_4415 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_4417
    intro row hRow
    have hMember : row∈rows_4416 := cover_4416 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4418 : List EndpointRow := (rows_730.map (prependEndpoint 12)) ++ (rows_731.map (prependEndpoint 12))

private theorem cover_4418 :
    PlainNodeCoverage [9,4] [] 0 0 1 0 4 rows_4418 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 0 0 1 0 4
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4418) cell_116
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_4418
    intro row hRow
    have hMember : row∈rows_730 := cover_730 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_4418
    intro row hRow
    have hMember : row∈rows_731 := cover_731 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4419 : List EndpointRow := (rows_140.map (prependEndpoint 17)) ++ (rows_141.map (prependEndpoint 17))

private theorem cover_4419 :
    PlainNodeCoverage [9,4] [] 0 0 1 1 5 rows_4419 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 0 0 1 1 5
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4419) cell_117
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_4419
    intro row hRow
    have hMember : row∈rows_140 := cover_140 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_4419
    intro row hRow
    have hMember : row∈rows_141 := cover_141 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4420 : List EndpointRow := (rows_4418.map (prependEndpoint 1)) ++ (rows_4419.map (prependEndpoint 1))

private theorem cover_4420 :
    PlainNodeCoverage [14,9,4] [] 1 1 0 0 9 rows_4420 := by
  apply prefix_cons_cover_of_edges 14 [9,4] [] 1 1 0 0 9
    [(1,1,0),(1,1,1)] (fun row => row∈rows_4420) cell_26
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_4420
    intro row hRow
    have hMember : row∈rows_4418 := cover_4418 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_4420
    intro row hRow
    have hMember : row∈rows_4419 := cover_4419 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4421 : List EndpointRow := (rows_4417.map (prependEndpoint 4)) ++ (rows_4420.map (prependEndpoint 9))

private theorem cover_4421 :
    PlainNodeCoverage [6,14,9,4] [] 1 1 0 0 6 rows_4421 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 1 0 0 6
    [(4,0,0),(9,0,0)] (fun row => row∈rows_4421) cell_27
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,4] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_4421
    intro row hRow
    have hMember : row∈rows_4417 := cover_4417 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,4] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_4421
    intro row hRow
    have hMember : row∈rows_4420 := cover_4420 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4422 : List EndpointRow := []

private theorem cover_4422 :
    PlainNodeCoverage [6,14,9,4] [] 1 1 0 1 7 rows_4422 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 1 0 1 7
    [] (fun row => row∈rows_4422) cell_28
  intro edge hEdge
  cases hEdge

private def rows_4423 : List EndpointRow := (rows_4421.map (prependEndpoint 18)) ++ (rows_4422.map (prependEndpoint 18))

private theorem cover_4423 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 1 1 1 7 rows_4423 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 1 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4423) cell_29
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4423
    intro row hRow
    have hMember : row∈rows_4421 := cover_4421 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4423
    intro row hRow
    have hMember : row∈rows_4422 := cover_4422 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4424 : List EndpointRow := (rows_4414.map (prependEndpoint 7)) ++ (rows_4423.map (prependEndpoint 7))

private theorem cover_4424 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 0 0 1 7 rows_4424 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4424) cell_30
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4424
    intro row hRow
    have hMember : row∈rows_4414 := cover_4414 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4424
    intro row hRow
    have hMember : row∈rows_4423 := cover_4423 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4425 : List EndpointRow := (rows_4411.map (prependEndpoint 13)) ++ (rows_4424.map (prependEndpoint 13))

private theorem cover_4425 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 0 1 0 6 rows_4425 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4425) cell_31
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4425
    intro row hRow
    have hMember : row∈rows_4411 := cover_4411 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4425
    intro row hRow
    have hMember : row∈rows_4424 := cover_4424 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4426 : List EndpointRow := []

private theorem cover_4426 :
    PlainNodeCoverage [6,14,9,4] [] 0 0 0 0 7 rows_4426 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 0 0 0 7
    [] (fun row => row∈rows_4426) cell_32
  intro edge hEdge
  cases hEdge

private def rows_4427 : List EndpointRow := []

private theorem cover_4427 :
    PlainNodeCoverage [6,14,9,4] [] 0 0 0 1 8 rows_4427 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 0 0 1 8
    [] (fun row => row∈rows_4427) cell_33
  intro edge hEdge
  cases hEdge

private def rows_4428 : List EndpointRow := (rows_4426.map (prependEndpoint 3)) ++ (rows_4427.map (prependEndpoint 3))

private theorem cover_4428 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 0 0 0 7 rows_4428 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 0 0 0 7
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4428) cell_34
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4428
    intro row hRow
    have hMember : row∈rows_4426 := cover_4426 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4428
    intro row hRow
    have hMember : row∈rows_4427 := cover_4427 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4429 : List EndpointRow := (rows_719.map (prependEndpoint 12)) ++ (rows_720.map (prependEndpoint 12))

private theorem cover_4429 :
    PlainNodeCoverage [9,4] [] 1 0 1 0 4 rows_4429 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 1 0 1 0 4
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4429) cell_118
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_4429
    intro row hRow
    have hMember : row∈rows_719 := cover_719 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_4429
    intro row hRow
    have hMember : row∈rows_720 := cover_720 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4430 : List EndpointRow := (rows_142.map (prependEndpoint 16)) ++ (rows_143.map (prependEndpoint 16))

private theorem cover_4430 :
    PlainNodeCoverage [9,4] [] 1 0 1 1 5 rows_4430 := by
  apply prefix_cons_cover_of_edges 9 [4] [] 1 0 1 1 5
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4430) cell_119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_4430
    intro row hRow
    have hMember : row∈rows_142 := cover_142 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_4430
    intro row hRow
    have hMember : row∈rows_143 := cover_143 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4431 : List EndpointRow := (rows_4429.map (prependEndpoint 11)) ++ (rows_4430.map (prependEndpoint 11))

private theorem cover_4431 :
    PlainNodeCoverage [14,9,4] [] 1 1 1 0 9 rows_4431 := by
  apply prefix_cons_cover_of_edges 14 [9,4] [] 1 1 1 0 9
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4431) cell_35
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_4431
    intro row hRow
    have hMember : row∈rows_4429 := cover_4429 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,4] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_4431
    intro row hRow
    have hMember : row∈rows_4430 := cover_4430 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4432 : List EndpointRow := (rows_4407.map (prependEndpoint 9)) ++ (rows_4431.map (prependEndpoint 14))

private theorem cover_4432 :
    PlainNodeCoverage [6,14,9,4] [] 0 1 1 0 6 rows_4432 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 1 1 0 6
    [(9,1,0),(14,1,0)] (fun row => row∈rows_4432) cell_36
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,4] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_4432
    intro row hRow
    have hMember : row∈rows_4407 := cover_4407 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,4] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_4432
    intro row hRow
    have hMember : row∈rows_4431 := cover_4431 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4433 : List EndpointRow := []

private theorem cover_4433 :
    PlainNodeCoverage [6,14,9,4] [] 0 1 1 1 7 rows_4433 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 0 1 1 1 7
    [] (fun row => row∈rows_4433) cell_37
  intro edge hEdge
  cases hEdge

private def rows_4434 : List EndpointRow := (rows_4432.map (prependEndpoint 7)) ++ (rows_4433.map (prependEndpoint 7))

private theorem cover_4434 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 0 0 1 8 rows_4434 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 0 0 1 8
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4434) cell_38
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4434
    intro row hRow
    have hMember : row∈rows_4432 := cover_4432 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4434
    intro row hRow
    have hMember : row∈rows_4433 := cover_4433 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4435 : List EndpointRow := (rows_4428.map (prependEndpoint 13)) ++ (rows_4434.map (prependEndpoint 13))

private theorem cover_4435 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 1 1 0 5 rows_4435 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4435) cell_39
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4435
    intro row hRow
    have hMember : row∈rows_4428 := cover_4428 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4435
    intro row hRow
    have hMember : row∈rows_4434 := cover_4434 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4436 : List EndpointRow := []

private theorem cover_4436 :
    PlainNodeCoverage [6,14,9,4] [] 1 0 0 0 7 rows_4436 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 0 0 0 7
    [] (fun row => row∈rows_4436) cell_40
  intro edge hEdge
  cases hEdge

private def rows_4437 : List EndpointRow := []

private theorem cover_4437 :
    PlainNodeCoverage [6,14,9,4] [] 1 0 0 1 8 rows_4437 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 0 0 1 8
    [] (fun row => row∈rows_4437) cell_41
  intro edge hEdge
  cases hEdge

private def rows_4438 : List EndpointRow := (rows_4436.map (prependEndpoint 13)) ++ (rows_4437.map (prependEndpoint 13))

private theorem cover_4438 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 1 1 0 6 rows_4438 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 1 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4438) cell_42
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4438
    intro row hRow
    have hMember : row∈rows_4436 := cover_4436 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4438
    intro row hRow
    have hMember : row∈rows_4437 := cover_4437 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4439 : List EndpointRow := (rows_4420.map (prependEndpoint 14))

private theorem cover_4439 :
    PlainNodeCoverage [6,14,9,4] [] 1 1 1 0 6 rows_4439 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 1 1 0 6
    [(14,0,0)] (fun row => row∈rows_4439) cell_43
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,4] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_4439
    intro row hRow
    have hMember : row∈rows_4420 := cover_4420 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_4440 : List EndpointRow := []

private theorem cover_4440 :
    PlainNodeCoverage [6,14,9,4] [] 1 1 1 1 7 rows_4440 := by
  apply prefix_cons_cover_of_edges 6 [14,9,4] [] 1 1 1 1 7
    [] (fun row => row∈rows_4440) cell_44
  intro edge hEdge
  cases hEdge

private def rows_4441 : List EndpointRow := (rows_4439.map (prependEndpoint 17)) ++ (rows_4440.map (prependEndpoint 17))

private theorem cover_4441 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 1 1 1 7 rows_4441 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 1 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4441) cell_45
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4441
    intro row hRow
    have hMember : row∈rows_4439 := cover_4439 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4441
    intro row hRow
    have hMember : row∈rows_4440 := cover_4440 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4442 : List EndpointRow := (rows_4438.map (prependEndpoint 17)) ++ (rows_4441.map (prependEndpoint 17))

private theorem cover_4442 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 1 1 1 6 rows_4442 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4442) cell_46
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4442
    intro row hRow
    have hMember : row∈rows_4438 := cover_4438 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4442
    intro row hRow
    have hMember : row∈rows_4441 := cover_4441 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4443 : List EndpointRow := (rows_4435.map (prependEndpoint 17)) ++ (rows_4442.map (prependEndpoint 17))

private theorem cover_4443 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 0 1 1 7 rows_4443 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4443) cell_47
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4443
    intro row hRow
    have hMember : row∈rows_4435 := cover_4435 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4443
    intro row hRow
    have hMember : row∈rows_4442 := cover_4442 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4444 : List EndpointRow := (rows_4425.map (prependEndpoint 2)) ++ (rows_4443.map (prependEndpoint 2))

private theorem cover_4444 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 1 0 0 0 1 rows_4444 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 1 0 0 0 1
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4444) cell_48
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4444
    intro row hRow
    have hMember : row∈rows_4425 := cover_4425 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4444
    intro row hRow
    have hMember : row∈rows_4443 := cover_4443 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4445 : List EndpointRow := (rows_4412.map (prependEndpoint 13)) ++ (rows_4413.map (prependEndpoint 13))

private theorem cover_4445 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 0 1 0 7 rows_4445 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 0 1 0 7
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4445) cell_49
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4445
    intro row hRow
    have hMember : row∈rows_4412 := cover_4412 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4445
    intro row hRow
    have hMember : row∈rows_4413 := cover_4413 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4446 : List EndpointRow := (rows_4421.map (prependEndpoint 18)) ++ (rows_4422.map (prependEndpoint 18))

private theorem cover_4446 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 0 1 1 8 rows_4446 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 0 1 1 8
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4446) cell_50
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4446
    intro row hRow
    have hMember : row∈rows_4421 := cover_4421 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4446
    intro row hRow
    have hMember : row∈rows_4422 := cover_4422 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4447 : List EndpointRow := (rows_4445.map (prependEndpoint 3)) ++ (rows_4446.map (prependEndpoint 3))

private theorem cover_4447 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 0 0 0 6 rows_4447 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 0 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4447) cell_51
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4447
    intro row hRow
    have hMember : row∈rows_4445 := cover_4445 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4447
    intro row hRow
    have hMember : row∈rows_4446 := cover_4446 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4448 : List EndpointRow := (rows_4402.map (prependEndpoint 3)) ++ (rows_4403.map (prependEndpoint 3))

private theorem cover_4448 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 1 0 0 6 rows_4448 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 1 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4448) cell_52
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4448
    intro row hRow
    have hMember : row∈rows_4402 := cover_4402 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4448
    intro row hRow
    have hMember : row∈rows_4403 := cover_4403 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4449 : List EndpointRow := (rows_4408.map (prependEndpoint 8)) ++ (rows_4409.map (prependEndpoint 8))

private theorem cover_4449 :
    PlainNodeCoverage [14,6,14,9,4] [] 0 1 0 1 7 rows_4449 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 0 1 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4449) cell_53
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4449
    intro row hRow
    have hMember : row∈rows_4408 := cover_4408 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4449
    intro row hRow
    have hMember : row∈rows_4409 := cover_4409 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4450 : List EndpointRow := (rows_4448.map (prependEndpoint 8)) ++ (rows_4449.map (prependEndpoint 8))

private theorem cover_4450 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 0 0 1 7 rows_4450 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 0 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4450) cell_54
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4450
    intro row hRow
    have hMember : row∈rows_4448 := cover_4448 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4450
    intro row hRow
    have hMember : row∈rows_4449 := cover_4449 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4451 : List EndpointRow := (rows_4447.map (prependEndpoint 3)) ++ (rows_4450.map (prependEndpoint 3))

private theorem cover_4451 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 1 0 0 5 rows_4451 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4451) cell_55
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4451
    intro row hRow
    have hMember : row∈rows_4447 := cover_4447 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4451
    intro row hRow
    have hMember : row∈rows_4450 := cover_4450 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4452 : List EndpointRow := (rows_4436.map (prependEndpoint 13)) ++ (rows_4437.map (prependEndpoint 13))

private theorem cover_4452 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 0 1 0 7 rows_4452 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 0 1 0 7
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4452) cell_56
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4452
    intro row hRow
    have hMember : row∈rows_4436 := cover_4436 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4452
    intro row hRow
    have hMember : row∈rows_4437 := cover_4437 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4453 : List EndpointRow := (rows_4439.map (prependEndpoint 17)) ++ (rows_4440.map (prependEndpoint 17))

private theorem cover_4453 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 0 1 1 8 rows_4453 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 0 1 1 8
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4453) cell_57
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4453
    intro row hRow
    have hMember : row∈rows_4439 := cover_4439 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4453
    intro row hRow
    have hMember : row∈rows_4440 := cover_4440 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4454 : List EndpointRow := (rows_4452.map (prependEndpoint 13)) ++ (rows_4453.map (prependEndpoint 13))

private theorem cover_4454 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 1 1 0 5 rows_4454 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 1 1 0 5
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4454) cell_58
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4454
    intro row hRow
    have hMember : row∈rows_4452 := cover_4452 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4454
    intro row hRow
    have hMember : row∈rows_4453 := cover_4453 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4455 : List EndpointRow := (rows_4426.map (prependEndpoint 3)) ++ (rows_4427.map (prependEndpoint 3))

private theorem cover_4455 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 1 0 0 6 rows_4455 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 1 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4455) cell_59
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4455
    intro row hRow
    have hMember : row∈rows_4426 := cover_4426 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4455
    intro row hRow
    have hMember : row∈rows_4427 := cover_4427 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4456 : List EndpointRow := (rows_4432.map (prependEndpoint 7)) ++ (rows_4433.map (prependEndpoint 7))

private theorem cover_4456 :
    PlainNodeCoverage [14,6,14,9,4] [] 1 1 0 1 7 rows_4456 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,4] [] 1 1 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4456) cell_60
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4456
    intro row hRow
    have hMember : row∈rows_4432 := cover_4432 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4456
    intro row hRow
    have hMember : row∈rows_4433 := cover_4433 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4457 : List EndpointRow := (rows_4455.map (prependEndpoint 18)) ++ (rows_4456.map (prependEndpoint 18))

private theorem cover_4457 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 1 1 1 6 rows_4457 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 1 1 1 6
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4457) cell_61
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4457
    intro row hRow
    have hMember : row∈rows_4455 := cover_4455 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4457
    intro row hRow
    have hMember : row∈rows_4456 := cover_4456 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4458 : List EndpointRow := (rows_4454.map (prependEndpoint 7)) ++ (rows_4457.map (prependEndpoint 7))

private theorem cover_4458 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 1 0 1 6 rows_4458 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4458) cell_62
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4458
    intro row hRow
    have hMember : row∈rows_4454 := cover_4454 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4458
    intro row hRow
    have hMember : row∈rows_4457 := cover_4457 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4459 : List EndpointRow := (rows_4451.map (prependEndpoint 7)) ++ (rows_4458.map (prependEndpoint 7))

private theorem cover_4459 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 1 0 0 1 2 rows_4459 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 1 0 0 1 2
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4459) cell_63
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_4459
    intro row hRow
    have hMember : row∈rows_4451 := cover_4451 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_4459
    intro row hRow
    have hMember : row∈rows_4458 := cover_4458 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4460 : List EndpointRow := (rows_4444.map (prependEndpoint 10)) ++ (rows_4459.map (prependEndpoint 10))

private theorem cover_4460 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,4] [] 1 0 1 0 2 rows_4460 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,4] [] 1 0 1 0 2
    [(10,0,0),(10,0,1)] (fun row => row∈rows_4460) cell_64
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈rows_4460
    intro row hRow
    have hMember : row∈rows_4444 := cover_4444 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈rows_4460
    intro row hRow
    have hMember : row∈rows_4459 := cover_4459 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4461 : List EndpointRow := (rows_4428.map (prependEndpoint 13)) ++ (rows_4434.map (prependEndpoint 13))

private theorem cover_4461 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 0 1 0 6 rows_4461 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4461) cell_65
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4461
    intro row hRow
    have hMember : row∈rows_4428 := cover_4428 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4461
    intro row hRow
    have hMember : row∈rows_4434 := cover_4434 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4462 : List EndpointRow := (rows_4438.map (prependEndpoint 17)) ++ (rows_4441.map (prependEndpoint 17))

private theorem cover_4462 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 0 1 1 7 rows_4462 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4462) cell_66
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4462
    intro row hRow
    have hMember : row∈rows_4438 := cover_4438 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4462
    intro row hRow
    have hMember : row∈rows_4441 := cover_4441 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4463 : List EndpointRow := (rows_4461.map (prependEndpoint 12)) ++ (rows_4462.map (prependEndpoint 12))

private theorem cover_4463 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 0 1 0 6 rows_4463 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 0 1 0 6
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4463) cell_67
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4463
    intro row hRow
    have hMember : row∈rows_4461 := cover_4461 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4463
    intro row hRow
    have hMember : row∈rows_4462 := cover_4462 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4464 : List EndpointRow := (rows_4404.map (prependEndpoint 3)) ++ (rows_4410.map (prependEndpoint 3))

private theorem cover_4464 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 1 0 0 5 rows_4464 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4464) cell_68
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4464
    intro row hRow
    have hMember : row∈rows_4404 := cover_4404 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4464
    intro row hRow
    have hMember : row∈rows_4410 := cover_4410 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4465 : List EndpointRow := (rows_4414.map (prependEndpoint 7)) ++ (rows_4423.map (prependEndpoint 7))

private theorem cover_4465 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 1 1 0 1 6 rows_4465 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 1 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4465) cell_69
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4465
    intro row hRow
    have hMember : row∈rows_4414 := cover_4414 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4465
    intro row hRow
    have hMember : row∈rows_4423 := cover_4423 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4466 : List EndpointRow := (rows_4464.map (prependEndpoint 17)) ++ (rows_4465.map (prependEndpoint 17))

private theorem cover_4466 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 0 1 1 7 rows_4466 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 0 1 1 7
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4466) cell_70
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4466
    intro row hRow
    have hMember : row∈rows_4464 := cover_4464 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4466
    intro row hRow
    have hMember : row∈rows_4465 := cover_4465 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4467 : List EndpointRow := (rows_4463.map (prependEndpoint 12)) ++ (rows_4466.map (prependEndpoint 12))

private theorem cover_4467 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 1 1 1 0 0 rows_4467 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 1 1 1 0 0
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4467) cell_71
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4467
    intro row hRow
    have hMember : row∈rows_4463 := cover_4463 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4467
    intro row hRow
    have hMember : row∈rows_4466 := cover_4466 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4468 : List EndpointRow := (rows_4452.map (prependEndpoint 13)) ++ (rows_4453.map (prependEndpoint 13))

private theorem cover_4468 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 0 1 0 6 rows_4468 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 0 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4468) cell_72
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4468
    intro row hRow
    have hMember : row∈rows_4452 := cover_4452 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4468
    intro row hRow
    have hMember : row∈rows_4453 := cover_4453 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4469 : List EndpointRow := (rows_4455.map (prependEndpoint 18)) ++ (rows_4456.map (prependEndpoint 18))

private theorem cover_4469 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 0 1 1 7 rows_4469 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 0 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4469) cell_73
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4469
    intro row hRow
    have hMember : row∈rows_4455 := cover_4455 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4469
    intro row hRow
    have hMember : row∈rows_4456 := cover_4456 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4470 : List EndpointRow := (rows_4468.map (prependEndpoint 2)) ++ (rows_4469.map (prependEndpoint 2))

private theorem cover_4470 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 1 0 0 5 rows_4470 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 1 0 0 5
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4470) cell_74
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4470
    intro row hRow
    have hMember : row∈rows_4468 := cover_4468 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4470
    intro row hRow
    have hMember : row∈rows_4469 := cover_4469 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4471 : List EndpointRow := (rows_4445.map (prependEndpoint 3)) ++ (rows_4446.map (prependEndpoint 3))

private theorem cover_4471 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 1 0 0 5 rows_4471 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 1 0 0 5
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4471) cell_75
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4471
    intro row hRow
    have hMember : row∈rows_4445 := cover_4445 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4471
    intro row hRow
    have hMember : row∈rows_4446 := cover_4446 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4472 : List EndpointRow := (rows_4448.map (prependEndpoint 8)) ++ (rows_4449.map (prependEndpoint 8))

private theorem cover_4472 :
    PlainNodeCoverage [13,14,6,14,9,4] [] 0 1 0 1 6 rows_4472 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,4] [] 0 1 0 1 6
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4472) cell_76
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4472
    intro row hRow
    have hMember : row∈rows_4448 := cover_4448 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,4] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4472
    intro row hRow
    have hMember : row∈rows_4449 := cover_4449 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4473 : List EndpointRow := (rows_4471.map (prependEndpoint 7)) ++ (rows_4472.map (prependEndpoint 7))

private theorem cover_4473 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 1 0 1 6 rows_4473 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 1 0 1 6
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4473) cell_77
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_4473
    intro row hRow
    have hMember : row∈rows_4471 := cover_4471 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_4473
    intro row hRow
    have hMember : row∈rows_4472 := cover_4472 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4474 : List EndpointRow := (rows_4470.map (prependEndpoint 17)) ++ (rows_4473.map (prependEndpoint 17))

private theorem cover_4474 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 1 1 1 1 1 rows_4474 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 1 1 1 1 1
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4474) cell_78
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4474
    intro row hRow
    have hMember : row∈rows_4470 := cover_4470 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4474
    intro row hRow
    have hMember : row∈rows_4473 := cover_4473 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4475 : List EndpointRow := (rows_4467.map (prependEndpoint 14)) ++ (rows_4474.map (prependEndpoint 14))

private theorem cover_4475 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,4] [] 1 0 1 1 3 rows_4475 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,4] [] 1 0 1 1 3
    [(14,1,0),(14,1,1)] (fun row => row∈rows_4475) cell_79
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈rows_4475
    intro row hRow
    have hMember : row∈rows_4467 := cover_4467 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈rows_4475
    intro row hRow
    have hMember : row∈rows_4474 := cover_4474 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4476 : List EndpointRow := (rows_4460.map (prependEndpoint 10)) ++ (rows_4475.map (prependEndpoint 10))

private theorem cover_4476 :
    PlainNodeCoverage [3,3,7,12,13,14,6,14,9,4] [] 1 0 1 0 1 rows_4476 := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,14,9,4] [] 1 0 1 0 1
    [(10,1,0),(10,1,1)] (fun row => row∈rows_4476) cell_80
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,4] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_4476
    intro row hRow
    have hMember : row∈rows_4460 := cover_4460 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,4] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_4476
    intro row hRow
    have hMember : row∈rows_4475 := cover_4475 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4477 : List EndpointRow := (rows_4447.map (prependEndpoint 3)) ++ (rows_4450.map (prependEndpoint 3))

private theorem cover_4477 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 0 0 0 6 rows_4477 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4477) cell_81
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4477
    intro row hRow
    have hMember : row∈rows_4447 := cover_4447 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4477
    intro row hRow
    have hMember : row∈rows_4450 := cover_4450 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4478 : List EndpointRow := (rows_4454.map (prependEndpoint 7)) ++ (rows_4457.map (prependEndpoint 7))

private theorem cover_4478 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 0 0 1 7 rows_4478 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4478) cell_82
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4478
    intro row hRow
    have hMember : row∈rows_4454 := cover_4454 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4478
    intro row hRow
    have hMember : row∈rows_4457 := cover_4457 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4479 : List EndpointRow := (rows_4477.map (prependEndpoint 3)) ++ (rows_4478.map (prependEndpoint 3))

private theorem cover_4479 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 0 0 0 0 1 rows_4479 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 0 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4479) cell_83
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4479
    intro row hRow
    have hMember : row∈rows_4477 := cover_4477 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4479
    intro row hRow
    have hMember : row∈rows_4478 := cover_4478 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4480 : List EndpointRow := (rows_4411.map (prependEndpoint 13)) ++ (rows_4424.map (prependEndpoint 13))

private theorem cover_4480 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 1 1 0 5 rows_4480 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4480) cell_84
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4480
    intro row hRow
    have hMember : row∈rows_4411 := cover_4411 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4480
    intro row hRow
    have hMember : row∈rows_4424 := cover_4424 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4481 : List EndpointRow := (rows_4435.map (prependEndpoint 17)) ++ (rows_4442.map (prependEndpoint 17))

private theorem cover_4481 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 0 1 1 1 6 rows_4481 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4481) cell_85
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4481
    intro row hRow
    have hMember : row∈rows_4435 := cover_4435 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4481
    intro row hRow
    have hMember : row∈rows_4442 := cover_4442 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4482 : List EndpointRow := (rows_4480.map (prependEndpoint 7)) ++ (rows_4481.map (prependEndpoint 7))

private theorem cover_4482 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 0 0 0 1 2 rows_4482 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 0 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4482) cell_86
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4482
    intro row hRow
    have hMember : row∈rows_4480 := cover_4480 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4482
    intro row hRow
    have hMember : row∈rows_4481 := cover_4481 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4483 : List EndpointRow := (rows_4479.map (prependEndpoint 0)) ++ (rows_4482.map (prependEndpoint 0))

private theorem cover_4483 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,4] [] 1 1 0 0 1 rows_4483 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,4] [] 1 1 0 0 1
    [(0,0,0),(0,0,1)] (fun row => row∈rows_4483) cell_87
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈rows_4483
    intro row hRow
    have hMember : row∈rows_4479 := cover_4479 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈rows_4483
    intro row hRow
    have hMember : row∈rows_4482 := cover_4482 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4484 : List EndpointRow := (rows_4468.map (prependEndpoint 2)) ++ (rows_4469.map (prependEndpoint 2))

private theorem cover_4484 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 0 0 0 6 rows_4484 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4484) cell_88
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4484
    intro row hRow
    have hMember : row∈rows_4468 := cover_4468 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4484
    intro row hRow
    have hMember : row∈rows_4469 := cover_4469 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4485 : List EndpointRow := (rows_4471.map (prependEndpoint 7)) ++ (rows_4472.map (prependEndpoint 7))

private theorem cover_4485 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 0 0 1 7 rows_4485 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4485) cell_89
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_4485
    intro row hRow
    have hMember : row∈rows_4471 := cover_4471 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_4485
    intro row hRow
    have hMember : row∈rows_4472 := cover_4472 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4486 : List EndpointRow := (rows_4484.map (prependEndpoint 13)) ++ (rows_4485.map (prependEndpoint 13))

private theorem cover_4486 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 0 1 1 0 0 rows_4486 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 0 1 1 0 0
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4486) cell_90
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4486
    intro row hRow
    have hMember : row∈rows_4484 := cover_4484 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4486
    intro row hRow
    have hMember : row∈rows_4485 := cover_4485 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4487 : List EndpointRow := (rows_4461.map (prependEndpoint 12)) ++ (rows_4462.map (prependEndpoint 12))

private theorem cover_4487 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 1 1 0 5 rows_4487 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4487) cell_91
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4487
    intro row hRow
    have hMember : row∈rows_4461 := cover_4461 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4487
    intro row hRow
    have hMember : row∈rows_4462 := cover_4462 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4488 : List EndpointRow := (rows_4464.map (prependEndpoint 17)) ++ (rows_4465.map (prependEndpoint 17))

private theorem cover_4488 :
    PlainNodeCoverage [12,13,14,6,14,9,4] [] 1 1 1 1 6 rows_4488 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,4] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4488) cell_92
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4488
    intro row hRow
    have hMember : row∈rows_4464 := cover_4464 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,4] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4488
    intro row hRow
    have hMember : row∈rows_4465 := cover_4465 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4489 : List EndpointRow := (rows_4487.map (prependEndpoint 17)) ++ (rows_4488.map (prependEndpoint 17))

private theorem cover_4489 :
    PlainNodeCoverage [7,12,13,14,6,14,9,4] [] 0 1 1 1 1 rows_4489 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,4] [] 0 1 1 1 1
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4489) cell_93
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4489
    intro row hRow
    have hMember : row∈rows_4487 := cover_4487 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4489
    intro row hRow
    have hMember : row∈rows_4488 := cover_4488 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4490 : List EndpointRow := (rows_4486.map (prependEndpoint 4)) ++ (rows_4489.map (prependEndpoint 4))

private theorem cover_4490 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,4] [] 1 1 0 1 2 rows_4490 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,4] [] 1 1 0 1 2
    [(4,1,0),(4,1,1)] (fun row => row∈rows_4490) cell_94
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈rows_4490
    intro row hRow
    have hMember : row∈rows_4486 := cover_4486 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,4] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈rows_4490
    intro row hRow
    have hMember : row∈rows_4489 := cover_4489 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4491 : List EndpointRow := (rows_4483.map (prependEndpoint 15)) ++ (rows_4490.map (prependEndpoint 15))

private theorem cover_4491 :
    PlainNodeCoverage [3,3,7,12,13,14,6,14,9,4] [] 1 0 1 1 2 rows_4491 := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,14,9,4] [] 1 0 1 1 2
    [(15,0,0),(15,0,1)] (fun row => row∈rows_4491) cell_95
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,4] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈rows_4491
    intro row hRow
    have hMember : row∈rows_4483 := cover_4483 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,4] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈rows_4491
    intro row hRow
    have hMember : row∈rows_4490 := cover_4490 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_4476++rows_4491

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈invWithPorts savedTarget [] 1 1 1 → row∈memoRows := by
  apply inv_with_ports_cover savedTarget [] 1 1 1 (fun row => row∈memoRows)
  · intro row hRow
    exact List.mem_append.mpr (Or.inl (cover_4476 row hRow))
  · intro row hRow
    exact List.mem_append.mpr (Or.inr (cover_4491 row hRow))

theorem memo_terminal_filter_exact :
    memoRows.filter (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=savedOutputs := by
  decide

theorem saved_query567_memoized_coverage :
    FilteredEndpointCoverage [3,3,7,12,13,14,6,14,9,4] [] 1 1 1 4 savedOutputs := by
  intro row hRow hCheck
  have hFinite : row∈memoRows := memo_plain_cover row hRow
  have hFiltered : row∈memoRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [memo_terminal_filter_exact] at hFiltered
  exact hFiltered

#print axioms cover_0
#print axioms cover_1
#print axioms cover_2
#print axioms cover_3
#print axioms cover_138
#print axioms cover_139
#print axioms cover_140
#print axioms cover_141
#print axioms cover_142
#print axioms cover_143
#print axioms cover_144
#print axioms cover_145
#print axioms cover_714
#print axioms cover_715
#print axioms cover_719
#print axioms cover_720
#print axioms cover_725
#print axioms cover_726
#print axioms cover_730
#print axioms cover_731
#print axioms cover_4402
#print axioms cover_4403
#print axioms cover_4404
#print axioms cover_4405
#print axioms cover_4406
#print axioms cover_4407
#print axioms cover_4408
#print axioms cover_4409
#print axioms cover_4410
#print axioms cover_4411
#print axioms cover_4412
#print axioms cover_4413
#print axioms cover_4414
#print axioms cover_4415
#print axioms cover_4416
#print axioms cover_4417
#print axioms cover_4418
#print axioms cover_4419
#print axioms cover_4420
#print axioms cover_4421
#print axioms cover_4422
#print axioms cover_4423
#print axioms cover_4424
#print axioms cover_4425
#print axioms cover_4426
#print axioms cover_4427
#print axioms cover_4428
#print axioms cover_4429
#print axioms cover_4430
#print axioms cover_4431
#print axioms cover_4432
#print axioms cover_4433
#print axioms cover_4434
#print axioms cover_4435
#print axioms cover_4436
#print axioms cover_4437
#print axioms cover_4438
#print axioms cover_4439
#print axioms cover_4440
#print axioms cover_4441
#print axioms cover_4442
#print axioms cover_4443
#print axioms cover_4444
#print axioms cover_4445
#print axioms cover_4446
#print axioms cover_4447
#print axioms cover_4448
#print axioms cover_4449
#print axioms cover_4450
#print axioms cover_4451
#print axioms cover_4452
#print axioms cover_4453
#print axioms cover_4454
#print axioms cover_4455
#print axioms cover_4456
#print axioms cover_4457
#print axioms cover_4458
#print axioms cover_4459
#print axioms cover_4460
#print axioms cover_4461
#print axioms cover_4462
#print axioms cover_4463
#print axioms cover_4464
#print axioms cover_4465
#print axioms cover_4466
#print axioms cover_4467
#print axioms cover_4468
#print axioms cover_4469
#print axioms cover_4470
#print axioms cover_4471
#print axioms cover_4472
#print axioms cover_4473
#print axioms cover_4474
#print axioms cover_4475
#print axioms cover_4476
#print axioms cover_4477
#print axioms cover_4478
#print axioms cover_4479
#print axioms cover_4480
#print axioms cover_4481
#print axioms cover_4482
#print axioms cover_4483
#print axioms cover_4484
#print axioms cover_4485
#print axioms cover_4486
#print axioms cover_4487
#print axioms cover_4488
#print axioms cover_4489
#print axioms cover_4490
#print axioms cover_4491
#print axioms memo_plain_cover
#print axioms memo_terminal_filter_exact
#print axioms saved_query567_memoized_coverage

end Q3MemoizedFilteredQuery567
end UniformCapLeftTailDynamics
