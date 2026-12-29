import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original saved q5 query62 coverage.
All original edges, duplicate paths and endpoint coordinates are retained.
Both original image-carry roots are retained literally.
The finite Boolean cover is a new Lean obligation, not an executed diagnostic.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open Q7Query2174Cells01 Q7Query2174Cells02 Q7Query2174Cells03
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q5MemoizedFilteredQuery62

def savedTarget : List Nat := [8,13,12,11,12,11,9,11,9,2]
def savedOutputs : List EndpointRow := [([7,13,7,7,8,6,12,17,5,9],1,0),([7,13,7,7,8,6,12,17,5,14],1,0)]

private def rows_101 : List EndpointRow := [([],0,0)]

private theorem cover_101 :
    PlainNodeCoverage [] [] 1 1 0 0 9 rows_101 :=
  plain_node_nil [] 1 1 0 0 9 rows_101 List.mem_cons_self

private def rows_109 : List EndpointRow := [([],1,0)]

private theorem cover_109 :
    PlainNodeCoverage [] [] 0 1 1 0 9 rows_109 :=
  plain_node_nil [] 0 1 1 0 9 rows_109 List.mem_cons_self

private def rows_110 : List EndpointRow := [([],1,0)]

private theorem cover_110 :
    PlainNodeCoverage [] [] 1 1 1 0 9 rows_110 :=
  plain_node_nil [] 1 1 1 0 9 rows_110 List.mem_cons_self

private def rows_119 : List EndpointRow := [([],0,0)]

private theorem cover_119 :
    PlainNodeCoverage [] [] 0 1 0 0 9 rows_119 :=
  plain_node_nil [] 0 1 0 0 9 rows_119 List.mem_cons_self

private def rows_4097 : List EndpointRow := []

private theorem cover_4097 :
    PlainNodeCoverage [2] [] 1 0 0 0 3 rows_4097 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 0 0 0 3
    [] (fun row => row∈rows_4097) cell_102
  intro edge hEdge
  cases hEdge

private def rows_4098 : List EndpointRow := []

private theorem cover_4098 :
    PlainNodeCoverage [2] [] 1 0 0 1 4 rows_4098 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 0 0 1 4
    [] (fun row => row∈rows_4098) cell_103
  intro edge hEdge
  cases hEdge

private def rows_4100 : List EndpointRow := (rows_101.map (prependEndpoint 14))

private theorem cover_4100 :
    PlainNodeCoverage [2] [] 1 1 1 0 2 rows_4100 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 1 1 0 2
    [(14,0,0)] (fun row => row∈rows_4100) cell_104
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_4100
    intro row hRow
    have hMember : row∈rows_101 := cover_101 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_4101 : List EndpointRow := []

private theorem cover_4101 :
    PlainNodeCoverage [2] [] 1 1 1 1 3 rows_4101 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 1 1 1 3
    [] (fun row => row∈rows_4101) cell_105
  intro edge hEdge
  cases hEdge

private def rows_4104 : List EndpointRow := []

private theorem cover_4104 :
    PlainNodeCoverage [2] [] 0 0 0 0 3 rows_4104 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 0 0 0 3
    [] (fun row => row∈rows_4104) cell_106
  intro edge hEdge
  cases hEdge

private def rows_4105 : List EndpointRow := []

private theorem cover_4105 :
    PlainNodeCoverage [2] [] 0 0 0 1 4 rows_4105 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 0 0 1 4
    [] (fun row => row∈rows_4105) cell_107
  intro edge hEdge
  cases hEdge

private def rows_4107 : List EndpointRow := (rows_109.map (prependEndpoint 9)) ++ (rows_110.map (prependEndpoint 14))

private theorem cover_4107 :
    PlainNodeCoverage [2] [] 0 1 1 0 2 rows_4107 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 1 1 0 2
    [(9,1,0),(14,1,0)] (fun row => row∈rows_4107) cell_108
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_4107
    intro row hRow
    have hMember : row∈rows_109 := cover_109 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_4107
    intro row hRow
    have hMember : row∈rows_110 := cover_110 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4108 : List EndpointRow := []

private theorem cover_4108 :
    PlainNodeCoverage [2] [] 0 1 1 1 3 rows_4108 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 1 1 1 3
    [] (fun row => row∈rows_4108) cell_109
  intro edge hEdge
  cases hEdge

private def rows_4112 : List EndpointRow := []

private theorem cover_4112 :
    PlainNodeCoverage [2] [] 0 0 1 0 3 rows_4112 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 0 1 0 3
    [] (fun row => row∈rows_4112) cell_110
  intro edge hEdge
  cases hEdge

private def rows_4113 : List EndpointRow := []

private theorem cover_4113 :
    PlainNodeCoverage [2] [] 0 0 1 1 4 rows_4113 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 0 1 1 4
    [] (fun row => row∈rows_4113) cell_111
  intro edge hEdge
  cases hEdge

private def rows_4115 : List EndpointRow := (rows_109.map (prependEndpoint 4))

private theorem cover_4115 :
    PlainNodeCoverage [2] [] 0 1 0 0 2 rows_4115 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 1 0 0 2
    [(4,1,0)] (fun row => row∈rows_4115) cell_112
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_4115
    intro row hRow
    have hMember : row∈rows_109 := cover_109 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_4116 : List EndpointRow := []

private theorem cover_4116 :
    PlainNodeCoverage [2] [] 0 1 0 1 3 rows_4116 := by
  apply prefix_cons_cover_of_edges 2 [] [] 0 1 0 1 3
    [] (fun row => row∈rows_4116) cell_113
  intro edge hEdge
  cases hEdge

private def rows_4125 : List EndpointRow := []

private theorem cover_4125 :
    PlainNodeCoverage [2] [] 1 0 1 0 3 rows_4125 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 0 1 0 3
    [] (fun row => row∈rows_4125) cell_114
  intro edge hEdge
  cases hEdge

private def rows_4126 : List EndpointRow := []

private theorem cover_4126 :
    PlainNodeCoverage [2] [] 1 0 1 1 4 rows_4126 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 0 1 1 4
    [] (fun row => row∈rows_4126) cell_115
  intro edge hEdge
  cases hEdge

private def rows_4128 : List EndpointRow := (rows_119.map (prependEndpoint 4)) ++ (rows_101.map (prependEndpoint 9))

private theorem cover_4128 :
    PlainNodeCoverage [2] [] 1 1 0 0 2 rows_4128 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 1 0 0 2
    [(4,0,0),(9,0,0)] (fun row => row∈rows_4128) cell_116
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_4128
    intro row hRow
    have hMember : row∈rows_119 := cover_119 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_4128
    intro row hRow
    have hMember : row∈rows_101 := cover_101 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4129 : List EndpointRow := []

private theorem cover_4129 :
    PlainNodeCoverage [2] [] 1 1 0 1 3 rows_4129 := by
  apply prefix_cons_cover_of_edges 2 [] [] 1 1 0 1 3
    [] (fun row => row∈rows_4129) cell_117
  intro edge hEdge
  cases hEdge

private def rows_4864 : List EndpointRow := (rows_4125.map (prependEndpoint 11)) ++ (rows_4126.map (prependEndpoint 11))

private theorem cover_4864 :
    PlainNodeCoverage [9,2] [] 0 0 1 0 6 rows_4864 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 0 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4864) cell_118
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_4864
    intro row hRow
    have hMember : row∈rows_4125 := cover_4125 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_4864
    intro row hRow
    have hMember : row∈rows_4126 := cover_4126 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4865 : List EndpointRow := (rows_4128.map (prependEndpoint 16)) ++ (rows_4129.map (prependEndpoint 16))

private theorem cover_4865 :
    PlainNodeCoverage [9,2] [] 0 0 1 1 7 rows_4865 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 0 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_4865) cell_119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_4865
    intro row hRow
    have hMember : row∈rows_4128 := cover_4128 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_4865
    intro row hRow
    have hMember : row∈rows_4129 := cover_4129 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4866 : List EndpointRow := (rows_4864.map (prependEndpoint 2)) ++ (rows_4865.map (prependEndpoint 2))

private theorem cover_4866 :
    PlainNodeCoverage [11,9,2] [] 1 0 0 0 5 rows_4866 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4866) cell_120
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4866
    intro row hRow
    have hMember : row∈rows_4864 := cover_4864 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4866
    intro row hRow
    have hMember : row∈rows_4865 := cover_4865 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4867 : List EndpointRow := (rows_4112.map (prependEndpoint 1)) ++ (rows_4113.map (prependEndpoint 1))

private theorem cover_4867 :
    PlainNodeCoverage [9,2] [] 0 1 0 0 5 rows_4867 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 1 0 0 5
    [(1,1,0),(1,1,1)] (fun row => row∈rows_4867) cell_121
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_4867
    intro row hRow
    have hMember : row∈rows_4112 := cover_4112 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_4867
    intro row hRow
    have hMember : row∈rows_4113 := cover_4113 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4868 : List EndpointRow := (rows_4115.map (prependEndpoint 6)) ++ (rows_4116.map (prependEndpoint 6))

private theorem cover_4868 :
    PlainNodeCoverage [9,2] [] 0 1 0 1 6 rows_4868 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 1 0 1 6
    [(6,0,0),(6,0,1)] (fun row => row∈rows_4868) cell_122
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_4868
    intro row hRow
    have hMember : row∈rows_4115 := cover_4115 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_4868
    intro row hRow
    have hMember : row∈rows_4116 := cover_4116 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4869 : List EndpointRow := (rows_4867.map (prependEndpoint 7)) ++ (rows_4868.map (prependEndpoint 7))

private theorem cover_4869 :
    PlainNodeCoverage [11,9,2] [] 1 0 0 1 6 rows_4869 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4869) cell_123
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_4869
    intro row hRow
    have hMember : row∈rows_4867 := cover_4867 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_4869
    intro row hRow
    have hMember : row∈rows_4868 := cover_4868 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4870 : List EndpointRow := (rows_4866.map (prependEndpoint 12)) ++ (rows_4869.map (prependEndpoint 12))

private theorem cover_4870 :
    PlainNodeCoverage [9,11,9,2] [] 1 0 1 0 4 rows_4870 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 0 1 0 4
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4870) cell_124
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_4870
    intro row hRow
    have hMember : row∈rows_4866 := cover_4866 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_4870
    intro row hRow
    have hMember : row∈rows_4869 := cover_4869 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4871 : List EndpointRow := (rows_4097.map (prependEndpoint 11)) ++ (rows_4098.map (prependEndpoint 11))

private theorem cover_4871 :
    PlainNodeCoverage [9,2] [] 1 0 1 0 6 rows_4871 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 0 1 0 6
    [(11,0,0),(11,0,1)] (fun row => row∈rows_4871) cell_125
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_4871
    intro row hRow
    have hMember : row∈rows_4097 := cover_4097 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_4871
    intro row hRow
    have hMember : row∈rows_4098 := cover_4098 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4872 : List EndpointRow := (rows_4100.map (prependEndpoint 15)) ++ (rows_4101.map (prependEndpoint 15))

private theorem cover_4872 :
    PlainNodeCoverage [9,2] [] 1 0 1 1 7 rows_4872 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 0 1 1 7
    [(15,1,0),(15,1,1)] (fun row => row∈rows_4872) cell_126
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_4872
    intro row hRow
    have hMember : row∈rows_4100 := cover_4100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_4872
    intro row hRow
    have hMember : row∈rows_4101 := cover_4101 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4873 : List EndpointRow := (rows_4871.map (prependEndpoint 12)) ++ (rows_4872.map (prependEndpoint 12))

private theorem cover_4873 :
    PlainNodeCoverage [11,9,2] [] 1 1 1 0 4 rows_4873 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4873) cell_127
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4873
    intro row hRow
    have hMember : row∈rows_4871 := cover_4871 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4873
    intro row hRow
    have hMember : row∈rows_4872 := cover_4872 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4874 : List EndpointRow := (rows_4104.map (prependEndpoint 1)) ++ (rows_4105.map (prependEndpoint 1))

private theorem cover_4874 :
    PlainNodeCoverage [9,2] [] 1 1 0 0 5 rows_4874 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 1 0 0 5
    [(1,0,0),(1,0,1)] (fun row => row∈rows_4874) cell_128
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_4874
    intro row hRow
    have hMember : row∈rows_4104 := cover_4104 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_4874
    intro row hRow
    have hMember : row∈rows_4105 := cover_4105 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4875 : List EndpointRow := (rows_4107.map (prependEndpoint 5)) ++ (rows_4108.map (prependEndpoint 5))

private theorem cover_4875 :
    PlainNodeCoverage [9,2] [] 1 1 0 1 6 rows_4875 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 1 0 1 6
    [(5,1,0),(5,1,1)] (fun row => row∈rows_4875) cell_129
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_4875
    intro row hRow
    have hMember : row∈rows_4107 := cover_4107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_4875
    intro row hRow
    have hMember : row∈rows_4108 := cover_4108 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4876 : List EndpointRow := (rows_4874.map (prependEndpoint 17)) ++ (rows_4875.map (prependEndpoint 17))

private theorem cover_4876 :
    PlainNodeCoverage [11,9,2] [] 1 1 1 1 5 rows_4876 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4876) cell_130
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4876
    intro row hRow
    have hMember : row∈rows_4874 := cover_4874 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4876
    intro row hRow
    have hMember : row∈rows_4875 := cover_4875 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4877 : List EndpointRow := (rows_4873.map (prependEndpoint 16)) ++ (rows_4876.map (prependEndpoint 16))

private theorem cover_4877 :
    PlainNodeCoverage [9,11,9,2] [] 1 0 1 1 5 rows_4877 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 0 1 1 5
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4877) cell_131
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_4877
    intro row hRow
    have hMember : row∈rows_4873 := cover_4873 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_4877
    intro row hRow
    have hMember : row∈rows_4876 := cover_4876 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4878 : List EndpointRow := (rows_4870.map (prependEndpoint 11)) ++ (rows_4877.map (prependEndpoint 11))

private theorem cover_4878 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 0 1 0 7 rows_4878 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 0 1 0 7
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4878) cell_132
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_4878
    intro row hRow
    have hMember : row∈rows_4870 := cover_4870 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_4878
    intro row hRow
    have hMember : row∈rows_4877 := cover_4877 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4879 : List EndpointRow := (rows_4112.map (prependEndpoint 1)) ++ (rows_4113.map (prependEndpoint 1))

private theorem cover_4879 :
    PlainNodeCoverage [9,2] [] 0 0 0 0 6 rows_4879 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 0 0 0 6
    [(1,1,0),(1,1,1)] (fun row => row∈rows_4879) cell_133
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_4879
    intro row hRow
    have hMember : row∈rows_4112 := cover_4112 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_4879
    intro row hRow
    have hMember : row∈rows_4113 := cover_4113 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4880 : List EndpointRow := (rows_4115.map (prependEndpoint 6)) ++ (rows_4116.map (prependEndpoint 6))

private theorem cover_4880 :
    PlainNodeCoverage [9,2] [] 0 0 0 1 7 rows_4880 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 0 0 1 7
    [(6,0,0),(6,0,1)] (fun row => row∈rows_4880) cell_134
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_4880
    intro row hRow
    have hMember : row∈rows_4115 := cover_4115 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_4880
    intro row hRow
    have hMember : row∈rows_4116 := cover_4116 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4881 : List EndpointRow := (rows_4879.map (prependEndpoint 3)) ++ (rows_4880.map (prependEndpoint 3))

private theorem cover_4881 :
    PlainNodeCoverage [11,9,2] [] 0 0 0 0 5 rows_4881 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 0 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4881) cell_135
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4881
    intro row hRow
    have hMember : row∈rows_4879 := cover_4879 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4881
    intro row hRow
    have hMember : row∈rows_4880 := cover_4880 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4882 : List EndpointRow := (rows_4125.map (prependEndpoint 11)) ++ (rows_4126.map (prependEndpoint 11))

private theorem cover_4882 :
    PlainNodeCoverage [9,2] [] 0 1 1 0 5 rows_4882 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 1 1 0 5
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4882) cell_136
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_4882
    intro row hRow
    have hMember : row∈rows_4125 := cover_4125 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_4882
    intro row hRow
    have hMember : row∈rows_4126 := cover_4126 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4883 : List EndpointRow := (rows_4128.map (prependEndpoint 16)) ++ (rows_4129.map (prependEndpoint 16))

private theorem cover_4883 :
    PlainNodeCoverage [9,2] [] 0 1 1 1 6 rows_4883 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 0 1 1 1 6
    [(16,0,0),(16,0,1)] (fun row => row∈rows_4883) cell_137
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_4883
    intro row hRow
    have hMember : row∈rows_4128 := cover_4128 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_4883
    intro row hRow
    have hMember : row∈rows_4129 := cover_4129 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4884 : List EndpointRow := (rows_4882.map (prependEndpoint 7)) ++ (rows_4883.map (prependEndpoint 7))

private theorem cover_4884 :
    PlainNodeCoverage [11,9,2] [] 0 0 0 1 6 rows_4884 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4884) cell_138
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4884
    intro row hRow
    have hMember : row∈rows_4882 := cover_4882 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4884
    intro row hRow
    have hMember : row∈rows_4883 := cover_4883 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4885 : List EndpointRow := (rows_4881.map (prependEndpoint 2)) ++ (rows_4884.map (prependEndpoint 2))

private theorem cover_4885 :
    PlainNodeCoverage [9,11,9,2] [] 1 1 0 0 3 rows_4885 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 1 0 0 3
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4885) cell_139
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_4885
    intro row hRow
    have hMember : row∈rows_4881 := cover_4881 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_4885
    intro row hRow
    have hMember : row∈rows_4884 := cover_4884 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4886 : List EndpointRow := (rows_4104.map (prependEndpoint 1)) ++ (rows_4105.map (prependEndpoint 1))

private theorem cover_4886 :
    PlainNodeCoverage [9,2] [] 1 0 0 0 6 rows_4886 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 0 0 0 6
    [(1,0,0),(1,0,1)] (fun row => row∈rows_4886) cell_140
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_4886
    intro row hRow
    have hMember : row∈rows_4104 := cover_4104 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_4886
    intro row hRow
    have hMember : row∈rows_4105 := cover_4105 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4887 : List EndpointRow := (rows_4107.map (prependEndpoint 5)) ++ (rows_4108.map (prependEndpoint 5))

private theorem cover_4887 :
    PlainNodeCoverage [9,2] [] 1 0 0 1 7 rows_4887 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 0 0 1 7
    [(5,1,0),(5,1,1)] (fun row => row∈rows_4887) cell_141
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_4887
    intro row hRow
    have hMember : row∈rows_4107 := cover_4107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_4887
    intro row hRow
    have hMember : row∈rows_4108 := cover_4108 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4888 : List EndpointRow := (rows_4886.map (prependEndpoint 13)) ++ (rows_4887.map (prependEndpoint 13))

private theorem cover_4888 :
    PlainNodeCoverage [11,9,2] [] 0 1 1 0 4 rows_4888 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 1 1 0 4
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4888) cell_142
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4888
    intro row hRow
    have hMember : row∈rows_4886 := cover_4886 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4888
    intro row hRow
    have hMember : row∈rows_4887 := cover_4887 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4889 : List EndpointRow := (rows_4097.map (prependEndpoint 11)) ++ (rows_4098.map (prependEndpoint 11))

private theorem cover_4889 :
    PlainNodeCoverage [9,2] [] 1 1 1 0 5 rows_4889 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 1 1 0 5
    [(11,0,0),(11,0,1)] (fun row => row∈rows_4889) cell_143
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_4889
    intro row hRow
    have hMember : row∈rows_4097 := cover_4097 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_4889
    intro row hRow
    have hMember : row∈rows_4098 := cover_4098 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4890 : List EndpointRow := (rows_4100.map (prependEndpoint 15)) ++ (rows_4101.map (prependEndpoint 15))

private theorem cover_4890 :
    PlainNodeCoverage [9,2] [] 1 1 1 1 6 rows_4890 := by
  apply prefix_cons_cover_of_edges 9 [2] [] 1 1 1 1 6
    [(15,1,0),(15,1,1)] (fun row => row∈rows_4890) cell_144
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_4890
    intro row hRow
    have hMember : row∈rows_4100 := cover_4100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_4890
    intro row hRow
    have hMember : row∈rows_4101 := cover_4101 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4891 : List EndpointRow := (rows_4889.map (prependEndpoint 17)) ++ (rows_4890.map (prependEndpoint 17))

private theorem cover_4891 :
    PlainNodeCoverage [11,9,2] [] 0 1 1 1 5 rows_4891 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 1 1 1 5
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4891) cell_145
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4891
    intro row hRow
    have hMember : row∈rows_4889 := cover_4889 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4891
    intro row hRow
    have hMember : row∈rows_4890 := cover_4890 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4892 : List EndpointRow := (rows_4888.map (prependEndpoint 6)) ++ (rows_4891.map (prependEndpoint 6))

private theorem cover_4892 :
    PlainNodeCoverage [9,11,9,2] [] 1 1 0 1 4 rows_4892 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 1 0 1 4
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4892) cell_146
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_4892
    intro row hRow
    have hMember : row∈rows_4888 := cover_4888 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_4892
    intro row hRow
    have hMember : row∈rows_4891 := cover_4891 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4893 : List EndpointRow := (rows_4885.map (prependEndpoint 16)) ++ (rows_4892.map (prependEndpoint 16))

private theorem cover_4893 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 0 1 1 8 rows_4893 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 0 1 1 8
    [(16,0,0),(16,0,1)] (fun row => row∈rows_4893) cell_147
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_4893
    intro row hRow
    have hMember : row∈rows_4885 := cover_4885 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_4893
    intro row hRow
    have hMember : row∈rows_4892 := cover_4892 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4894 : List EndpointRow := (rows_4878.map (prependEndpoint 13)) ++ (rows_4893.map (prependEndpoint 13))

private theorem cover_4894 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 0 1 0 5 rows_4894 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 0 1 0 5
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4894) cell_148
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4894
    intro row hRow
    have hMember : row∈rows_4878 := cover_4878 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4894
    intro row hRow
    have hMember : row∈rows_4893 := cover_4893 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4895 : List EndpointRow := (rows_4871.map (prependEndpoint 12)) ++ (rows_4872.map (prependEndpoint 12))

private theorem cover_4895 :
    PlainNodeCoverage [11,9,2] [] 1 0 1 0 5 rows_4895 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4895) cell_149
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4895
    intro row hRow
    have hMember : row∈rows_4871 := cover_4871 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4895
    intro row hRow
    have hMember : row∈rows_4872 := cover_4872 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4896 : List EndpointRow := (rows_4874.map (prependEndpoint 17)) ++ (rows_4875.map (prependEndpoint 17))

private theorem cover_4896 :
    PlainNodeCoverage [11,9,2] [] 1 0 1 1 6 rows_4896 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4896) cell_150
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4896
    intro row hRow
    have hMember : row∈rows_4874 := cover_4874 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4896
    intro row hRow
    have hMember : row∈rows_4875 := cover_4875 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4897 : List EndpointRow := (rows_4895.map (prependEndpoint 12)) ++ (rows_4896.map (prependEndpoint 12))

private theorem cover_4897 :
    PlainNodeCoverage [9,11,9,2] [] 0 0 1 0 4 rows_4897 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 0 1 0 4
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4897) cell_151
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_4897
    intro row hRow
    have hMember : row∈rows_4895 := cover_4895 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_4897
    intro row hRow
    have hMember : row∈rows_4896 := cover_4896 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4898 : List EndpointRow := (rows_4864.map (prependEndpoint 2)) ++ (rows_4865.map (prependEndpoint 2))

private theorem cover_4898 :
    PlainNodeCoverage [11,9,2] [] 1 1 0 0 4 rows_4898 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4898) cell_152
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4898
    intro row hRow
    have hMember : row∈rows_4864 := cover_4864 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4898
    intro row hRow
    have hMember : row∈rows_4865 := cover_4865 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4899 : List EndpointRow := (rows_4867.map (prependEndpoint 7)) ++ (rows_4868.map (prependEndpoint 7))

private theorem cover_4899 :
    PlainNodeCoverage [11,9,2] [] 1 1 0 1 5 rows_4899 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4899) cell_153
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_4899
    intro row hRow
    have hMember : row∈rows_4867 := cover_4867 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_4899
    intro row hRow
    have hMember : row∈rows_4868 := cover_4868 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4900 : List EndpointRow := (rows_4898.map (prependEndpoint 17)) ++ (rows_4899.map (prependEndpoint 17))

private theorem cover_4900 :
    PlainNodeCoverage [9,11,9,2] [] 0 0 1 1 5 rows_4900 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 0 1 1 5
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4900) cell_154
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_4900
    intro row hRow
    have hMember : row∈rows_4898 := cover_4898 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_4900
    intro row hRow
    have hMember : row∈rows_4899 := cover_4899 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4901 : List EndpointRow := (rows_4897.map (prependEndpoint 1)) ++ (rows_4900.map (prependEndpoint 1))

private theorem cover_4901 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 1 0 0 6 rows_4901 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 1 0 0 6
    [(1,1,0),(1,1,1)] (fun row => row∈rows_4901) cell_155
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_4901
    intro row hRow
    have hMember : row∈rows_4897 := cover_4897 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_4901
    intro row hRow
    have hMember : row∈rows_4900 := cover_4900 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4902 : List EndpointRow := (rows_4886.map (prependEndpoint 13)) ++ (rows_4887.map (prependEndpoint 13))

private theorem cover_4902 :
    PlainNodeCoverage [11,9,2] [] 0 0 1 0 5 rows_4902 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4902) cell_156
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4902
    intro row hRow
    have hMember : row∈rows_4886 := cover_4886 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4902
    intro row hRow
    have hMember : row∈rows_4887 := cover_4887 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4903 : List EndpointRow := (rows_4889.map (prependEndpoint 17)) ++ (rows_4890.map (prependEndpoint 17))

private theorem cover_4903 :
    PlainNodeCoverage [11,9,2] [] 0 0 1 1 6 rows_4903 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4903) cell_157
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4903
    intro row hRow
    have hMember : row∈rows_4889 := cover_4889 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4903
    intro row hRow
    have hMember : row∈rows_4890 := cover_4890 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4904 : List EndpointRow := (rows_4902.map (prependEndpoint 2)) ++ (rows_4903.map (prependEndpoint 2))

private theorem cover_4904 :
    PlainNodeCoverage [9,11,9,2] [] 0 1 0 0 3 rows_4904 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 1 0 0 3
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4904) cell_158
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_4904
    intro row hRow
    have hMember : row∈rows_4902 := cover_4902 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_4904
    intro row hRow
    have hMember : row∈rows_4903 := cover_4903 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4905 : List EndpointRow := (rows_4879.map (prependEndpoint 3)) ++ (rows_4880.map (prependEndpoint 3))

private theorem cover_4905 :
    PlainNodeCoverage [11,9,2] [] 0 1 0 0 4 rows_4905 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 1 0 0 4
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4905) cell_159
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4905
    intro row hRow
    have hMember : row∈rows_4879 := cover_4879 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4905
    intro row hRow
    have hMember : row∈rows_4880 := cover_4880 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4906 : List EndpointRow := (rows_4882.map (prependEndpoint 7)) ++ (rows_4883.map (prependEndpoint 7))

private theorem cover_4906 :
    PlainNodeCoverage [11,9,2] [] 0 1 0 1 5 rows_4906 := by
  apply prefix_cons_cover_of_edges 11 [9,2] [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4906) cell_160
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4906
    intro row hRow
    have hMember : row∈rows_4882 := cover_4882 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4906
    intro row hRow
    have hMember : row∈rows_4883 := cover_4883 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4907 : List EndpointRow := (rows_4905.map (prependEndpoint 7)) ++ (rows_4906.map (prependEndpoint 7))

private theorem cover_4907 :
    PlainNodeCoverage [9,11,9,2] [] 0 1 0 1 4 rows_4907 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 1 0 1 4
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4907) cell_161
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_4907
    intro row hRow
    have hMember : row∈rows_4905 := cover_4905 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_4907
    intro row hRow
    have hMember : row∈rows_4906 := cover_4906 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4908 : List EndpointRow := (rows_4904.map (prependEndpoint 6)) ++ (rows_4907.map (prependEndpoint 6))

private theorem cover_4908 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 1 0 1 7 rows_4908 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 1 0 1 7
    [(6,0,0),(6,0,1)] (fun row => row∈rows_4908) cell_162
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_4908
    intro row hRow
    have hMember : row∈rows_4904 := cover_4904 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_4908
    intro row hRow
    have hMember : row∈rows_4907 := cover_4907 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4909 : List EndpointRow := (rows_4901.map (prependEndpoint 18)) ++ (rows_4908.map (prependEndpoint 18))

private theorem cover_4909 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 0 1 1 6 rows_4909 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 0 1 1 6
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4909) cell_163
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4909
    intro row hRow
    have hMember : row∈rows_4901 := cover_4901 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4909
    intro row hRow
    have hMember : row∈rows_4908 := cover_4908 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4910 : List EndpointRow := (rows_4894.map (prependEndpoint 2)) ++ (rows_4909.map (prependEndpoint 2))

private theorem cover_4910 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 0 0 0 6 rows_4910 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4910) cell_164
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_4910
    intro row hRow
    have hMember : row∈rows_4894 := cover_4894 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_4910
    intro row hRow
    have hMember : row∈rows_4909 := cover_4909 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4911 : List EndpointRow := (rows_4881.map (prependEndpoint 2)) ++ (rows_4884.map (prependEndpoint 2))

private theorem cover_4911 :
    PlainNodeCoverage [9,11,9,2] [] 1 0 0 0 4 rows_4911 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 0 0 0 4
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4911) cell_165
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_4911
    intro row hRow
    have hMember : row∈rows_4881 := cover_4881 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_4911
    intro row hRow
    have hMember : row∈rows_4884 := cover_4884 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4912 : List EndpointRow := (rows_4888.map (prependEndpoint 6)) ++ (rows_4891.map (prependEndpoint 6))

private theorem cover_4912 :
    PlainNodeCoverage [9,11,9,2] [] 1 0 0 1 5 rows_4912 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 0 0 1 5
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4912) cell_166
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_4912
    intro row hRow
    have hMember : row∈rows_4888 := cover_4888 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_4912
    intro row hRow
    have hMember : row∈rows_4891 := cover_4891 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4913 : List EndpointRow := (rows_4911.map (prependEndpoint 12)) ++ (rows_4912.map (prependEndpoint 12))

private theorem cover_4913 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 0 1 0 7 rows_4913 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 0 1 0 7
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4913) cell_167
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_4913
    intro row hRow
    have hMember : row∈rows_4911 := cover_4911 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_4913
    intro row hRow
    have hMember : row∈rows_4912 := cover_4912 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4914 : List EndpointRow := (rows_4866.map (prependEndpoint 12)) ++ (rows_4869.map (prependEndpoint 12))

private theorem cover_4914 :
    PlainNodeCoverage [9,11,9,2] [] 1 1 1 0 3 rows_4914 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 1 1 0 3
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4914) cell_168
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_4914
    intro row hRow
    have hMember : row∈rows_4866 := cover_4866 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_4914
    intro row hRow
    have hMember : row∈rows_4869 := cover_4869 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4915 : List EndpointRow := (rows_4873.map (prependEndpoint 16)) ++ (rows_4876.map (prependEndpoint 16))

private theorem cover_4915 :
    PlainNodeCoverage [9,11,9,2] [] 1 1 1 1 4 rows_4915 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 1 1 1 1 4
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4915) cell_169
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_4915
    intro row hRow
    have hMember : row∈rows_4873 := cover_4873 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_4915
    intro row hRow
    have hMember : row∈rows_4876 := cover_4876 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4916 : List EndpointRow := (rows_4914.map (prependEndpoint 16)) ++ (rows_4915.map (prependEndpoint 16))

private theorem cover_4916 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 0 1 1 8 rows_4916 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 0 1 1 8
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4916) cell_170
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_4916
    intro row hRow
    have hMember : row∈rows_4914 := cover_4914 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_4916
    intro row hRow
    have hMember : row∈rows_4915 := cover_4915 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4917 : List EndpointRow := (rows_4913.map (prependEndpoint 3)) ++ (rows_4916.map (prependEndpoint 3))

private theorem cover_4917 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 1 0 0 4 rows_4917 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 1 0 0 4
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4917) cell_171
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4917
    intro row hRow
    have hMember : row∈rows_4913 := cover_4913 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4917
    intro row hRow
    have hMember : row∈rows_4916 := cover_4916 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4918 : List EndpointRow := (rows_4902.map (prependEndpoint 2)) ++ (rows_4903.map (prependEndpoint 2))

private theorem cover_4918 :
    PlainNodeCoverage [9,11,9,2] [] 0 0 0 0 4 rows_4918 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 0 0 0 4
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4918) cell_172
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_4918
    intro row hRow
    have hMember : row∈rows_4902 := cover_4902 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_4918
    intro row hRow
    have hMember : row∈rows_4903 := cover_4903 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4919 : List EndpointRow := (rows_4905.map (prependEndpoint 7)) ++ (rows_4906.map (prependEndpoint 7))

private theorem cover_4919 :
    PlainNodeCoverage [9,11,9,2] [] 0 0 0 1 5 rows_4919 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 0 0 1 5
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4919) cell_173
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_4919
    intro row hRow
    have hMember : row∈rows_4905 := cover_4905 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_4919
    intro row hRow
    have hMember : row∈rows_4906 := cover_4906 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4920 : List EndpointRow := (rows_4918.map (prependEndpoint 2)) ++ (rows_4919.map (prependEndpoint 2))

private theorem cover_4920 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 1 0 0 6 rows_4920 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 1 0 0 6
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4920) cell_174
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_4920
    intro row hRow
    have hMember : row∈rows_4918 := cover_4918 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_4920
    intro row hRow
    have hMember : row∈rows_4919 := cover_4919 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4921 : List EndpointRow := (rows_4895.map (prependEndpoint 12)) ++ (rows_4896.map (prependEndpoint 12))

private theorem cover_4921 :
    PlainNodeCoverage [9,11,9,2] [] 0 1 1 0 3 rows_4921 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 1 1 0 3
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4921) cell_175
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_4921
    intro row hRow
    have hMember : row∈rows_4895 := cover_4895 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_4921
    intro row hRow
    have hMember : row∈rows_4896 := cover_4896 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4922 : List EndpointRow := (rows_4898.map (prependEndpoint 17)) ++ (rows_4899.map (prependEndpoint 17))

private theorem cover_4922 :
    PlainNodeCoverage [9,11,9,2] [] 0 1 1 1 4 rows_4922 := by
  apply prefix_cons_cover_of_edges 9 [11,9,2] [] 0 1 1 1 4
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4922) cell_176
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_4922
    intro row hRow
    have hMember : row∈rows_4898 := cover_4898 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,2] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_4922
    intro row hRow
    have hMember : row∈rows_4899 := cover_4899 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4923 : List EndpointRow := (rows_4921.map (prependEndpoint 6)) ++ (rows_4922.map (prependEndpoint 6))

private theorem cover_4923 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 1 0 1 7 rows_4923 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 1 0 1 7
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4923) cell_177
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_4923
    intro row hRow
    have hMember : row∈rows_4921 := cover_4921 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_4923
    intro row hRow
    have hMember : row∈rows_4922 := cover_4922 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4924 : List EndpointRow := (rows_4920.map (prependEndpoint 8)) ++ (rows_4923.map (prependEndpoint 8))

private theorem cover_4924 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 1 0 1 5 rows_4924 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 1 0 1 5
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4924) cell_178
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4924
    intro row hRow
    have hMember : row∈rows_4920 := cover_4920 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4924
    intro row hRow
    have hMember : row∈rows_4923 := cover_4923 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4925 : List EndpointRow := (rows_4917.map (prependEndpoint 7)) ++ (rows_4924.map (prependEndpoint 7))

private theorem cover_4925 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 0 0 1 7 rows_4925 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4925) cell_179
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_4925
    intro row hRow
    have hMember : row∈rows_4917 := cover_4917 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_4925
    intro row hRow
    have hMember : row∈rows_4924 := cover_4924 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4926 : List EndpointRow := (rows_4910.map (prependEndpoint 3)) ++ (rows_4925.map (prependEndpoint 3))

private theorem cover_4926 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 0 0 0 0 6 rows_4926 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4926) cell_180
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4926
    intro row hRow
    have hMember : row∈rows_4910 := cover_4910 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4926
    intro row hRow
    have hMember : row∈rows_4925 := cover_4925 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4927 : List EndpointRow := (rows_4897.map (prependEndpoint 1)) ++ (rows_4900.map (prependEndpoint 1))

private theorem cover_4927 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 0 0 0 7 rows_4927 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 0 0 0 7
    [(1,1,0),(1,1,1)] (fun row => row∈rows_4927) cell_181
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_4927
    intro row hRow
    have hMember : row∈rows_4897 := cover_4897 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_4927
    intro row hRow
    have hMember : row∈rows_4900 := cover_4900 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4928 : List EndpointRow := (rows_4904.map (prependEndpoint 6)) ++ (rows_4907.map (prependEndpoint 6))

private theorem cover_4928 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 0 0 1 8 rows_4928 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 0 0 1 8
    [(6,0,0),(6,0,1)] (fun row => row∈rows_4928) cell_182
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_4928
    intro row hRow
    have hMember : row∈rows_4904 := cover_4904 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_4928
    intro row hRow
    have hMember : row∈rows_4907 := cover_4907 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4929 : List EndpointRow := (rows_4927.map (prependEndpoint 13)) ++ (rows_4928.map (prependEndpoint 13))

private theorem cover_4929 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 0 1 0 5 rows_4929 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 0 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4929) cell_183
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4929
    intro row hRow
    have hMember : row∈rows_4927 := cover_4927 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4929
    intro row hRow
    have hMember : row∈rows_4928 := cover_4928 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4930 : List EndpointRow := (rows_4870.map (prependEndpoint 11)) ++ (rows_4877.map (prependEndpoint 11))

private theorem cover_4930 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 1 1 0 6 rows_4930 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 1 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_4930) cell_184
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_4930
    intro row hRow
    have hMember : row∈rows_4870 := cover_4870 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_4930
    intro row hRow
    have hMember : row∈rows_4877 := cover_4877 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4931 : List EndpointRow := (rows_4885.map (prependEndpoint 16)) ++ (rows_4892.map (prependEndpoint 16))

private theorem cover_4931 :
    PlainNodeCoverage [11,9,11,9,2] [] 1 1 1 1 7 rows_4931 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 1 1 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_4931) cell_185
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_4931
    intro row hRow
    have hMember : row∈rows_4885 := cover_4885 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_4931
    intro row hRow
    have hMember : row∈rows_4892 := cover_4892 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4932 : List EndpointRow := (rows_4930.map (prependEndpoint 17)) ++ (rows_4931.map (prependEndpoint 17))

private theorem cover_4932 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 0 1 1 6 rows_4932 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 0 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4932) cell_186
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4932
    intro row hRow
    have hMember : row∈rows_4930 := cover_4930 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4932
    intro row hRow
    have hMember : row∈rows_4931 := cover_4931 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4933 : List EndpointRow := (rows_4929.map (prependEndpoint 12)) ++ (rows_4932.map (prependEndpoint 12))

private theorem cover_4933 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 1 1 0 5 rows_4933 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4933) cell_187
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_4933
    intro row hRow
    have hMember : row∈rows_4929 := cover_4929 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_4933
    intro row hRow
    have hMember : row∈rows_4932 := cover_4932 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4934 : List EndpointRow := (rows_4918.map (prependEndpoint 2)) ++ (rows_4919.map (prependEndpoint 2))

private theorem cover_4934 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 0 0 0 7 rows_4934 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 0 0 0 7
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4934) cell_188
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_4934
    intro row hRow
    have hMember : row∈rows_4918 := cover_4918 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_4934
    intro row hRow
    have hMember : row∈rows_4919 := cover_4919 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4935 : List EndpointRow := (rows_4921.map (prependEndpoint 6)) ++ (rows_4922.map (prependEndpoint 6))

private theorem cover_4935 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 0 0 1 8 rows_4935 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 0 0 1 8
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4935) cell_189
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_4935
    intro row hRow
    have hMember : row∈rows_4921 := cover_4921 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_4935
    intro row hRow
    have hMember : row∈rows_4922 := cover_4922 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4936 : List EndpointRow := (rows_4934.map (prependEndpoint 3)) ++ (rows_4935.map (prependEndpoint 3))

private theorem cover_4936 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 1 0 0 4 rows_4936 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 1 0 0 4
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4936) cell_190
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4936
    intro row hRow
    have hMember : row∈rows_4934 := cover_4934 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4936
    intro row hRow
    have hMember : row∈rows_4935 := cover_4935 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4937 : List EndpointRow := (rows_4911.map (prependEndpoint 12)) ++ (rows_4912.map (prependEndpoint 12))

private theorem cover_4937 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 1 1 0 6 rows_4937 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 1 1 0 6
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4937) cell_191
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_4937
    intro row hRow
    have hMember : row∈rows_4911 := cover_4911 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_4937
    intro row hRow
    have hMember : row∈rows_4912 := cover_4912 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4938 : List EndpointRow := (rows_4914.map (prependEndpoint 16)) ++ (rows_4915.map (prependEndpoint 16))

private theorem cover_4938 :
    PlainNodeCoverage [11,9,11,9,2] [] 0 1 1 1 7 rows_4938 := by
  apply prefix_cons_cover_of_edges 11 [9,11,9,2] [] 0 1 1 1 7
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4938) cell_192
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_4938
    intro row hRow
    have hMember : row∈rows_4914 := cover_4914 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,11,9,2] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_4938
    intro row hRow
    have hMember : row∈rows_4915 := cover_4915 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4939 : List EndpointRow := (rows_4937.map (prependEndpoint 7)) ++ (rows_4938.map (prependEndpoint 7))

private theorem cover_4939 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 1 0 1 5 rows_4939 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 1 0 1 5
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4939) cell_193
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4939
    intro row hRow
    have hMember : row∈rows_4937 := cover_4937 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4939
    intro row hRow
    have hMember : row∈rows_4938 := cover_4938 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4940 : List EndpointRow := (rows_4936.map (prependEndpoint 17)) ++ (rows_4939.map (prependEndpoint 17))

private theorem cover_4940 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 1 1 1 6 rows_4940 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4940) cell_194
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_4940
    intro row hRow
    have hMember : row∈rows_4936 := cover_4936 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_4940
    intro row hRow
    have hMember : row∈rows_4939 := cover_4939 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4941 : List EndpointRow := (rows_4933.map (prependEndpoint 7)) ++ (rows_4940.map (prependEndpoint 7))

private theorem cover_4941 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 0 0 0 1 7 rows_4941 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4941) cell_195
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4941
    intro row hRow
    have hMember : row∈rows_4933 := cover_4933 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4941
    intro row hRow
    have hMember : row∈rows_4940 := cover_4940 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4942 : List EndpointRow := (rows_4926.map (prependEndpoint 3)) ++ (rows_4941.map (prependEndpoint 3))

private theorem cover_4942 :
    PlainNodeCoverage [13,12,11,12,11,9,11,9,2] [] 0 0 0 0 7 rows_4942 := by
  apply prefix_cons_cover_of_edges 13 [12,11,12,11,9,11,9,2] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4942) cell_196
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_4942
    intro row hRow
    have hMember : row∈rows_4926 := cover_4926 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_4942
    intro row hRow
    have hMember : row∈rows_4941 := cover_4941 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4943 : List EndpointRow := (rows_4913.map (prependEndpoint 3)) ++ (rows_4916.map (prependEndpoint 3))

private theorem cover_4943 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 0 0 0 5 rows_4943 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 0 0 0 5
    [(3,1,0),(3,1,1)] (fun row => row∈rows_4943) cell_197
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_4943
    intro row hRow
    have hMember : row∈rows_4913 := cover_4913 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_4943
    intro row hRow
    have hMember : row∈rows_4916 := cover_4916 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4944 : List EndpointRow := (rows_4920.map (prependEndpoint 8)) ++ (rows_4923.map (prependEndpoint 8))

private theorem cover_4944 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 0 0 1 6 rows_4944 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 0 0 1 6
    [(8,0,0),(8,0,1)] (fun row => row∈rows_4944) cell_198
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_4944
    intro row hRow
    have hMember : row∈rows_4920 := cover_4920 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_4944
    intro row hRow
    have hMember : row∈rows_4923 := cover_4923 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4945 : List EndpointRow := (rows_4943.map (prependEndpoint 2)) ++ (rows_4944.map (prependEndpoint 2))

private theorem cover_4945 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 0 0 0 6 rows_4945 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 0 0 0 6
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4945) cell_199
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_4945
    intro row hRow
    have hMember : row∈rows_4943 := cover_4943 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_4945
    intro row hRow
    have hMember : row∈rows_4944 := cover_4944 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4946 : List EndpointRow := (rows_4878.map (prependEndpoint 13)) ++ (rows_4893.map (prependEndpoint 13))

private theorem cover_4946 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 1 1 0 4 rows_4946 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 1 1 0 4
    [(13,1,0),(13,1,1)] (fun row => row∈rows_4946) cell_200
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_4946
    intro row hRow
    have hMember : row∈rows_4878 := cover_4878 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_4946
    intro row hRow
    have hMember : row∈rows_4893 := cover_4893 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4947 : List EndpointRow := (rows_4901.map (prependEndpoint 18)) ++ (rows_4908.map (prependEndpoint 18))

private theorem cover_4947 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 0 1 1 1 5 rows_4947 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 0 1 1 1 5
    [(18,0,0),(18,0,1)] (fun row => row∈rows_4947) cell_201
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_4947
    intro row hRow
    have hMember : row∈rows_4901 := cover_4901 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_4947
    intro row hRow
    have hMember : row∈rows_4908 := cover_4908 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4948 : List EndpointRow := (rows_4946.map (prependEndpoint 6)) ++ (rows_4947.map (prependEndpoint 6))

private theorem cover_4948 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 0 0 1 7 rows_4948 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 0 0 1 7
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4948) cell_202
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_4948
    intro row hRow
    have hMember : row∈rows_4946 := cover_4946 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_4948
    intro row hRow
    have hMember : row∈rows_4947 := cover_4947 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4949 : List EndpointRow := (rows_4945.map (prependEndpoint 13)) ++ (rows_4948.map (prependEndpoint 13))

private theorem cover_4949 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 0 1 1 0 5 rows_4949 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4949) cell_203
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4949
    intro row hRow
    have hMember : row∈rows_4945 := cover_4945 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4949
    intro row hRow
    have hMember : row∈rows_4948 := cover_4948 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4950 : List EndpointRow := (rows_4934.map (prependEndpoint 3)) ++ (rows_4935.map (prependEndpoint 3))

private theorem cover_4950 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 0 0 0 5 rows_4950 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 0 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4950) cell_204
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4950
    intro row hRow
    have hMember : row∈rows_4934 := cover_4934 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4950
    intro row hRow
    have hMember : row∈rows_4935 := cover_4935 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4951 : List EndpointRow := (rows_4937.map (prependEndpoint 7)) ++ (rows_4938.map (prependEndpoint 7))

private theorem cover_4951 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 0 0 1 6 rows_4951 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 0 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4951) cell_205
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4951
    intro row hRow
    have hMember : row∈rows_4937 := cover_4937 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4951
    intro row hRow
    have hMember : row∈rows_4938 := cover_4938 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4952 : List EndpointRow := (rows_4950.map (prependEndpoint 12)) ++ (rows_4951.map (prependEndpoint 12))

private theorem cover_4952 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 1 1 0 5 rows_4952 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4952) cell_206
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_4952
    intro row hRow
    have hMember : row∈rows_4950 := cover_4950 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_4952
    intro row hRow
    have hMember : row∈rows_4951 := cover_4951 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4953 : List EndpointRow := (rows_4927.map (prependEndpoint 13)) ++ (rows_4928.map (prependEndpoint 13))

private theorem cover_4953 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 1 1 0 4 rows_4953 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 1 1 0 4
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4953) cell_207
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_4953
    intro row hRow
    have hMember : row∈rows_4927 := cover_4927 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_4953
    intro row hRow
    have hMember : row∈rows_4928 := cover_4928 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4954 : List EndpointRow := (rows_4930.map (prependEndpoint 17)) ++ (rows_4931.map (prependEndpoint 17))

private theorem cover_4954 :
    PlainNodeCoverage [12,11,9,11,9,2] [] 1 1 1 1 5 rows_4954 := by
  apply prefix_cons_cover_of_edges 12 [11,9,11,9,2] [] 1 1 1 1 5
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4954) cell_208
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_4954
    intro row hRow
    have hMember : row∈rows_4930 := cover_4930 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,9,11,9,2] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_4954
    intro row hRow
    have hMember : row∈rows_4931 := cover_4931 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4955 : List EndpointRow := (rows_4953.map (prependEndpoint 16)) ++ (rows_4954.map (prependEndpoint 16))

private theorem cover_4955 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 1 1 1 6 rows_4955 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4955) cell_209
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_4955
    intro row hRow
    have hMember : row∈rows_4953 := cover_4953 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_4955
    intro row hRow
    have hMember : row∈rows_4954 := cover_4954 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4956 : List EndpointRow := (rows_4952.map (prependEndpoint 17)) ++ (rows_4955.map (prependEndpoint 17))

private theorem cover_4956 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 0 1 1 1 6 rows_4956 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4956) cell_210
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4956
    intro row hRow
    have hMember : row∈rows_4952 := cover_4952 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4956
    intro row hRow
    have hMember : row∈rows_4955 := cover_4955 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4957 : List EndpointRow := (rows_4949.map (prependEndpoint 7)) ++ (rows_4956.map (prependEndpoint 7))

private theorem cover_4957 :
    PlainNodeCoverage [13,12,11,12,11,9,11,9,2] [] 0 0 0 1 8 rows_4957 := by
  apply prefix_cons_cover_of_edges 13 [12,11,12,11,9,11,9,2] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4957) cell_211
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_4957
    intro row hRow
    have hMember : row∈rows_4949 := cover_4949 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_4957
    intro row hRow
    have hMember : row∈rows_4956 := cover_4956 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4958 : List EndpointRow := (rows_4942.map (prependEndpoint 3)) ++ (rows_4957.map (prependEndpoint 3))

private theorem cover_4958 :
    PlainNodeCoverage [8,13,12,11,12,11,9,11,9,2] [] 1 0 0 0 1 rows_4958 := by
  apply prefix_cons_cover_of_edges 8 [13,12,11,12,11,9,11,9,2] [] 1 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈rows_4958) cell_212
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,11,12,11,9,11,9,2] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_4958
    intro row hRow
    have hMember : row∈rows_4942 := cover_4942 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,11,12,11,9,11,9,2] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_4958
    intro row hRow
    have hMember : row∈rows_4957 := cover_4957 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4959 : List EndpointRow := (rows_4929.map (prependEndpoint 12)) ++ (rows_4932.map (prependEndpoint 12))

private theorem cover_4959 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 0 1 0 6 rows_4959 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4959) cell_213
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_4959
    intro row hRow
    have hMember : row∈rows_4929 := cover_4929 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_4959
    intro row hRow
    have hMember : row∈rows_4932 := cover_4932 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4960 : List EndpointRow := (rows_4936.map (prependEndpoint 17)) ++ (rows_4939.map (prependEndpoint 17))

private theorem cover_4960 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 0 1 1 7 rows_4960 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4960) cell_214
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_4960
    intro row hRow
    have hMember : row∈rows_4936 := cover_4936 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_4960
    intro row hRow
    have hMember : row∈rows_4939 := cover_4939 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4961 : List EndpointRow := (rows_4959.map (prependEndpoint 2)) ++ (rows_4960.map (prependEndpoint 2))

private theorem cover_4961 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 1 0 0 0 6 rows_4961 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4961) cell_215
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_4961
    intro row hRow
    have hMember : row∈rows_4959 := cover_4959 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_4961
    intro row hRow
    have hMember : row∈rows_4960 := cover_4960 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4962 : List EndpointRow := (rows_4894.map (prependEndpoint 2)) ++ (rows_4909.map (prependEndpoint 2))

private theorem cover_4962 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 1 0 0 5 rows_4962 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun row => row∈rows_4962) cell_216
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_4962
    intro row hRow
    have hMember : row∈rows_4894 := cover_4894 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_4962
    intro row hRow
    have hMember : row∈rows_4909 := cover_4909 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4963 : List EndpointRow := (rows_4917.map (prependEndpoint 7)) ++ (rows_4924.map (prependEndpoint 7))

private theorem cover_4963 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 0 1 0 1 6 rows_4963 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4963) cell_217
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_4963
    intro row hRow
    have hMember : row∈rows_4917 := cover_4917 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_4963
    intro row hRow
    have hMember : row∈rows_4924 := cover_4924 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4964 : List EndpointRow := (rows_4962.map (prependEndpoint 7)) ++ (rows_4963.map (prependEndpoint 7))

private theorem cover_4964 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 1 0 0 1 7 rows_4964 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_4964) cell_218
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_4964
    intro row hRow
    have hMember : row∈rows_4962 := cover_4962 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_4964
    intro row hRow
    have hMember : row∈rows_4963 := cover_4963 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4965 : List EndpointRow := (rows_4961.map (prependEndpoint 13)) ++ (rows_4964.map (prependEndpoint 13))

private theorem cover_4965 :
    PlainNodeCoverage [13,12,11,12,11,9,11,9,2] [] 0 1 1 0 6 rows_4965 := by
  apply prefix_cons_cover_of_edges 13 [12,11,12,11,9,11,9,2] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_4965) cell_219
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_4965
    intro row hRow
    have hMember : row∈rows_4961 := cover_4961 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_4965
    intro row hRow
    have hMember : row∈rows_4964 := cover_4964 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4966 : List EndpointRow := (rows_4950.map (prependEndpoint 12)) ++ (rows_4951.map (prependEndpoint 12))

private theorem cover_4966 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 0 1 0 6 rows_4966 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 0 1 0 6
    [(12,0,0),(12,0,1)] (fun row => row∈rows_4966) cell_220
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_4966
    intro row hRow
    have hMember : row∈rows_4950 := cover_4950 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_4966
    intro row hRow
    have hMember : row∈rows_4951 := cover_4951 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4967 : List EndpointRow := (rows_4953.map (prependEndpoint 16)) ++ (rows_4954.map (prependEndpoint 16))

private theorem cover_4967 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 0 1 1 7 rows_4967 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 0 1 1 7
    [(16,1,0),(16,1,1)] (fun row => row∈rows_4967) cell_221
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_4967
    intro row hRow
    have hMember : row∈rows_4953 := cover_4953 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_4967
    intro row hRow
    have hMember : row∈rows_4954 := cover_4954 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4968 : List EndpointRow := (rows_4966.map (prependEndpoint 12)) ++ (rows_4967.map (prependEndpoint 12))

private theorem cover_4968 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 1 1 1 0 5 rows_4968 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_4968) cell_222
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_4968
    intro row hRow
    have hMember : row∈rows_4966 := cover_4966 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_4968
    intro row hRow
    have hMember : row∈rows_4967 := cover_4967 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4969 : List EndpointRow := (rows_4943.map (prependEndpoint 2)) ++ (rows_4944.map (prependEndpoint 2))

private theorem cover_4969 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 1 0 0 5 rows_4969 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 1 0 0 5
    [(2,0,0),(2,0,1)] (fun row => row∈rows_4969) cell_223
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_4969
    intro row hRow
    have hMember : row∈rows_4943 := cover_4943 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_4969
    intro row hRow
    have hMember : row∈rows_4944 := cover_4944 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4970 : List EndpointRow := (rows_4946.map (prependEndpoint 6)) ++ (rows_4947.map (prependEndpoint 6))

private theorem cover_4970 :
    PlainNodeCoverage [11,12,11,9,11,9,2] [] 1 1 0 1 6 rows_4970 := by
  apply prefix_cons_cover_of_edges 11 [12,11,9,11,9,2] [] 1 1 0 1 6
    [(6,1,0),(6,1,1)] (fun row => row∈rows_4970) cell_224
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_4970
    intro row hRow
    have hMember : row∈rows_4946 := cover_4946 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,9,11,9,2] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_4970
    intro row hRow
    have hMember : row∈rows_4947 := cover_4947 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4971 : List EndpointRow := (rows_4969.map (prependEndpoint 17)) ++ (rows_4970.map (prependEndpoint 17))

private theorem cover_4971 :
    PlainNodeCoverage [12,11,12,11,9,11,9,2] [] 1 1 1 1 6 rows_4971 := by
  apply prefix_cons_cover_of_edges 12 [11,12,11,9,11,9,2] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_4971) cell_225
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_4971
    intro row hRow
    have hMember : row∈rows_4969 := cover_4969 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,12,11,9,11,9,2] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_4971
    intro row hRow
    have hMember : row∈rows_4970 := cover_4970 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4972 : List EndpointRow := (rows_4968.map (prependEndpoint 17)) ++ (rows_4971.map (prependEndpoint 17))

private theorem cover_4972 :
    PlainNodeCoverage [13,12,11,12,11,9,11,9,2] [] 0 1 1 1 7 rows_4972 := by
  apply prefix_cons_cover_of_edges 13 [12,11,12,11,9,11,9,2] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_4972) cell_226
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_4972
    intro row hRow
    have hMember : row∈rows_4968 := cover_4968 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,11,12,11,9,11,9,2] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_4972
    intro row hRow
    have hMember : row∈rows_4971 := cover_4971 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4973 : List EndpointRow := (rows_4965.map (prependEndpoint 7)) ++ (rows_4972.map (prependEndpoint 7))

private theorem cover_4973 :
    PlainNodeCoverage [8,13,12,11,12,11,9,11,9,2] [] 1 0 0 1 2 rows_4973 := by
  apply prefix_cons_cover_of_edges 8 [13,12,11,12,11,9,11,9,2] [] 1 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈rows_4973) cell_227
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,11,12,11,9,11,9,2] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_4973
    intro row hRow
    have hMember : row∈rows_4965 := cover_4965 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,11,12,11,9,11,9,2] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_4973
    intro row hRow
    have hMember : row∈rows_4972 := cover_4972 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_4958++rows_4973

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈invWithPorts savedTarget [] 1 0 1 → row∈memoRows := by
  apply inv_with_ports_cover savedTarget [] 1 0 1 (fun row => row∈memoRows)
  · intro row hRow
    exact List.mem_append.mpr (Or.inl (cover_4958 row hRow))
  · intro row hRow
    exact List.mem_append.mpr (Or.inr (cover_4973 row hRow))

theorem memo_terminal_cover_all :
    memoRows.all (fun row => if terminal16ExactPrefixPossible row.1 1 row.2.1=true
      then decide (row∈savedOutputs) else true)=true := by
  decide

theorem saved_query62_memoized_coverage :
    FilteredEndpointCoverage [8,13,12,11,12,11,9,11,9,2] [] 1 0 1 1 savedOutputs := by
  intro row hRow hCheck
  have hFinite : row∈memoRows := memo_plain_cover row hRow
  have hDecision := (List.all_eq_true.mp memo_terminal_cover_all) row hFinite
  rw [if_pos hCheck] at hDecision
  exact of_decide_eq_true hDecision

#print axioms cover_101
#print axioms cover_109
#print axioms cover_110
#print axioms cover_119
#print axioms cover_4097
#print axioms cover_4098
#print axioms cover_4100
#print axioms cover_4101
#print axioms cover_4104
#print axioms cover_4105
#print axioms cover_4107
#print axioms cover_4108
#print axioms cover_4112
#print axioms cover_4113
#print axioms cover_4115
#print axioms cover_4116
#print axioms cover_4125
#print axioms cover_4126
#print axioms cover_4128
#print axioms cover_4129
#print axioms cover_4864
#print axioms cover_4865
#print axioms cover_4866
#print axioms cover_4867
#print axioms cover_4868
#print axioms cover_4869
#print axioms cover_4870
#print axioms cover_4871
#print axioms cover_4872
#print axioms cover_4873
#print axioms cover_4874
#print axioms cover_4875
#print axioms cover_4876
#print axioms cover_4877
#print axioms cover_4878
#print axioms cover_4879
#print axioms cover_4880
#print axioms cover_4881
#print axioms cover_4882
#print axioms cover_4883
#print axioms cover_4884
#print axioms cover_4885
#print axioms cover_4886
#print axioms cover_4887
#print axioms cover_4888
#print axioms cover_4889
#print axioms cover_4890
#print axioms cover_4891
#print axioms cover_4892
#print axioms cover_4893
#print axioms cover_4894
#print axioms cover_4895
#print axioms cover_4896
#print axioms cover_4897
#print axioms cover_4898
#print axioms cover_4899
#print axioms cover_4900
#print axioms cover_4901
#print axioms cover_4902
#print axioms cover_4903
#print axioms cover_4904
#print axioms cover_4905
#print axioms cover_4906
#print axioms cover_4907
#print axioms cover_4908
#print axioms cover_4909
#print axioms cover_4910
#print axioms cover_4911
#print axioms cover_4912
#print axioms cover_4913
#print axioms cover_4914
#print axioms cover_4915
#print axioms cover_4916
#print axioms cover_4917
#print axioms cover_4918
#print axioms cover_4919
#print axioms cover_4920
#print axioms cover_4921
#print axioms cover_4922
#print axioms cover_4923
#print axioms cover_4924
#print axioms cover_4925
#print axioms cover_4926
#print axioms cover_4927
#print axioms cover_4928
#print axioms cover_4929
#print axioms cover_4930
#print axioms cover_4931
#print axioms cover_4932
#print axioms cover_4933
#print axioms cover_4934
#print axioms cover_4935
#print axioms cover_4936
#print axioms cover_4937
#print axioms cover_4938
#print axioms cover_4939
#print axioms cover_4940
#print axioms cover_4941
#print axioms cover_4942
#print axioms cover_4943
#print axioms cover_4944
#print axioms cover_4945
#print axioms cover_4946
#print axioms cover_4947
#print axioms cover_4948
#print axioms cover_4949
#print axioms cover_4950
#print axioms cover_4951
#print axioms cover_4952
#print axioms cover_4953
#print axioms cover_4954
#print axioms cover_4955
#print axioms cover_4956
#print axioms cover_4957
#print axioms cover_4958
#print axioms cover_4959
#print axioms cover_4960
#print axioms cover_4961
#print axioms cover_4962
#print axioms cover_4963
#print axioms cover_4964
#print axioms cover_4965
#print axioms cover_4966
#print axioms cover_4967
#print axioms cover_4968
#print axioms cover_4969
#print axioms cover_4970
#print axioms cover_4971
#print axioms cover_4972
#print axioms cover_4973
#print axioms memo_plain_cover
#print axioms memo_terminal_cover_all
#print axioms saved_query62_memoized_coverage

end Q5MemoizedFilteredQuery62
end UniformCapLeftTailDynamics
