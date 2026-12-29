import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFiltered1035Cells
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q3 query1470 coverage from saved child records.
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
namespace Q3MemoizedFilteredQuery1470

def savedTarget : List Nat := [3,3,7,12,13,14,6,14,9,9]
def savedOutputs : List EndpointRow := []

private def rows_60 : List EndpointRow := [([],1,0)]

private theorem cover_60 :
    PlainNodeCoverage [] [] 0 1 1 0 3 rows_60 :=
  plain_node_nil [] 0 1 1 0 3 rows_60 List.mem_cons_self

private def rows_61 : List EndpointRow := [([],1,1)]

private theorem cover_61 :
    PlainNodeCoverage [] [] 0 1 1 1 4 rows_61 :=
  plain_node_nil [] 0 1 1 1 4 rows_61 List.mem_cons_self

private def rows_62 : List EndpointRow := [([],0,0)]

private theorem cover_62 :
    PlainNodeCoverage [] [] 0 1 0 0 3 rows_62 :=
  plain_node_nil [] 0 1 0 0 3 rows_62 List.mem_cons_self

private def rows_63 : List EndpointRow := [([],0,1)]

private theorem cover_63 :
    PlainNodeCoverage [] [] 0 1 0 1 4 rows_63 :=
  plain_node_nil [] 0 1 0 1 4 rows_63 List.mem_cons_self

private def rows_64 : List EndpointRow := [([],1,0)]

private theorem cover_64 :
    PlainNodeCoverage [] [] 1 1 1 0 3 rows_64 :=
  plain_node_nil [] 1 1 1 0 3 rows_64 List.mem_cons_self

private def rows_65 : List EndpointRow := [([],1,1)]

private theorem cover_65 :
    PlainNodeCoverage [] [] 1 1 1 1 4 rows_65 :=
  plain_node_nil [] 1 1 1 1 4 rows_65 List.mem_cons_self

private def rows_66 : List EndpointRow := [([],0,0)]

private theorem cover_66 :
    PlainNodeCoverage [] [] 1 1 0 0 3 rows_66 :=
  plain_node_nil [] 1 1 0 0 3 rows_66 List.mem_cons_self

private def rows_67 : List EndpointRow := [([],0,1)]

private theorem cover_67 :
    PlainNodeCoverage [] [] 1 1 0 1 4 rows_67 :=
  plain_node_nil [] 1 1 0 1 4 rows_67 List.mem_cons_self

private def rows_68 : List EndpointRow := [([],0,0)]

private theorem cover_68 :
    PlainNodeCoverage [] [] 0 0 0 0 4 rows_68 :=
  plain_node_nil [] 0 0 0 0 4 rows_68 List.mem_cons_self

private def rows_69 : List EndpointRow := [([],0,1)]

private theorem cover_69 :
    PlainNodeCoverage [] [] 0 0 0 1 5 rows_69 :=
  plain_node_nil [] 0 0 0 1 5 rows_69 List.mem_cons_self

private def rows_70 : List EndpointRow := [([],1,0)]

private theorem cover_70 :
    PlainNodeCoverage [] [] 1 0 1 0 4 rows_70 :=
  plain_node_nil [] 1 0 1 0 4 rows_70 List.mem_cons_self

private def rows_71 : List EndpointRow := [([],1,1)]

private theorem cover_71 :
    PlainNodeCoverage [] [] 1 0 1 1 5 rows_71 :=
  plain_node_nil [] 1 0 1 1 5 rows_71 List.mem_cons_self

private def rows_74 : List EndpointRow := [([],1,0)]

private theorem cover_74 :
    PlainNodeCoverage [] [] 0 0 1 0 4 rows_74 :=
  plain_node_nil [] 0 0 1 0 4 rows_74 List.mem_cons_self

private def rows_75 : List EndpointRow := [([],1,1)]

private theorem cover_75 :
    PlainNodeCoverage [] [] 0 0 1 1 5 rows_75 :=
  plain_node_nil [] 0 0 1 1 5 rows_75 List.mem_cons_self

private def rows_88 : List EndpointRow := [([],0,0)]

private theorem cover_88 :
    PlainNodeCoverage [] [] 1 0 0 0 4 rows_88 :=
  plain_node_nil [] 1 0 0 0 4 rows_88 List.mem_cons_self

private def rows_89 : List EndpointRow := [([],0,1)]

private theorem cover_89 :
    PlainNodeCoverage [] [] 1 0 0 1 5 rows_89 :=
  plain_node_nil [] 1 0 0 1 5 rows_89 List.mem_cons_self

private def rows_8917 : List EndpointRow := (rows_88.map (prependEndpoint 12)) ++ (rows_89.map (prependEndpoint 12))

private theorem cover_8917 :
    PlainNodeCoverage [9] [] 0 0 1 0 5 rows_8917 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 0 1 0 5
    [(12,0,0),(12,0,1)] (fun row => row∈rows_8917) cell_120
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_8917
    intro row hRow
    have hMember : row∈rows_88 := cover_88 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_8917
    intro row hRow
    have hMember : row∈rows_89 := cover_89 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8918 : List EndpointRow := (rows_64.map (prependEndpoint 16)) ++ (rows_65.map (prependEndpoint 16))

private theorem cover_8918 :
    PlainNodeCoverage [9] [] 0 0 1 1 6 rows_8918 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 0 1 1 6
    [(16,1,0),(16,1,1)] (fun row => row∈rows_8918) cell_121
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_8918
    intro row hRow
    have hMember : row∈rows_64 := cover_64 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_8918
    intro row hRow
    have hMember : row∈rows_65 := cover_65 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8920 : List EndpointRow := (rows_68.map (prependEndpoint 2)) ++ (rows_69.map (prependEndpoint 2))

private theorem cover_8920 :
    PlainNodeCoverage [9] [] 0 1 0 0 4 rows_8920 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 1 0 0 4
    [(2,0,0),(2,0,1)] (fun row => row∈rows_8920) cell_122
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_8920
    intro row hRow
    have hMember : row∈rows_68 := cover_68 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_8920
    intro row hRow
    have hMember : row∈rows_69 := cover_69 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8921 : List EndpointRow := (rows_60.map (prependEndpoint 6)) ++ (rows_61.map (prependEndpoint 6))

private theorem cover_8921 :
    PlainNodeCoverage [9] [] 0 1 0 1 5 rows_8921 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 1 0 1 5
    [(6,1,0),(6,1,1)] (fun row => row∈rows_8921) cell_123
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_8921
    intro row hRow
    have hMember : row∈rows_60 := cover_60 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_8921
    intro row hRow
    have hMember : row∈rows_61 := cover_61 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8926 : List EndpointRow := (rows_68.map (prependEndpoint 2)) ++ (rows_69.map (prependEndpoint 2))

private theorem cover_8926 :
    PlainNodeCoverage [9] [] 0 0 0 0 5 rows_8926 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 0 0 0 5
    [(2,0,0),(2,0,1)] (fun row => row∈rows_8926) cell_124
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_8926
    intro row hRow
    have hMember : row∈rows_68 := cover_68 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_8926
    intro row hRow
    have hMember : row∈rows_69 := cover_69 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8927 : List EndpointRow := (rows_60.map (prependEndpoint 6)) ++ (rows_61.map (prependEndpoint 6))

private theorem cover_8927 :
    PlainNodeCoverage [9] [] 0 0 0 1 6 rows_8927 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 0 0 1 6
    [(6,1,0),(6,1,1)] (fun row => row∈rows_8927) cell_125
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_8927
    intro row hRow
    have hMember : row∈rows_60 := cover_60 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_8927
    intro row hRow
    have hMember : row∈rows_61 := cover_61 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8929 : List EndpointRow := (rows_88.map (prependEndpoint 12)) ++ (rows_89.map (prependEndpoint 12))

private theorem cover_8929 :
    PlainNodeCoverage [9] [] 0 1 1 0 4 rows_8929 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 1 1 0 4
    [(12,0,0),(12,0,1)] (fun row => row∈rows_8929) cell_126
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_8929
    intro row hRow
    have hMember : row∈rows_88 := cover_88 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_8929
    intro row hRow
    have hMember : row∈rows_89 := cover_89 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8930 : List EndpointRow := (rows_64.map (prependEndpoint 16)) ++ (rows_65.map (prependEndpoint 16))

private theorem cover_8930 :
    PlainNodeCoverage [9] [] 0 1 1 1 5 rows_8930 := by
  apply prefix_cons_cover_of_edges 9 [] [] 0 1 1 1 5
    [(16,1,0),(16,1,1)] (fun row => row∈rows_8930) cell_127
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_8930
    intro row hRow
    have hMember : row∈rows_64 := cover_64 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_8930
    intro row hRow
    have hMember : row∈rows_65 := cover_65 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8933 : List EndpointRow := (rows_74.map (prependEndpoint 1)) ++ (rows_75.map (prependEndpoint 1))

private theorem cover_8933 :
    PlainNodeCoverage [9] [] 1 1 0 0 4 rows_8933 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 1 0 0 4
    [(1,1,0),(1,1,1)] (fun row => row∈rows_8933) cell_128
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_8933
    intro row hRow
    have hMember : row∈rows_74 := cover_74 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_8933
    intro row hRow
    have hMember : row∈rows_75 := cover_75 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8934 : List EndpointRow := (rows_62.map (prependEndpoint 6)) ++ (rows_63.map (prependEndpoint 6))

private theorem cover_8934 :
    PlainNodeCoverage [9] [] 1 1 0 1 5 rows_8934 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 1 0 1 5
    [(6,0,0),(6,0,1)] (fun row => row∈rows_8934) cell_129
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_8934
    intro row hRow
    have hMember : row∈rows_62 := cover_62 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_8934
    intro row hRow
    have hMember : row∈rows_63 := cover_63 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8936 : List EndpointRow := (rows_70.map (prependEndpoint 11)) ++ (rows_71.map (prependEndpoint 11))

private theorem cover_8936 :
    PlainNodeCoverage [9] [] 1 1 1 0 4 rows_8936 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 1 1 0 4
    [(11,1,0),(11,1,1)] (fun row => row∈rows_8936) cell_130
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_8936
    intro row hRow
    have hMember : row∈rows_70 := cover_70 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_8936
    intro row hRow
    have hMember : row∈rows_71 := cover_71 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8937 : List EndpointRow := (rows_66.map (prependEndpoint 16)) ++ (rows_67.map (prependEndpoint 16))

private theorem cover_8937 :
    PlainNodeCoverage [9] [] 1 1 1 1 5 rows_8937 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 1 1 1 5
    [(16,0,0),(16,0,1)] (fun row => row∈rows_8937) cell_131
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_8937
    intro row hRow
    have hMember : row∈rows_66 := cover_66 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_8937
    intro row hRow
    have hMember : row∈rows_67 := cover_67 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8945 : List EndpointRow := (rows_74.map (prependEndpoint 1)) ++ (rows_75.map (prependEndpoint 1))

private theorem cover_8945 :
    PlainNodeCoverage [9] [] 1 0 0 0 5 rows_8945 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 0 0 0 5
    [(1,1,0),(1,1,1)] (fun row => row∈rows_8945) cell_132
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_8945
    intro row hRow
    have hMember : row∈rows_74 := cover_74 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_8945
    intro row hRow
    have hMember : row∈rows_75 := cover_75 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_8946 : List EndpointRow := (rows_62.map (prependEndpoint 6)) ++ (rows_63.map (prependEndpoint 6))

private theorem cover_8946 :
    PlainNodeCoverage [9] [] 1 0 0 1 6 rows_8946 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 0 0 1 6
    [(6,0,0),(6,0,1)] (fun row => row∈rows_8946) cell_133
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_8946
    intro row hRow
    have hMember : row∈rows_62 := cover_62 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_8946
    intro row hRow
    have hMember : row∈rows_63 := cover_63 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_10237 : List EndpointRow := (rows_70.map (prependEndpoint 11)) ++ (rows_71.map (prependEndpoint 11))

private theorem cover_10237 :
    PlainNodeCoverage [9] [] 1 0 1 0 5 rows_10237 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 0 1 0 5
    [(11,1,0),(11,1,1)] (fun row => row∈rows_10237) cell_134
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_10237
    intro row hRow
    have hMember : row∈rows_70 := cover_70 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_10237
    intro row hRow
    have hMember : row∈rows_71 := cover_71 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_10238 : List EndpointRow := (rows_66.map (prependEndpoint 16)) ++ (rows_67.map (prependEndpoint 16))

private theorem cover_10238 :
    PlainNodeCoverage [9] [] 1 0 1 1 6 rows_10238 := by
  apply prefix_cons_cover_of_edges 9 [] [] 1 0 1 1 6
    [(16,0,0),(16,0,1)] (fun row => row∈rows_10238) cell_135
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_10238
    intro row hRow
    have hMember : row∈rows_66 := cover_66 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_10238
    intro row hRow
    have hMember : row∈rows_67 := cover_67 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16204 : List EndpointRow := []

private theorem cover_16204 :
    PlainNodeCoverage [6,14,9,9] [] 0 0 1 0 7 rows_16204 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 0 1 0 7
    [] (fun row => row∈rows_16204) cell_14
  intro edge hEdge
  cases hEdge

private def rows_16205 : List EndpointRow := []

private theorem cover_16205 :
    PlainNodeCoverage [6,14,9,9] [] 0 0 1 1 8 rows_16205 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 0 1 1 8
    [] (fun row => row∈rows_16205) cell_15
  intro edge hEdge
  cases hEdge

private def rows_16206 : List EndpointRow := (rows_16204.map (prependEndpoint 3)) ++ (rows_16205.map (prependEndpoint 3))

private theorem cover_16206 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 0 0 0 7 rows_16206 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 0 0 0 7
    [(3,1,0),(3,1,1)] (fun row => row∈rows_16206) cell_16
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_16206
    intro row hRow
    have hMember : row∈rows_16204 := cover_16204 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_16206
    intro row hRow
    have hMember : row∈rows_16205 := cover_16205 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16207 : List EndpointRow := (rows_8926.map (prependEndpoint 2)) ++ (rows_8927.map (prependEndpoint 2))

private theorem cover_16207 :
    PlainNodeCoverage [9,9] [] 1 0 0 0 4 rows_16207 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 1 0 0 0 4
    [(2,0,0),(2,0,1)] (fun row => row∈rows_16207) cell_112
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_16207
    intro row hRow
    have hMember : row∈rows_8926 := cover_8926 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_16207
    intro row hRow
    have hMember : row∈rows_8927 := cover_8927 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16208 : List EndpointRow := (rows_8929.map (prependEndpoint 6)) ++ (rows_8930.map (prependEndpoint 6))

private theorem cover_16208 :
    PlainNodeCoverage [9,9] [] 1 0 0 1 5 rows_16208 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 1 0 0 1 5
    [(6,1,0),(6,1,1)] (fun row => row∈rows_16208) cell_113
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_16208
    intro row hRow
    have hMember : row∈rows_8929 := cover_8929 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_16208
    intro row hRow
    have hMember : row∈rows_8930 := cover_8930 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16209 : List EndpointRow := (rows_16207.map (prependEndpoint 12)) ++ (rows_16208.map (prependEndpoint 12))

private theorem cover_16209 :
    PlainNodeCoverage [14,9,9] [] 0 1 1 0 9 rows_16209 := by
  apply prefix_cons_cover_of_edges 14 [9,9] [] 0 1 1 0 9
    [(12,0,0),(12,0,1)] (fun row => row∈rows_16209) cell_17
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_16209
    intro row hRow
    have hMember : row∈rows_16207 := cover_16207 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_16209
    intro row hRow
    have hMember : row∈rows_16208 := cover_16208 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16210 : List EndpointRow := (rows_16209.map (prependEndpoint 4))

private theorem cover_16210 :
    PlainNodeCoverage [6,14,9,9] [] 0 1 0 0 6 rows_16210 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 1 0 0 6
    [(4,1,0)] (fun row => row∈rows_16210) cell_18
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,9] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_16210
    intro row hRow
    have hMember : row∈rows_16209 := cover_16209 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_16211 : List EndpointRow := []

private theorem cover_16211 :
    PlainNodeCoverage [6,14,9,9] [] 0 1 0 1 7 rows_16211 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 1 0 1 7
    [] (fun row => row∈rows_16211) cell_19
  intro edge hEdge
  cases hEdge

private def rows_16212 : List EndpointRow := (rows_16210.map (prependEndpoint 8)) ++ (rows_16211.map (prependEndpoint 8))

private theorem cover_16212 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 0 0 1 8 rows_16212 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 0 0 1 8
    [(8,0,0),(8,0,1)] (fun row => row∈rows_16212) cell_20
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_16212
    intro row hRow
    have hMember : row∈rows_16210 := cover_16210 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_16212
    intro row hRow
    have hMember : row∈rows_16211 := cover_16211 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16213 : List EndpointRow := (rows_16206.map (prependEndpoint 3)) ++ (rows_16212.map (prependEndpoint 3))

private theorem cover_16213 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 0 0 0 6 rows_16213 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_16213) cell_21
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_16213
    intro row hRow
    have hMember : row∈rows_16206 := cover_16206 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_16213
    intro row hRow
    have hMember : row∈rows_16212 := cover_16212 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16214 : List EndpointRow := []

private theorem cover_16214 :
    PlainNodeCoverage [6,14,9,9] [] 1 0 1 0 7 rows_16214 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 0 1 0 7
    [] (fun row => row∈rows_16214) cell_22
  intro edge hEdge
  cases hEdge

private def rows_16215 : List EndpointRow := []

private theorem cover_16215 :
    PlainNodeCoverage [6,14,9,9] [] 1 0 1 1 8 rows_16215 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 0 1 1 8
    [] (fun row => row∈rows_16215) cell_23
  intro edge hEdge
  cases hEdge

private def rows_16216 : List EndpointRow := (rows_16214.map (prependEndpoint 13)) ++ (rows_16215.map (prependEndpoint 13))

private theorem cover_16216 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 1 1 0 6 rows_16216 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 1 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈rows_16216) cell_24
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_16216
    intro row hRow
    have hMember : row∈rows_16214 := cover_16214 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_16216
    intro row hRow
    have hMember : row∈rows_16215 := cover_16215 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16217 : List EndpointRow := (rows_8917.map (prependEndpoint 2)) ++ (rows_8918.map (prependEndpoint 2))

private theorem cover_16217 :
    PlainNodeCoverage [9,9] [] 0 0 0 0 4 rows_16217 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 0 0 0 0 4
    [(2,1,0),(2,1,1)] (fun row => row∈rows_16217) cell_114
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_16217
    intro row hRow
    have hMember : row∈rows_8917 := cover_8917 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_16217
    intro row hRow
    have hMember : row∈rows_8918 := cover_8918 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16218 : List EndpointRow := (rows_8920.map (prependEndpoint 7)) ++ (rows_8921.map (prependEndpoint 7))

private theorem cover_16218 :
    PlainNodeCoverage [9,9] [] 0 0 0 1 5 rows_16218 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 0 0 0 1 5
    [(7,0,0),(7,0,1)] (fun row => row∈rows_16218) cell_115
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_16218
    intro row hRow
    have hMember : row∈rows_8920 := cover_8920 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_16218
    intro row hRow
    have hMember : row∈rows_8921 := cover_8921 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16219 : List EndpointRow := (rows_16217.map (prependEndpoint 2)) ++ (rows_16218.map (prependEndpoint 2))

private theorem cover_16219 :
    PlainNodeCoverage [14,9,9] [] 0 1 0 0 9 rows_16219 := by
  apply prefix_cons_cover_of_edges 14 [9,9] [] 0 1 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_16219) cell_25
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_16219
    intro row hRow
    have hMember : row∈rows_16217 := cover_16217 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_16219
    intro row hRow
    have hMember : row∈rows_16218 := cover_16218 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16220 : List EndpointRow := (rows_10237.map (prependEndpoint 12)) ++ (rows_10238.map (prependEndpoint 12))

private theorem cover_16220 :
    PlainNodeCoverage [9,9] [] 0 0 1 0 4 rows_16220 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 0 0 1 0 4
    [(12,1,0),(12,1,1)] (fun row => row∈rows_16220) cell_116
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_16220
    intro row hRow
    have hMember : row∈rows_10237 := cover_10237 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_16220
    intro row hRow
    have hMember : row∈rows_10238 := cover_10238 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16221 : List EndpointRow := (rows_8933.map (prependEndpoint 17)) ++ (rows_8934.map (prependEndpoint 17))

private theorem cover_16221 :
    PlainNodeCoverage [9,9] [] 0 0 1 1 5 rows_16221 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 0 0 1 1 5
    [(17,0,0),(17,0,1)] (fun row => row∈rows_16221) cell_117
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_16221
    intro row hRow
    have hMember : row∈rows_8933 := cover_8933 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_16221
    intro row hRow
    have hMember : row∈rows_8934 := cover_8934 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16222 : List EndpointRow := (rows_16220.map (prependEndpoint 1)) ++ (rows_16221.map (prependEndpoint 1))

private theorem cover_16222 :
    PlainNodeCoverage [14,9,9] [] 1 1 0 0 9 rows_16222 := by
  apply prefix_cons_cover_of_edges 14 [9,9] [] 1 1 0 0 9
    [(1,1,0),(1,1,1)] (fun row => row∈rows_16222) cell_26
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_16222
    intro row hRow
    have hMember : row∈rows_16220 := cover_16220 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_16222
    intro row hRow
    have hMember : row∈rows_16221 := cover_16221 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16223 : List EndpointRow := (rows_16219.map (prependEndpoint 4)) ++ (rows_16222.map (prependEndpoint 9))

private theorem cover_16223 :
    PlainNodeCoverage [6,14,9,9] [] 1 1 0 0 6 rows_16223 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 1 0 0 6
    [(4,0,0),(9,0,0)] (fun row => row∈rows_16223) cell_27
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,9] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_16223
    intro row hRow
    have hMember : row∈rows_16219 := cover_16219 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,9] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_16223
    intro row hRow
    have hMember : row∈rows_16222 := cover_16222 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16224 : List EndpointRow := []

private theorem cover_16224 :
    PlainNodeCoverage [6,14,9,9] [] 1 1 0 1 7 rows_16224 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 1 0 1 7
    [] (fun row => row∈rows_16224) cell_28
  intro edge hEdge
  cases hEdge

private def rows_16225 : List EndpointRow := (rows_16223.map (prependEndpoint 18)) ++ (rows_16224.map (prependEndpoint 18))

private theorem cover_16225 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 1 1 1 7 rows_16225 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 1 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈rows_16225) cell_29
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_16225
    intro row hRow
    have hMember : row∈rows_16223 := cover_16223 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_16225
    intro row hRow
    have hMember : row∈rows_16224 := cover_16224 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16226 : List EndpointRow := (rows_16216.map (prependEndpoint 7)) ++ (rows_16225.map (prependEndpoint 7))

private theorem cover_16226 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 0 0 1 7 rows_16226 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_16226) cell_30
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_16226
    intro row hRow
    have hMember : row∈rows_16216 := cover_16216 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_16226
    intro row hRow
    have hMember : row∈rows_16225 := cover_16225 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16227 : List EndpointRow := (rows_16213.map (prependEndpoint 13)) ++ (rows_16226.map (prependEndpoint 13))

private theorem cover_16227 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 0 1 0 6 rows_16227 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_16227) cell_31
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_16227
    intro row hRow
    have hMember : row∈rows_16213 := cover_16213 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_16227
    intro row hRow
    have hMember : row∈rows_16226 := cover_16226 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16228 : List EndpointRow := []

private theorem cover_16228 :
    PlainNodeCoverage [6,14,9,9] [] 0 0 0 0 7 rows_16228 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 0 0 0 7
    [] (fun row => row∈rows_16228) cell_32
  intro edge hEdge
  cases hEdge

private def rows_16229 : List EndpointRow := []

private theorem cover_16229 :
    PlainNodeCoverage [6,14,9,9] [] 0 0 0 1 8 rows_16229 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 0 0 1 8
    [] (fun row => row∈rows_16229) cell_33
  intro edge hEdge
  cases hEdge

private def rows_16230 : List EndpointRow := (rows_16228.map (prependEndpoint 3)) ++ (rows_16229.map (prependEndpoint 3))

private theorem cover_16230 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 0 0 0 7 rows_16230 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 0 0 0 7
    [(3,0,0),(3,0,1)] (fun row => row∈rows_16230) cell_34
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_16230
    intro row hRow
    have hMember : row∈rows_16228 := cover_16228 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_16230
    intro row hRow
    have hMember : row∈rows_16229 := cover_16229 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16231 : List EndpointRow := (rows_8945.map (prependEndpoint 12)) ++ (rows_8946.map (prependEndpoint 12))

private theorem cover_16231 :
    PlainNodeCoverage [9,9] [] 1 0 1 0 4 rows_16231 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 1 0 1 0 4
    [(12,0,0),(12,0,1)] (fun row => row∈rows_16231) cell_118
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_16231
    intro row hRow
    have hMember : row∈rows_8945 := cover_8945 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_16231
    intro row hRow
    have hMember : row∈rows_8946 := cover_8946 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16232 : List EndpointRow := (rows_8936.map (prependEndpoint 16)) ++ (rows_8937.map (prependEndpoint 16))

private theorem cover_16232 :
    PlainNodeCoverage [9,9] [] 1 0 1 1 5 rows_16232 := by
  apply prefix_cons_cover_of_edges 9 [9] [] 1 0 1 1 5
    [(16,1,0),(16,1,1)] (fun row => row∈rows_16232) cell_119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_16232
    intro row hRow
    have hMember : row∈rows_8936 := cover_8936 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_16232
    intro row hRow
    have hMember : row∈rows_8937 := cover_8937 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16233 : List EndpointRow := (rows_16231.map (prependEndpoint 11)) ++ (rows_16232.map (prependEndpoint 11))

private theorem cover_16233 :
    PlainNodeCoverage [14,9,9] [] 1 1 1 0 9 rows_16233 := by
  apply prefix_cons_cover_of_edges 14 [9,9] [] 1 1 1 0 9
    [(11,1,0),(11,1,1)] (fun row => row∈rows_16233) cell_35
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_16233
    intro row hRow
    have hMember : row∈rows_16231 := cover_16231 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,9] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_16233
    intro row hRow
    have hMember : row∈rows_16232 := cover_16232 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16234 : List EndpointRow := (rows_16209.map (prependEndpoint 9)) ++ (rows_16233.map (prependEndpoint 14))

private theorem cover_16234 :
    PlainNodeCoverage [6,14,9,9] [] 0 1 1 0 6 rows_16234 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 1 1 0 6
    [(9,1,0),(14,1,0)] (fun row => row∈rows_16234) cell_36
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,9] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_16234
    intro row hRow
    have hMember : row∈rows_16209 := cover_16209 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,9] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_16234
    intro row hRow
    have hMember : row∈rows_16233 := cover_16233 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16235 : List EndpointRow := []

private theorem cover_16235 :
    PlainNodeCoverage [6,14,9,9] [] 0 1 1 1 7 rows_16235 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 0 1 1 1 7
    [] (fun row => row∈rows_16235) cell_37
  intro edge hEdge
  cases hEdge

private def rows_16236 : List EndpointRow := (rows_16234.map (prependEndpoint 7)) ++ (rows_16235.map (prependEndpoint 7))

private theorem cover_16236 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 0 0 1 8 rows_16236 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 0 0 1 8
    [(7,1,0),(7,1,1)] (fun row => row∈rows_16236) cell_38
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_16236
    intro row hRow
    have hMember : row∈rows_16234 := cover_16234 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_16236
    intro row hRow
    have hMember : row∈rows_16235 := cover_16235 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16237 : List EndpointRow := (rows_16230.map (prependEndpoint 13)) ++ (rows_16236.map (prependEndpoint 13))

private theorem cover_16237 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 1 1 0 5 rows_16237 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_16237) cell_39
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_16237
    intro row hRow
    have hMember : row∈rows_16230 := cover_16230 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_16237
    intro row hRow
    have hMember : row∈rows_16236 := cover_16236 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16238 : List EndpointRow := []

private theorem cover_16238 :
    PlainNodeCoverage [6,14,9,9] [] 1 0 0 0 7 rows_16238 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 0 0 0 7
    [] (fun row => row∈rows_16238) cell_40
  intro edge hEdge
  cases hEdge

private def rows_16239 : List EndpointRow := []

private theorem cover_16239 :
    PlainNodeCoverage [6,14,9,9] [] 1 0 0 1 8 rows_16239 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 0 0 1 8
    [] (fun row => row∈rows_16239) cell_41
  intro edge hEdge
  cases hEdge

private def rows_16240 : List EndpointRow := (rows_16238.map (prependEndpoint 13)) ++ (rows_16239.map (prependEndpoint 13))

private theorem cover_16240 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 1 1 0 6 rows_16240 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 1 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_16240) cell_42
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_16240
    intro row hRow
    have hMember : row∈rows_16238 := cover_16238 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_16240
    intro row hRow
    have hMember : row∈rows_16239 := cover_16239 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16241 : List EndpointRow := (rows_16222.map (prependEndpoint 14))

private theorem cover_16241 :
    PlainNodeCoverage [6,14,9,9] [] 1 1 1 0 6 rows_16241 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 1 1 0 6
    [(14,0,0)] (fun row => row∈rows_16241) cell_43
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,9,9] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_16241
    intro row hRow
    have hMember : row∈rows_16222 := cover_16222 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_16242 : List EndpointRow := []

private theorem cover_16242 :
    PlainNodeCoverage [6,14,9,9] [] 1 1 1 1 7 rows_16242 := by
  apply prefix_cons_cover_of_edges 6 [14,9,9] [] 1 1 1 1 7
    [] (fun row => row∈rows_16242) cell_44
  intro edge hEdge
  cases hEdge

private def rows_16243 : List EndpointRow := (rows_16241.map (prependEndpoint 17)) ++ (rows_16242.map (prependEndpoint 17))

private theorem cover_16243 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 1 1 1 7 rows_16243 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 1 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_16243) cell_45
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_16243
    intro row hRow
    have hMember : row∈rows_16241 := cover_16241 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_16243
    intro row hRow
    have hMember : row∈rows_16242 := cover_16242 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16244 : List EndpointRow := (rows_16240.map (prependEndpoint 17)) ++ (rows_16243.map (prependEndpoint 17))

private theorem cover_16244 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 1 1 1 6 rows_16244 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_16244) cell_46
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_16244
    intro row hRow
    have hMember : row∈rows_16240 := cover_16240 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_16244
    intro row hRow
    have hMember : row∈rows_16243 := cover_16243 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16245 : List EndpointRow := (rows_16237.map (prependEndpoint 17)) ++ (rows_16244.map (prependEndpoint 17))

private theorem cover_16245 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 0 1 1 7 rows_16245 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_16245) cell_47
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_16245
    intro row hRow
    have hMember : row∈rows_16237 := cover_16237 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_16245
    intro row hRow
    have hMember : row∈rows_16244 := cover_16244 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16246 : List EndpointRow := (rows_16227.map (prependEndpoint 2)) ++ (rows_16245.map (prependEndpoint 2))

private theorem cover_16246 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 1 0 0 0 1 rows_16246 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 1 0 0 0 1
    [(2,1,0),(2,1,1)] (fun row => row∈rows_16246) cell_48
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_16246
    intro row hRow
    have hMember : row∈rows_16227 := cover_16227 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_16246
    intro row hRow
    have hMember : row∈rows_16245 := cover_16245 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16247 : List EndpointRow := (rows_16214.map (prependEndpoint 13)) ++ (rows_16215.map (prependEndpoint 13))

private theorem cover_16247 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 0 1 0 7 rows_16247 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 0 1 0 7
    [(13,1,0),(13,1,1)] (fun row => row∈rows_16247) cell_49
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_16247
    intro row hRow
    have hMember : row∈rows_16214 := cover_16214 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_16247
    intro row hRow
    have hMember : row∈rows_16215 := cover_16215 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16248 : List EndpointRow := (rows_16223.map (prependEndpoint 18)) ++ (rows_16224.map (prependEndpoint 18))

private theorem cover_16248 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 0 1 1 8 rows_16248 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 0 1 1 8
    [(18,0,0),(18,0,1)] (fun row => row∈rows_16248) cell_50
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_16248
    intro row hRow
    have hMember : row∈rows_16223 := cover_16223 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_16248
    intro row hRow
    have hMember : row∈rows_16224 := cover_16224 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16249 : List EndpointRow := (rows_16247.map (prependEndpoint 3)) ++ (rows_16248.map (prependEndpoint 3))

private theorem cover_16249 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 0 0 0 6 rows_16249 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 0 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈rows_16249) cell_51
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_16249
    intro row hRow
    have hMember : row∈rows_16247 := cover_16247 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_16249
    intro row hRow
    have hMember : row∈rows_16248 := cover_16248 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16250 : List EndpointRow := (rows_16204.map (prependEndpoint 3)) ++ (rows_16205.map (prependEndpoint 3))

private theorem cover_16250 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 1 0 0 6 rows_16250 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 1 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈rows_16250) cell_52
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_16250
    intro row hRow
    have hMember : row∈rows_16204 := cover_16204 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_16250
    intro row hRow
    have hMember : row∈rows_16205 := cover_16205 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16251 : List EndpointRow := (rows_16210.map (prependEndpoint 8)) ++ (rows_16211.map (prependEndpoint 8))

private theorem cover_16251 :
    PlainNodeCoverage [14,6,14,9,9] [] 0 1 0 1 7 rows_16251 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 0 1 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈rows_16251) cell_53
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_16251
    intro row hRow
    have hMember : row∈rows_16210 := cover_16210 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_16251
    intro row hRow
    have hMember : row∈rows_16211 := cover_16211 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16252 : List EndpointRow := (rows_16250.map (prependEndpoint 8)) ++ (rows_16251.map (prependEndpoint 8))

private theorem cover_16252 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 0 0 1 7 rows_16252 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 0 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈rows_16252) cell_54
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_16252
    intro row hRow
    have hMember : row∈rows_16250 := cover_16250 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_16252
    intro row hRow
    have hMember : row∈rows_16251 := cover_16251 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16253 : List EndpointRow := (rows_16249.map (prependEndpoint 3)) ++ (rows_16252.map (prependEndpoint 3))

private theorem cover_16253 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 1 0 0 5 rows_16253 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_16253) cell_55
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_16253
    intro row hRow
    have hMember : row∈rows_16249 := cover_16249 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_16253
    intro row hRow
    have hMember : row∈rows_16252 := cover_16252 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16254 : List EndpointRow := (rows_16238.map (prependEndpoint 13)) ++ (rows_16239.map (prependEndpoint 13))

private theorem cover_16254 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 0 1 0 7 rows_16254 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 0 1 0 7
    [(13,0,0),(13,0,1)] (fun row => row∈rows_16254) cell_56
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_16254
    intro row hRow
    have hMember : row∈rows_16238 := cover_16238 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_16254
    intro row hRow
    have hMember : row∈rows_16239 := cover_16239 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16255 : List EndpointRow := (rows_16241.map (prependEndpoint 17)) ++ (rows_16242.map (prependEndpoint 17))

private theorem cover_16255 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 0 1 1 8 rows_16255 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 0 1 1 8
    [(17,1,0),(17,1,1)] (fun row => row∈rows_16255) cell_57
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_16255
    intro row hRow
    have hMember : row∈rows_16241 := cover_16241 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_16255
    intro row hRow
    have hMember : row∈rows_16242 := cover_16242 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16256 : List EndpointRow := (rows_16254.map (prependEndpoint 13)) ++ (rows_16255.map (prependEndpoint 13))

private theorem cover_16256 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 1 1 0 5 rows_16256 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 1 1 0 5
    [(13,1,0),(13,1,1)] (fun row => row∈rows_16256) cell_58
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_16256
    intro row hRow
    have hMember : row∈rows_16254 := cover_16254 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_16256
    intro row hRow
    have hMember : row∈rows_16255 := cover_16255 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16257 : List EndpointRow := (rows_16228.map (prependEndpoint 3)) ++ (rows_16229.map (prependEndpoint 3))

private theorem cover_16257 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 1 0 0 6 rows_16257 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 1 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_16257) cell_59
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_16257
    intro row hRow
    have hMember : row∈rows_16228 := cover_16228 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_16257
    intro row hRow
    have hMember : row∈rows_16229 := cover_16229 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16258 : List EndpointRow := (rows_16234.map (prependEndpoint 7)) ++ (rows_16235.map (prependEndpoint 7))

private theorem cover_16258 :
    PlainNodeCoverage [14,6,14,9,9] [] 1 1 0 1 7 rows_16258 := by
  apply prefix_cons_cover_of_edges 14 [6,14,9,9] [] 1 1 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_16258) cell_60
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_16258
    intro row hRow
    have hMember : row∈rows_16234 := cover_16234 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,14,9,9] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_16258
    intro row hRow
    have hMember : row∈rows_16235 := cover_16235 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16259 : List EndpointRow := (rows_16257.map (prependEndpoint 18)) ++ (rows_16258.map (prependEndpoint 18))

private theorem cover_16259 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 1 1 1 6 rows_16259 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 1 1 1 6
    [(18,0,0),(18,0,1)] (fun row => row∈rows_16259) cell_61
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_16259
    intro row hRow
    have hMember : row∈rows_16257 := cover_16257 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_16259
    intro row hRow
    have hMember : row∈rows_16258 := cover_16258 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16260 : List EndpointRow := (rows_16256.map (prependEndpoint 7)) ++ (rows_16259.map (prependEndpoint 7))

private theorem cover_16260 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 1 0 1 6 rows_16260 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_16260) cell_62
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_16260
    intro row hRow
    have hMember : row∈rows_16256 := cover_16256 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_16260
    intro row hRow
    have hMember : row∈rows_16259 := cover_16259 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16261 : List EndpointRow := (rows_16253.map (prependEndpoint 7)) ++ (rows_16260.map (prependEndpoint 7))

private theorem cover_16261 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 1 0 0 1 2 rows_16261 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 1 0 0 1 2
    [(7,0,0),(7,0,1)] (fun row => row∈rows_16261) cell_63
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_16261
    intro row hRow
    have hMember : row∈rows_16253 := cover_16253 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_16261
    intro row hRow
    have hMember : row∈rows_16260 := cover_16260 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16262 : List EndpointRow := (rows_16246.map (prependEndpoint 10)) ++ (rows_16261.map (prependEndpoint 10))

private theorem cover_16262 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,9] [] 1 0 1 0 2 rows_16262 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,9] [] 1 0 1 0 2
    [(10,0,0),(10,0,1)] (fun row => row∈rows_16262) cell_64
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈rows_16262
    intro row hRow
    have hMember : row∈rows_16246 := cover_16246 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈rows_16262
    intro row hRow
    have hMember : row∈rows_16261 := cover_16261 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16263 : List EndpointRow := (rows_16230.map (prependEndpoint 13)) ++ (rows_16236.map (prependEndpoint 13))

private theorem cover_16263 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 0 1 0 6 rows_16263 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_16263) cell_65
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈rows_16263
    intro row hRow
    have hMember : row∈rows_16230 := cover_16230 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈rows_16263
    intro row hRow
    have hMember : row∈rows_16236 := cover_16236 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16264 : List EndpointRow := (rows_16240.map (prependEndpoint 17)) ++ (rows_16243.map (prependEndpoint 17))

private theorem cover_16264 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 0 1 1 7 rows_16264 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_16264) cell_66
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈rows_16264
    intro row hRow
    have hMember : row∈rows_16240 := cover_16240 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈rows_16264
    intro row hRow
    have hMember : row∈rows_16243 := cover_16243 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16265 : List EndpointRow := (rows_16263.map (prependEndpoint 12)) ++ (rows_16264.map (prependEndpoint 12))

private theorem cover_16265 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 0 1 0 6 rows_16265 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 0 1 0 6
    [(12,1,0),(12,1,1)] (fun row => row∈rows_16265) cell_67
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_16265
    intro row hRow
    have hMember : row∈rows_16263 := cover_16263 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_16265
    intro row hRow
    have hMember : row∈rows_16264 := cover_16264 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16266 : List EndpointRow := (rows_16206.map (prependEndpoint 3)) ++ (rows_16212.map (prependEndpoint 3))

private theorem cover_16266 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 1 0 0 5 rows_16266 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈rows_16266) cell_68
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_16266
    intro row hRow
    have hMember : row∈rows_16206 := cover_16206 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_16266
    intro row hRow
    have hMember : row∈rows_16212 := cover_16212 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16267 : List EndpointRow := (rows_16216.map (prependEndpoint 7)) ++ (rows_16225.map (prependEndpoint 7))

private theorem cover_16267 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 1 1 0 1 6 rows_16267 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 1 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈rows_16267) cell_69
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_16267
    intro row hRow
    have hMember : row∈rows_16216 := cover_16216 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_16267
    intro row hRow
    have hMember : row∈rows_16225 := cover_16225 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16268 : List EndpointRow := (rows_16266.map (prependEndpoint 17)) ++ (rows_16267.map (prependEndpoint 17))

private theorem cover_16268 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 0 1 1 7 rows_16268 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 0 1 1 7
    [(17,0,0),(17,0,1)] (fun row => row∈rows_16268) cell_70
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_16268
    intro row hRow
    have hMember : row∈rows_16266 := cover_16266 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_16268
    intro row hRow
    have hMember : row∈rows_16267 := cover_16267 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16269 : List EndpointRow := (rows_16265.map (prependEndpoint 12)) ++ (rows_16268.map (prependEndpoint 12))

private theorem cover_16269 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 1 1 1 0 0 rows_16269 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 1 1 1 0 0
    [(12,1,0),(12,1,1)] (fun row => row∈rows_16269) cell_71
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_16269
    intro row hRow
    have hMember : row∈rows_16265 := cover_16265 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_16269
    intro row hRow
    have hMember : row∈rows_16268 := cover_16268 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16270 : List EndpointRow := (rows_16254.map (prependEndpoint 13)) ++ (rows_16255.map (prependEndpoint 13))

private theorem cover_16270 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 0 1 0 6 rows_16270 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 0 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈rows_16270) cell_72
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈rows_16270
    intro row hRow
    have hMember : row∈rows_16254 := cover_16254 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈rows_16270
    intro row hRow
    have hMember : row∈rows_16255 := cover_16255 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16271 : List EndpointRow := (rows_16257.map (prependEndpoint 18)) ++ (rows_16258.map (prependEndpoint 18))

private theorem cover_16271 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 0 1 1 7 rows_16271 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 0 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈rows_16271) cell_73
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈rows_16271
    intro row hRow
    have hMember : row∈rows_16257 := cover_16257 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈rows_16271
    intro row hRow
    have hMember : row∈rows_16258 := cover_16258 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16272 : List EndpointRow := (rows_16270.map (prependEndpoint 2)) ++ (rows_16271.map (prependEndpoint 2))

private theorem cover_16272 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 1 0 0 5 rows_16272 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 1 0 0 5
    [(2,1,0),(2,1,1)] (fun row => row∈rows_16272) cell_74
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_16272
    intro row hRow
    have hMember : row∈rows_16270 := cover_16270 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_16272
    intro row hRow
    have hMember : row∈rows_16271 := cover_16271 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16273 : List EndpointRow := (rows_16247.map (prependEndpoint 3)) ++ (rows_16248.map (prependEndpoint 3))

private theorem cover_16273 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 1 0 0 5 rows_16273 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 1 0 0 5
    [(3,1,0),(3,1,1)] (fun row => row∈rows_16273) cell_75
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈rows_16273
    intro row hRow
    have hMember : row∈rows_16247 := cover_16247 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈rows_16273
    intro row hRow
    have hMember : row∈rows_16248 := cover_16248 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16274 : List EndpointRow := (rows_16250.map (prependEndpoint 8)) ++ (rows_16251.map (prependEndpoint 8))

private theorem cover_16274 :
    PlainNodeCoverage [13,14,6,14,9,9] [] 0 1 0 1 6 rows_16274 := by
  apply prefix_cons_cover_of_edges 13 [14,6,14,9,9] [] 0 1 0 1 6
    [(8,0,0),(8,0,1)] (fun row => row∈rows_16274) cell_76
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈rows_16274
    intro row hRow
    have hMember : row∈rows_16250 := cover_16250 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,14,9,9] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈rows_16274
    intro row hRow
    have hMember : row∈rows_16251 := cover_16251 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16275 : List EndpointRow := (rows_16273.map (prependEndpoint 7)) ++ (rows_16274.map (prependEndpoint 7))

private theorem cover_16275 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 1 0 1 6 rows_16275 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 1 0 1 6
    [(7,0,0),(7,0,1)] (fun row => row∈rows_16275) cell_77
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_16275
    intro row hRow
    have hMember : row∈rows_16273 := cover_16273 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_16275
    intro row hRow
    have hMember : row∈rows_16274 := cover_16274 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16276 : List EndpointRow := (rows_16272.map (prependEndpoint 17)) ++ (rows_16275.map (prependEndpoint 17))

private theorem cover_16276 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 1 1 1 1 1 rows_16276 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 1 1 1 1 1
    [(17,0,0),(17,0,1)] (fun row => row∈rows_16276) cell_78
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_16276
    intro row hRow
    have hMember : row∈rows_16272 := cover_16272 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_16276
    intro row hRow
    have hMember : row∈rows_16275 := cover_16275 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16277 : List EndpointRow := (rows_16269.map (prependEndpoint 14)) ++ (rows_16276.map (prependEndpoint 14))

private theorem cover_16277 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,9] [] 1 0 1 1 3 rows_16277 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,9] [] 1 0 1 1 3
    [(14,1,0),(14,1,1)] (fun row => row∈rows_16277) cell_79
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈rows_16277
    intro row hRow
    have hMember : row∈rows_16269 := cover_16269 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈rows_16277
    intro row hRow
    have hMember : row∈rows_16276 := cover_16276 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16278 : List EndpointRow := (rows_16262.map (prependEndpoint 10)) ++ (rows_16277.map (prependEndpoint 10))

private theorem cover_16278 :
    PlainNodeCoverage [3,3,7,12,13,14,6,14,9,9] [] 1 0 1 0 1 rows_16278 := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,14,9,9] [] 1 0 1 0 1
    [(10,1,0),(10,1,1)] (fun row => row∈rows_16278) cell_80
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,9] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_16278
    intro row hRow
    have hMember : row∈rows_16262 := cover_16262 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,9] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_16278
    intro row hRow
    have hMember : row∈rows_16277 := cover_16277 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16279 : List EndpointRow := (rows_16249.map (prependEndpoint 3)) ++ (rows_16252.map (prependEndpoint 3))

private theorem cover_16279 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 0 0 0 6 rows_16279 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_16279) cell_81
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_16279
    intro row hRow
    have hMember : row∈rows_16249 := cover_16249 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_16279
    intro row hRow
    have hMember : row∈rows_16252 := cover_16252 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16280 : List EndpointRow := (rows_16256.map (prependEndpoint 7)) ++ (rows_16259.map (prependEndpoint 7))

private theorem cover_16280 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 0 0 1 7 rows_16280 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_16280) cell_82
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_16280
    intro row hRow
    have hMember : row∈rows_16256 := cover_16256 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_16280
    intro row hRow
    have hMember : row∈rows_16259 := cover_16259 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16281 : List EndpointRow := (rows_16279.map (prependEndpoint 3)) ++ (rows_16280.map (prependEndpoint 3))

private theorem cover_16281 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 0 0 0 0 1 rows_16281 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 0 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈rows_16281) cell_83
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_16281
    intro row hRow
    have hMember : row∈rows_16279 := cover_16279 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_16281
    intro row hRow
    have hMember : row∈rows_16280 := cover_16280 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16282 : List EndpointRow := (rows_16213.map (prependEndpoint 13)) ++ (rows_16226.map (prependEndpoint 13))

private theorem cover_16282 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 1 1 0 5 rows_16282 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_16282) cell_84
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_16282
    intro row hRow
    have hMember : row∈rows_16213 := cover_16213 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_16282
    intro row hRow
    have hMember : row∈rows_16226 := cover_16226 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16283 : List EndpointRow := (rows_16237.map (prependEndpoint 17)) ++ (rows_16244.map (prependEndpoint 17))

private theorem cover_16283 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 0 1 1 1 6 rows_16283 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_16283) cell_85
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_16283
    intro row hRow
    have hMember : row∈rows_16237 := cover_16237 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_16283
    intro row hRow
    have hMember : row∈rows_16244 := cover_16244 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16284 : List EndpointRow := (rows_16282.map (prependEndpoint 7)) ++ (rows_16283.map (prependEndpoint 7))

private theorem cover_16284 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 0 0 0 1 2 rows_16284 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 0 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈rows_16284) cell_86
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_16284
    intro row hRow
    have hMember : row∈rows_16282 := cover_16282 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_16284
    intro row hRow
    have hMember : row∈rows_16283 := cover_16283 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16285 : List EndpointRow := (rows_16281.map (prependEndpoint 0)) ++ (rows_16284.map (prependEndpoint 0))

private theorem cover_16285 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,9] [] 1 1 0 0 1 rows_16285 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,9] [] 1 1 0 0 1
    [(0,0,0),(0,0,1)] (fun row => row∈rows_16285) cell_87
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈rows_16285
    intro row hRow
    have hMember : row∈rows_16281 := cover_16281 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈rows_16285
    intro row hRow
    have hMember : row∈rows_16284 := cover_16284 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16286 : List EndpointRow := (rows_16270.map (prependEndpoint 2)) ++ (rows_16271.map (prependEndpoint 2))

private theorem cover_16286 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 0 0 0 6 rows_16286 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_16286) cell_88
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_16286
    intro row hRow
    have hMember : row∈rows_16270 := cover_16270 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_16286
    intro row hRow
    have hMember : row∈rows_16271 := cover_16271 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16287 : List EndpointRow := (rows_16273.map (prependEndpoint 7)) ++ (rows_16274.map (prependEndpoint 7))

private theorem cover_16287 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 0 0 1 7 rows_16287 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_16287) cell_89
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_16287
    intro row hRow
    have hMember : row∈rows_16273 := cover_16273 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_16287
    intro row hRow
    have hMember : row∈rows_16274 := cover_16274 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16288 : List EndpointRow := (rows_16286.map (prependEndpoint 13)) ++ (rows_16287.map (prependEndpoint 13))

private theorem cover_16288 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 0 1 1 0 0 rows_16288 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 0 1 1 0 0
    [(13,0,0),(13,0,1)] (fun row => row∈rows_16288) cell_90
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_16288
    intro row hRow
    have hMember : row∈rows_16286 := cover_16286 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_16288
    intro row hRow
    have hMember : row∈rows_16287 := cover_16287 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16289 : List EndpointRow := (rows_16263.map (prependEndpoint 12)) ++ (rows_16264.map (prependEndpoint 12))

private theorem cover_16289 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 1 1 0 5 rows_16289 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_16289) cell_91
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_16289
    intro row hRow
    have hMember : row∈rows_16263 := cover_16263 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_16289
    intro row hRow
    have hMember : row∈rows_16264 := cover_16264 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16290 : List EndpointRow := (rows_16266.map (prependEndpoint 17)) ++ (rows_16267.map (prependEndpoint 17))

private theorem cover_16290 :
    PlainNodeCoverage [12,13,14,6,14,9,9] [] 1 1 1 1 6 rows_16290 := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,14,9,9] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_16290) cell_92
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_16290
    intro row hRow
    have hMember : row∈rows_16266 := cover_16266 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,14,9,9] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_16290
    intro row hRow
    have hMember : row∈rows_16267 := cover_16267 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16291 : List EndpointRow := (rows_16289.map (prependEndpoint 17)) ++ (rows_16290.map (prependEndpoint 17))

private theorem cover_16291 :
    PlainNodeCoverage [7,12,13,14,6,14,9,9] [] 0 1 1 1 1 rows_16291 := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,14,9,9] [] 0 1 1 1 1
    [(17,1,0),(17,1,1)] (fun row => row∈rows_16291) cell_93
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_16291
    intro row hRow
    have hMember : row∈rows_16289 := cover_16289 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,14,9,9] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_16291
    intro row hRow
    have hMember : row∈rows_16290 := cover_16290 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16292 : List EndpointRow := (rows_16288.map (prependEndpoint 4)) ++ (rows_16291.map (prependEndpoint 4))

private theorem cover_16292 :
    PlainNodeCoverage [3,7,12,13,14,6,14,9,9] [] 1 1 0 1 2 rows_16292 := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,14,9,9] [] 1 1 0 1 2
    [(4,1,0),(4,1,1)] (fun row => row∈rows_16292) cell_94
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈rows_16292
    intro row hRow
    have hMember : row∈rows_16288 := cover_16288 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,14,9,9] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈rows_16292
    intro row hRow
    have hMember : row∈rows_16291 := cover_16291 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_16293 : List EndpointRow := (rows_16285.map (prependEndpoint 15)) ++ (rows_16292.map (prependEndpoint 15))

private theorem cover_16293 :
    PlainNodeCoverage [3,3,7,12,13,14,6,14,9,9] [] 1 0 1 1 2 rows_16293 := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,14,9,9] [] 1 0 1 1 2
    [(15,0,0),(15,0,1)] (fun row => row∈rows_16293) cell_95
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,9] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈rows_16293
    intro row hRow
    have hMember : row∈rows_16285 := cover_16285 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,14,9,9] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈rows_16293
    intro row hRow
    have hMember : row∈rows_16292 := cover_16292 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_16278++rows_16293

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈invWithPorts savedTarget [] 1 1 1 → row∈memoRows := by
  apply inv_with_ports_cover savedTarget [] 1 1 1 (fun row => row∈memoRows)
  · intro row hRow
    exact List.mem_append.mpr (Or.inl (cover_16278 row hRow))
  · intro row hRow
    exact List.mem_append.mpr (Or.inr (cover_16293 row hRow))

theorem memo_terminal_filter_exact :
    memoRows.filter (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=savedOutputs := by
  decide

theorem saved_query1470_memoized_coverage :
    FilteredEndpointCoverage [3,3,7,12,13,14,6,14,9,9] [] 1 1 1 4 savedOutputs := by
  intro row hRow hCheck
  have hFinite : row∈memoRows := memo_plain_cover row hRow
  have hFiltered : row∈memoRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [memo_terminal_filter_exact] at hFiltered
  exact hFiltered

#print axioms cover_60
#print axioms cover_61
#print axioms cover_62
#print axioms cover_63
#print axioms cover_64
#print axioms cover_65
#print axioms cover_66
#print axioms cover_67
#print axioms cover_68
#print axioms cover_69
#print axioms cover_70
#print axioms cover_71
#print axioms cover_74
#print axioms cover_75
#print axioms cover_88
#print axioms cover_89
#print axioms cover_8917
#print axioms cover_8918
#print axioms cover_8920
#print axioms cover_8921
#print axioms cover_8926
#print axioms cover_8927
#print axioms cover_8929
#print axioms cover_8930
#print axioms cover_8933
#print axioms cover_8934
#print axioms cover_8936
#print axioms cover_8937
#print axioms cover_8945
#print axioms cover_8946
#print axioms cover_10237
#print axioms cover_10238
#print axioms cover_16204
#print axioms cover_16205
#print axioms cover_16206
#print axioms cover_16207
#print axioms cover_16208
#print axioms cover_16209
#print axioms cover_16210
#print axioms cover_16211
#print axioms cover_16212
#print axioms cover_16213
#print axioms cover_16214
#print axioms cover_16215
#print axioms cover_16216
#print axioms cover_16217
#print axioms cover_16218
#print axioms cover_16219
#print axioms cover_16220
#print axioms cover_16221
#print axioms cover_16222
#print axioms cover_16223
#print axioms cover_16224
#print axioms cover_16225
#print axioms cover_16226
#print axioms cover_16227
#print axioms cover_16228
#print axioms cover_16229
#print axioms cover_16230
#print axioms cover_16231
#print axioms cover_16232
#print axioms cover_16233
#print axioms cover_16234
#print axioms cover_16235
#print axioms cover_16236
#print axioms cover_16237
#print axioms cover_16238
#print axioms cover_16239
#print axioms cover_16240
#print axioms cover_16241
#print axioms cover_16242
#print axioms cover_16243
#print axioms cover_16244
#print axioms cover_16245
#print axioms cover_16246
#print axioms cover_16247
#print axioms cover_16248
#print axioms cover_16249
#print axioms cover_16250
#print axioms cover_16251
#print axioms cover_16252
#print axioms cover_16253
#print axioms cover_16254
#print axioms cover_16255
#print axioms cover_16256
#print axioms cover_16257
#print axioms cover_16258
#print axioms cover_16259
#print axioms cover_16260
#print axioms cover_16261
#print axioms cover_16262
#print axioms cover_16263
#print axioms cover_16264
#print axioms cover_16265
#print axioms cover_16266
#print axioms cover_16267
#print axioms cover_16268
#print axioms cover_16269
#print axioms cover_16270
#print axioms cover_16271
#print axioms cover_16272
#print axioms cover_16273
#print axioms cover_16274
#print axioms cover_16275
#print axioms cover_16276
#print axioms cover_16277
#print axioms cover_16278
#print axioms cover_16279
#print axioms cover_16280
#print axioms cover_16281
#print axioms cover_16282
#print axioms cover_16283
#print axioms cover_16284
#print axioms cover_16285
#print axioms cover_16286
#print axioms cover_16287
#print axioms cover_16288
#print axioms cover_16289
#print axioms cover_16290
#print axioms cover_16291
#print axioms cover_16292
#print axioms cover_16293
#print axioms memo_plain_cover
#print axioms memo_terminal_filter_exact
#print axioms saved_query1470_memoized_coverage

end Q3MemoizedFilteredQuery1470
end UniformCapLeftTailDynamics
