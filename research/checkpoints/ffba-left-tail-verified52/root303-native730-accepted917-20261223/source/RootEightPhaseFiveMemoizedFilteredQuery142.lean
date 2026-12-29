import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells01
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original saved q5 query142 coverage.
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
namespace Q5MemoizedFilteredQuery142

def savedTarget : List Nat := [8,13,12,16,8,9,3,6,8,4]
def savedOutputs : List EndpointRow := [([3,7,13,9,8,10,5,11,16,14],0,0),([3,7,13,9,8,14,15,11,6,9],1,0),([3,7,13,9,8,14,15,15,16,14],0,0)]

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

private def rows_11 : List EndpointRow := [([],0,0)]

private theorem cover_11 :
    PlainNodeCoverage [] [] 0 1 0 0 9 rows_11 :=
  plain_node_nil [] 0 1 0 0 9 rows_11 List.mem_cons_self

private def rows_5656 : List EndpointRow := (rows_9.map (prependEndpoint 4))

private theorem cover_5656 :
    PlainNodeCoverage [4] [] 0 1 0 0 4 rows_5656 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 0 0 4
    [(4,1,0)] (fun row => row∈rows_5656) Q7Query2475Cells01.cell_074
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_5656
    intro row hRow
    have hMember : row∈rows_9 := cover_9 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_5657 : List EndpointRow := []

private theorem cover_5657 :
    PlainNodeCoverage [4] [] 0 1 0 1 5 rows_5657 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 0 1 5
    [] (fun row => row∈rows_5657) Q7Query2475Cells01.cell_075
  intro edge hEdge
  cases hEdge

private def rows_5659 : List EndpointRow := (rows_9.map (prependEndpoint 9)) ++ (rows_10.map (prependEndpoint 14))

private theorem cover_5659 :
    PlainNodeCoverage [4] [] 0 1 1 0 4 rows_5659 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 1 0 4
    [(9,1,0),(14,1,0)] (fun row => row∈rows_5659) Q7Query2475Cells02.cell_076
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_5659
    intro row hRow
    have hMember : row∈rows_9 := cover_9 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_5659
    intro row hRow
    have hMember : row∈rows_10 := cover_10 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_5660 : List EndpointRow := []

private theorem cover_5660 :
    PlainNodeCoverage [4] [] 0 1 1 1 5 rows_5660 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 1 1 5
    [] (fun row => row∈rows_5660) Q7Query2475Cells02.cell_077
  intro edge hEdge
  cases hEdge

private def rows_5669 : List EndpointRow := (rows_11.map (prependEndpoint 4)) ++ (rows_8.map (prependEndpoint 9))

private theorem cover_5669 :
    PlainNodeCoverage [4] [] 1 1 0 0 4 rows_5669 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 0 0 4
    [(4,0,0),(9,0,0)] (fun row => row∈rows_5669) Q7Query2475Cells02.cell_078
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_5669
    intro row hRow
    have hMember : row∈rows_11 := cover_11 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_5669
    intro row hRow
    have hMember : row∈rows_8 := cover_8 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_5670 : List EndpointRow := []

private theorem cover_5670 :
    PlainNodeCoverage [4] [] 1 1 0 1 5 rows_5670 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 0 1 5
    [] (fun row => row∈rows_5670) Q7Query2475Cells02.cell_079
  intro edge hEdge
  cases hEdge

private def rows_5687 : List EndpointRow := (rows_8.map (prependEndpoint 14))

private theorem cover_5687 :
    PlainNodeCoverage [4] [] 1 1 1 0 4 rows_5687 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 1 0 4
    [(14,0,0)] (fun row => row∈rows_5687) Q7Query2475Cells02.cell_080
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_5687
    intro row hRow
    have hMember : row∈rows_8 := cover_8 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_5688 : List EndpointRow := []

private theorem cover_5688 :
    PlainNodeCoverage [4] [] 1 1 1 1 5 rows_5688 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 1 1 5
    [] (fun row => row∈rows_5688) Q7Query2475Cells02.cell_081
  intro edge hEdge
  cases hEdge

private def rows_5810 : List EndpointRow := []

private theorem cover_5810 :
    PlainNodeCoverage [4] [] 0 0 1 0 5 rows_5810 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 1 0 5
    [] (fun row => row∈rows_5810) Q7Query2475Cells02.cell_082
  intro edge hEdge
  cases hEdge

private def rows_5811 : List EndpointRow := []

private theorem cover_5811 :
    PlainNodeCoverage [4] [] 0 0 1 1 6 rows_5811 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 1 1 6
    [] (fun row => row∈rows_5811) Q7Query2475Cells02.cell_083
  intro edge hEdge
  cases hEdge

private def rows_5815 : List EndpointRow := []

private theorem cover_5815 :
    PlainNodeCoverage [4] [] 1 0 1 0 5 rows_5815 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 0 5
    [] (fun row => row∈rows_5815) Q7Query2475Cells02.cell_084
  intro edge hEdge
  cases hEdge

private def rows_5816 : List EndpointRow := []

private theorem cover_5816 :
    PlainNodeCoverage [4] [] 1 0 1 1 6 rows_5816 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 1 6
    [] (fun row => row∈rows_5816) Q7Query2475Cells02.cell_085
  intro edge hEdge
  cases hEdge

private def rows_5821 : List EndpointRow := []

private theorem cover_5821 :
    PlainNodeCoverage [4] [] 0 0 0 0 5 rows_5821 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 0 5
    [] (fun row => row∈rows_5821) Q7Query2475Cells02.cell_086
  intro edge hEdge
  cases hEdge

private def rows_5822 : List EndpointRow := []

private theorem cover_5822 :
    PlainNodeCoverage [4] [] 0 0 0 1 6 rows_5822 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 1 6
    [] (fun row => row∈rows_5822) Q7Query2475Cells02.cell_087
  intro edge hEdge
  cases hEdge

private def rows_5826 : List EndpointRow := []

private theorem cover_5826 :
    PlainNodeCoverage [4] [] 1 0 0 0 5 rows_5826 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 0 5
    [] (fun row => row∈rows_5826) Q7Query2475Cells02.cell_088
  intro edge hEdge
  cases hEdge

private def rows_5827 : List EndpointRow := []

private theorem cover_5827 :
    PlainNodeCoverage [4] [] 1 0 0 1 6 rows_5827 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 1 6
    [] (fun row => row∈rows_5827) Q7Query2475Cells02.cell_089
  intro edge hEdge
  cases hEdge

private def rows_6560 : List EndpointRow := []

private theorem cover_6560 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 0 0 0 6 rows_6560 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 0 0 0 6
    [] (fun row => row∈rows_6560) Q7Query2475Cells02.cell_090
  intro edge hEdge
  cases hEdge

private def rows_6561 : List EndpointRow := []

private theorem cover_6561 :
    PlainNodeCoverage [8,9,3,6,8,4] [] 0 0 1 1 0 rows_6561 := by
  apply prefix_cons_cover_of_edges 8 [9,3,6,8,4] [] 0 0 1 1 0
    [] (fun row => row∈rows_6561) Q7Query2475Cells02.cell_091
  intro edge hEdge
  cases hEdge

private def rows_6562 : List EndpointRow := (rows_6561.map (prependEndpoint 4))

private theorem cover_6562 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 0 0 1 7 rows_6562 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 0 0 1 7
    [(4,1,1)] (fun row => row∈rows_6562) Q7Query2475Cells02.cell_092
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,3,6,8,4] [] 0 0 1 1 0 →
          prependEndpoint 4 row∈rows_6562
    intro row hRow
    have hMember : row∈rows_6561 := cover_6561 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_6563 : List EndpointRow := (rows_6560.map (prependEndpoint 3)) ++ (rows_6562.map (prependEndpoint 3))

private theorem cover_6563 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 0 0 0 0 6 rows_6563 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈rows_6563) Q7Query2174Cells03.cell_180
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_6563
    intro row hRow
    have hMember : row∈rows_6560 := cover_6560 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_6563
    intro row hRow
    have hMember : row∈rows_6562 := cover_6562 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6564 : List EndpointRow := []

private theorem cover_6564 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 1 1 0 5 rows_6564 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 1 1 0 5
    [] (fun row => row∈rows_6564) Q7Query2475Cells02.cell_093
  intro edge hEdge
  cases hEdge

private def rows_6565 : List EndpointRow := []

private theorem cover_6565 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 1 1 1 6 rows_6565 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 1 1 1 6
    [] (fun row => row∈rows_6565) Q7Query2475Cells02.cell_094
  intro edge hEdge
  cases hEdge

private def rows_6566 : List EndpointRow := (rows_6564.map (prependEndpoint 7)) ++ (rows_6565.map (prependEndpoint 7))

private theorem cover_6566 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 0 0 0 1 7 rows_6566 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈rows_6566) Q7Query2174Cells03.cell_195
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_6566
    intro row hRow
    have hMember : row∈rows_6564 := cover_6564 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_6566
    intro row hRow
    have hMember : row∈rows_6565 := cover_6565 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6567 : List EndpointRow := (rows_6563.map (prependEndpoint 3)) ++ (rows_6566.map (prependEndpoint 3))

private theorem cover_6567 :
    PlainNodeCoverage [13,12,16,8,9,3,6,8,4] [] 0 0 0 0 7 rows_6567 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,3,6,8,4] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun row => row∈rows_6567) Q7Query2174Cells03.cell_196
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_6567
    intro row hRow
    have hMember : row∈rows_6563 := cover_6563 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_6567
    intro row hRow
    have hMember : row∈rows_6566 := cover_6566 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6568 : List EndpointRow := []

private theorem cover_6568 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 0 0 0 6 rows_6568 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 0 0 0 6
    [] (fun row => row∈rows_6568) Q7Query2475Cells02.cell_095
  intro edge hEdge
  cases hEdge

private def rows_6569 : List EndpointRow := (rows_5826.map (prependEndpoint 12)) ++ (rows_5827.map (prependEndpoint 12))

private theorem cover_6569 :
    PlainNodeCoverage [8,4] [] 1 0 1 0 3 rows_6569 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 0 1 0 3
    [(12,0,0),(12,0,1)] (fun row => row∈rows_6569) Q7Query2475Cells02.cell_096
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_6569
    intro row hRow
    have hMember : row∈rows_5826 := cover_5826 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_6569
    intro row hRow
    have hMember : row∈rows_5827 := cover_5827 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6570 : List EndpointRow := (rows_5687.map (prependEndpoint 16)) ++ (rows_5688.map (prependEndpoint 16))

private theorem cover_6570 :
    PlainNodeCoverage [8,4] [] 1 0 1 1 4 rows_6570 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 0 1 1 4
    [(16,1,0),(16,1,1)] (fun row => row∈rows_6570) Q7Query2475Cells02.cell_097
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_6570
    intro row hRow
    have hMember : row∈rows_5687 := cover_5687 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_6570
    intro row hRow
    have hMember : row∈rows_5688 := cover_5688 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6571 : List EndpointRow := (rows_6569.map (prependEndpoint 11)) ++ (rows_6570.map (prependEndpoint 11))

private theorem cover_6571 :
    PlainNodeCoverage [6,8,4] [] 0 0 1 0 3 rows_6571 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (fun row => row∈rows_6571) Q7Query2475Cells02.cell_098
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_6571
    intro row hRow
    have hMember : row∈rows_6569 := cover_6569 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_6571
    intro row hRow
    have hMember : row∈rows_6570 := cover_6570 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6572 : List EndpointRow := (rows_5821.map (prependEndpoint 2)) ++ (rows_5822.map (prependEndpoint 2))

private theorem cover_6572 :
    PlainNodeCoverage [8,4] [] 1 1 0 0 2 rows_6572 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 1 0 0 2
    [(2,0,0),(2,0,1)] (fun row => row∈rows_6572) Q7Query2475Cells02.cell_099
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_6572
    intro row hRow
    have hMember : row∈rows_5821 := cover_5821 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_6572
    intro row hRow
    have hMember : row∈rows_5822 := cover_5822 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6573 : List EndpointRow := (rows_5659.map (prependEndpoint 6)) ++ (rows_5660.map (prependEndpoint 6))

private theorem cover_6573 :
    PlainNodeCoverage [8,4] [] 1 1 0 1 3 rows_6573 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 1 0 1 3
    [(6,1,0),(6,1,1)] (fun row => row∈rows_6573) Q7Query2475Cells02.cell_100
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_6573
    intro row hRow
    have hMember : row∈rows_5659 := cover_5659 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_6573
    intro row hRow
    have hMember : row∈rows_5660 := cover_5660 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6574 : List EndpointRow := (rows_6572.map (prependEndpoint 16)) ++ (rows_6573.map (prependEndpoint 16))

private theorem cover_6574 :
    PlainNodeCoverage [6,8,4] [] 0 0 1 1 4 rows_6574 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (fun row => row∈rows_6574) Q7Query2475Cells02.cell_101
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_6574
    intro row hRow
    have hMember : row∈rows_6572 := cover_6572 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_6574
    intro row hRow
    have hMember : row∈rows_6573 := cover_6573 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6575 : List EndpointRow := (rows_6571.map (prependEndpoint 1)) ++ (rows_6574.map (prependEndpoint 1))

private theorem cover_6575 :
    PlainNodeCoverage [3,6,8,4] [] 0 0 0 0 0 rows_6575 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 0 0 0 0 0
    [(1,1,0),(1,1,1)] (fun row => row∈rows_6575) Q7Query2174Cells01.cell_052
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_6575
    intro row hRow
    have hMember : row∈rows_6571 := cover_6571 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_6575
    intro row hRow
    have hMember : row∈rows_6574 := cover_6574 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6576 : List EndpointRow := (rows_5815.map (prependEndpoint 12)) ++ (rows_5816.map (prependEndpoint 12))

private theorem cover_6576 :
    PlainNodeCoverage [8,4] [] 0 0 1 0 3 rows_6576 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 0 1 0 3
    [(12,1,0),(12,1,1)] (fun row => row∈rows_6576) Q7Query2475Cells02.cell_102
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_6576
    intro row hRow
    have hMember : row∈rows_5815 := cover_5815 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_6576
    intro row hRow
    have hMember : row∈rows_5816 := cover_5816 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6577 : List EndpointRow := (rows_5669.map (prependEndpoint 17)) ++ (rows_5670.map (prependEndpoint 17))

private theorem cover_6577 :
    PlainNodeCoverage [8,4] [] 0 0 1 1 4 rows_6577 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 0 1 1 4
    [(17,0,0),(17,0,1)] (fun row => row∈rows_6577) Q7Query2475Cells02.cell_103
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_6577
    intro row hRow
    have hMember : row∈rows_5669 := cover_5669 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_6577
    intro row hRow
    have hMember : row∈rows_5670 := cover_5670 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6578 : List EndpointRow := (rows_6576.map (prependEndpoint 1)) ++ (rows_6577.map (prependEndpoint 1))

private theorem cover_6578 :
    PlainNodeCoverage [6,8,4] [] 0 1 0 0 2 rows_6578 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (fun row => row∈rows_6578) Q7Query2475Cells02.cell_104
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_6578
    intro row hRow
    have hMember : row∈rows_6576 := cover_6576 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_6578
    intro row hRow
    have hMember : row∈rows_6577 := cover_6577 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6579 : List EndpointRow := (rows_5810.map (prependEndpoint 2)) ++ (rows_5811.map (prependEndpoint 2))

private theorem cover_6579 :
    PlainNodeCoverage [8,4] [] 0 1 0 0 2 rows_6579 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 1 0 0 2
    [(2,1,0),(2,1,1)] (fun row => row∈rows_6579) Q7Query2475Cells02.cell_105
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_6579
    intro row hRow
    have hMember : row∈rows_5810 := cover_5810 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_6579
    intro row hRow
    have hMember : row∈rows_5811 := cover_5811 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6580 : List EndpointRow := (rows_5656.map (prependEndpoint 7)) ++ (rows_5657.map (prependEndpoint 7))

private theorem cover_6580 :
    PlainNodeCoverage [8,4] [] 0 1 0 1 3 rows_6580 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 1 0 1 3
    [(7,0,0),(7,0,1)] (fun row => row∈rows_6580) Q7Query2475Cells02.cell_106
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_6580
    intro row hRow
    have hMember : row∈rows_5656 := cover_5656 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_6580
    intro row hRow
    have hMember : row∈rows_5657 := cover_5657 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6581 : List EndpointRow := (rows_6579.map (prependEndpoint 6)) ++ (rows_6580.map (prependEndpoint 6))

private theorem cover_6581 :
    PlainNodeCoverage [6,8,4] [] 0 1 0 1 3 rows_6581 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (fun row => row∈rows_6581) Q7Query2475Cells02.cell_107
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_6581
    intro row hRow
    have hMember : row∈rows_6579 := cover_6579 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_6581
    intro row hRow
    have hMember : row∈rows_6580 := cover_6580 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6582 : List EndpointRow := (rows_6578.map (prependEndpoint 6)) ++ (rows_6581.map (prependEndpoint 6))

private theorem cover_6582 :
    PlainNodeCoverage [3,6,8,4] [] 0 0 0 1 1 rows_6582 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 0 0 0 1 1
    [(6,0,0),(6,0,1)] (fun row => row∈rows_6582) Q7Query2174Cells01.cell_053
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_6582
    intro row hRow
    have hMember : row∈rows_6578 := cover_6578 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_6582
    intro row hRow
    have hMember : row∈rows_6581 := cover_6581 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6583 : List EndpointRow := (rows_6575.map (prependEndpoint 0)) ++ (rows_6582.map (prependEndpoint 0))

private theorem cover_6583 :
    PlainNodeCoverage [9,3,6,8,4] [] 0 1 0 0 8 rows_6583 := by
  apply prefix_cons_cover_of_edges 9 [3,6,8,4] [] 0 1 0 0 8
    [(0,0,0),(0,0,1)] (fun row => row∈rows_6583) Q7Query2475Cells02.cell_108
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_6583
    intro row hRow
    have hMember : row∈rows_6575 := cover_6575 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_6583
    intro row hRow
    have hMember : row∈rows_6582 := cover_6582 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6584 : List EndpointRow := (rows_5810.map (prependEndpoint 2)) ++ (rows_5811.map (prependEndpoint 2))

private theorem cover_6584 :
    PlainNodeCoverage [8,4] [] 0 0 0 0 3 rows_6584 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 0 0 0 3
    [(2,1,0),(2,1,1)] (fun row => row∈rows_6584) Q7Query2475Cells02.cell_109
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_6584
    intro row hRow
    have hMember : row∈rows_5810 := cover_5810 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_6584
    intro row hRow
    have hMember : row∈rows_5811 := cover_5811 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6585 : List EndpointRow := (rows_5656.map (prependEndpoint 7)) ++ (rows_5657.map (prependEndpoint 7))

private theorem cover_6585 :
    PlainNodeCoverage [8,4] [] 0 0 0 1 4 rows_6585 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 0 0 1 4
    [(7,0,0),(7,0,1)] (fun row => row∈rows_6585) Q7Query2475Cells02.cell_110
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_6585
    intro row hRow
    have hMember : row∈rows_5656 := cover_5656 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_6585
    intro row hRow
    have hMember : row∈rows_5657 := cover_5657 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6586 : List EndpointRow := (rows_6584.map (prependEndpoint 1)) ++ (rows_6585.map (prependEndpoint 1))

private theorem cover_6586 :
    PlainNodeCoverage [6,8,4] [] 1 1 0 0 2 rows_6586 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (fun row => row∈rows_6586) Q7Query2475Cells02.cell_111
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_6586
    intro row hRow
    have hMember : row∈rows_6584 := cover_6584 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_6586
    intro row hRow
    have hMember : row∈rows_6585 := cover_6585 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6587 : List EndpointRow := (rows_5815.map (prependEndpoint 12)) ++ (rows_5816.map (prependEndpoint 12))

private theorem cover_6587 :
    PlainNodeCoverage [8,4] [] 0 1 1 0 2 rows_6587 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 1 1 0 2
    [(12,1,0),(12,1,1)] (fun row => row∈rows_6587) Q7Query2475Cells02.cell_112
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_6587
    intro row hRow
    have hMember : row∈rows_5815 := cover_5815 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_6587
    intro row hRow
    have hMember : row∈rows_5816 := cover_5816 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6588 : List EndpointRow := (rows_5669.map (prependEndpoint 17)) ++ (rows_5670.map (prependEndpoint 17))

private theorem cover_6588 :
    PlainNodeCoverage [8,4] [] 0 1 1 1 3 rows_6588 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 0 1 1 1 3
    [(17,0,0),(17,0,1)] (fun row => row∈rows_6588) Q7Query2475Cells02.cell_113
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_6588
    intro row hRow
    have hMember : row∈rows_5669 := cover_5669 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_6588
    intro row hRow
    have hMember : row∈rows_5670 := cover_5670 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6589 : List EndpointRow := (rows_6587.map (prependEndpoint 5)) ++ (rows_6588.map (prependEndpoint 5))

private theorem cover_6589 :
    PlainNodeCoverage [6,8,4] [] 1 1 0 1 3 rows_6589 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (fun row => row∈rows_6589) Q7Query2475Cells02.cell_114
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_6589
    intro row hRow
    have hMember : row∈rows_6587 := cover_6587 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_6589
    intro row hRow
    have hMember : row∈rows_6588 := cover_6588 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6590 : List EndpointRow := (rows_6586.map (prependEndpoint 16)) ++ (rows_6589.map (prependEndpoint 16))

private theorem cover_6590 :
    PlainNodeCoverage [3,6,8,4] [] 0 1 1 1 0 rows_6590 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 0 1 1 1 0
    [(16,0,0),(16,0,1)] (fun row => row∈rows_6590) Q7Query2174Cells01.cell_057
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_6590
    intro row hRow
    have hMember : row∈rows_6586 := cover_6586 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_6590
    intro row hRow
    have hMember : row∈rows_6589 := cover_6589 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6591 : List EndpointRow := (rows_6590.map (prependEndpoint 4))

private theorem cover_6591 :
    PlainNodeCoverage [9,3,6,8,4] [] 0 1 0 1 9 rows_6591 := by
  apply prefix_cons_cover_of_edges 9 [3,6,8,4] [] 0 1 0 1 9
    [(4,1,1)] (fun row => row∈rows_6591) Q7Query2475Cells02.cell_115
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 0 1 1 1 0 →
          prependEndpoint 4 row∈rows_6591
    intro row hRow
    have hMember : row∈rows_6590 := cover_6590 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_6592 : List EndpointRow := (rows_6583.map (prependEndpoint 9)) ++ (rows_6591.map (prependEndpoint 9))

private theorem cover_6592 :
    PlainNodeCoverage [8,9,3,6,8,4] [] 0 0 0 1 0 rows_6592 := by
  apply prefix_cons_cover_of_edges 8 [9,3,6,8,4] [] 0 0 0 1 0
    [(9,0,0),(9,0,1)] (fun row => row∈rows_6592) Q7Query2475Cells02.cell_116
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,3,6,8,4] [] 0 1 0 0 8 →
          prependEndpoint 9 row∈rows_6592
    intro row hRow
    have hMember : row∈rows_6583 := cover_6583 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,3,6,8,4] [] 0 1 0 1 9 →
          prependEndpoint 9 row∈rows_6592
    intro row hRow
    have hMember : row∈rows_6591 := cover_6591 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6593 : List EndpointRow := (rows_6576.map (prependEndpoint 1)) ++ (rows_6577.map (prependEndpoint 1))

private theorem cover_6593 :
    PlainNodeCoverage [6,8,4] [] 0 0 0 0 3 rows_6593 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (fun row => row∈rows_6593) Q7Query2475Cells02.cell_117
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_6593
    intro row hRow
    have hMember : row∈rows_6576 := cover_6576 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_6593
    intro row hRow
    have hMember : row∈rows_6577 := cover_6577 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6594 : List EndpointRow := (rows_6579.map (prependEndpoint 6)) ++ (rows_6580.map (prependEndpoint 6))

private theorem cover_6594 :
    PlainNodeCoverage [6,8,4] [] 0 0 0 1 4 rows_6594 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (fun row => row∈rows_6594) Q7Query2475Cells02.cell_118
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_6594
    intro row hRow
    have hMember : row∈rows_6579 := cover_6579 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_6594
    intro row hRow
    have hMember : row∈rows_6580 := cover_6580 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6595 : List EndpointRow := (rows_6593.map (prependEndpoint 1)) ++ (rows_6594.map (prependEndpoint 1))

private theorem cover_6595 :
    PlainNodeCoverage [3,6,8,4] [] 1 0 0 0 0 rows_6595 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 1 0 0 0 0
    [(1,0,0),(1,0,1)] (fun row => row∈rows_6595) Q7Query2174Cells01.cell_045
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_6595
    intro row hRow
    have hMember : row∈rows_6593 := cover_6593 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_6595
    intro row hRow
    have hMember : row∈rows_6594 := cover_6594 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6596 : List EndpointRow := (rows_6569.map (prependEndpoint 11)) ++ (rows_6570.map (prependEndpoint 11))

private theorem cover_6596 :
    PlainNodeCoverage [6,8,4] [] 0 1 1 0 2 rows_6596 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (fun row => row∈rows_6596) Q7Query2475Cells02.cell_119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_6596
    intro row hRow
    have hMember : row∈rows_6569 := cover_6569 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_6596
    intro row hRow
    have hMember : row∈rows_6570 := cover_6570 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6597 : List EndpointRow := (rows_6572.map (prependEndpoint 16)) ++ (rows_6573.map (prependEndpoint 16))

private theorem cover_6597 :
    PlainNodeCoverage [6,8,4] [] 0 1 1 1 3 rows_6597 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (fun row => row∈rows_6597) Q7Query2475Cells02.cell_120
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_6597
    intro row hRow
    have hMember : row∈rows_6572 := cover_6572 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_6597
    intro row hRow
    have hMember : row∈rows_6573 := cover_6573 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6598 : List EndpointRow := (rows_6596.map (prependEndpoint 5)) ++ (rows_6597.map (prependEndpoint 5))

private theorem cover_6598 :
    PlainNodeCoverage [3,6,8,4] [] 1 0 0 1 1 rows_6598 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 1 0 0 1 1
    [(5,1,0),(5,1,1)] (fun row => row∈rows_6598) Q7Query2174Cells01.cell_046
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_6598
    intro row hRow
    have hMember : row∈rows_6596 := cover_6596 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_6598
    intro row hRow
    have hMember : row∈rows_6597 := cover_6597 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6599 : List EndpointRow := (rows_6595.map (prependEndpoint 10)) ++ (rows_6598.map (prependEndpoint 10))

private theorem cover_6599 :
    PlainNodeCoverage [9,3,6,8,4] [] 0 1 1 0 8 rows_6599 := by
  apply prefix_cons_cover_of_edges 9 [3,6,8,4] [] 0 1 1 0 8
    [(10,0,0),(10,0,1)] (fun row => row∈rows_6599) Q7Query2475Cells02.cell_121
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_6599
    intro row hRow
    have hMember : row∈rows_6595 := cover_6595 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_6599
    intro row hRow
    have hMember : row∈rows_6598 := cover_6598 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6600 : List EndpointRow := (rows_5821.map (prependEndpoint 2)) ++ (rows_5822.map (prependEndpoint 2))

private theorem cover_6600 :
    PlainNodeCoverage [8,4] [] 1 0 0 0 3 rows_6600 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 0 0 0 3
    [(2,0,0),(2,0,1)] (fun row => row∈rows_6600) Q7Query2475Cells02.cell_122
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_6600
    intro row hRow
    have hMember : row∈rows_5821 := cover_5821 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_6600
    intro row hRow
    have hMember : row∈rows_5822 := cover_5822 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6601 : List EndpointRow := (rows_5659.map (prependEndpoint 6)) ++ (rows_5660.map (prependEndpoint 6))

private theorem cover_6601 :
    PlainNodeCoverage [8,4] [] 1 0 0 1 4 rows_6601 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 0 0 1 4
    [(6,1,0),(6,1,1)] (fun row => row∈rows_6601) Q7Query2475Cells02.cell_123
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_6601
    intro row hRow
    have hMember : row∈rows_5659 := cover_5659 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_6601
    intro row hRow
    have hMember : row∈rows_5660 := cover_5660 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6602 : List EndpointRow := (rows_6600.map (prependEndpoint 11)) ++ (rows_6601.map (prependEndpoint 11))

private theorem cover_6602 :
    PlainNodeCoverage [6,8,4] [] 1 1 1 0 2 rows_6602 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (fun row => row∈rows_6602) Q7Query2475Cells02.cell_124
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_6602
    intro row hRow
    have hMember : row∈rows_6600 := cover_6600 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_6602
    intro row hRow
    have hMember : row∈rows_6601 := cover_6601 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6603 : List EndpointRow := (rows_5826.map (prependEndpoint 12)) ++ (rows_5827.map (prependEndpoint 12))

private theorem cover_6603 :
    PlainNodeCoverage [8,4] [] 1 1 1 0 2 rows_6603 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 1 1 0 2
    [(12,0,0),(12,0,1)] (fun row => row∈rows_6603) Q7Query2475Cells02.cell_125
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_6603
    intro row hRow
    have hMember : row∈rows_5826 := cover_5826 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_6603
    intro row hRow
    have hMember : row∈rows_5827 := cover_5827 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6604 : List EndpointRow := (rows_5687.map (prependEndpoint 16)) ++ (rows_5688.map (prependEndpoint 16))

private theorem cover_6604 :
    PlainNodeCoverage [8,4] [] 1 1 1 1 3 rows_6604 := by
  apply prefix_cons_cover_of_edges 8 [4] [] 1 1 1 1 3
    [(16,1,0),(16,1,1)] (fun row => row∈rows_6604) Q7Query2475Cells02.cell_126
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_6604
    intro row hRow
    have hMember : row∈rows_5687 := cover_5687 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_6604
    intro row hRow
    have hMember : row∈rows_5688 := cover_5688 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6605 : List EndpointRow := (rows_6603.map (prependEndpoint 15)) ++ (rows_6604.map (prependEndpoint 15))

private theorem cover_6605 :
    PlainNodeCoverage [6,8,4] [] 1 1 1 1 3 rows_6605 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (fun row => row∈rows_6605) Q7Query2475Cells02.cell_127
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_6605
    intro row hRow
    have hMember : row∈rows_6603 := cover_6603 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_6605
    intro row hRow
    have hMember : row∈rows_6604 := cover_6604 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6606 : List EndpointRow := (rows_6602.map (prependEndpoint 15)) ++ (rows_6605.map (prependEndpoint 15))

private theorem cover_6606 :
    PlainNodeCoverage [3,6,8,4] [] 1 1 1 1 0 rows_6606 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 1 1 1 1 0
    [(15,1,0),(15,1,1)] (fun row => row∈rows_6606) Q7Query2174Cells01.cell_072
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_6606
    intro row hRow
    have hMember : row∈rows_6602 := cover_6602 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_6606
    intro row hRow
    have hMember : row∈rows_6605 := cover_6605 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6607 : List EndpointRow := (rows_6590.map (prependEndpoint 9)) ++ (rows_6606.map (prependEndpoint 14))

private theorem cover_6607 :
    PlainNodeCoverage [9,3,6,8,4] [] 0 1 1 1 9 rows_6607 := by
  apply prefix_cons_cover_of_edges 9 [3,6,8,4] [] 0 1 1 1 9
    [(9,1,1),(14,1,1)] (fun row => row∈rows_6607) Q7Query2475Cells02.cell_128
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 0 1 1 1 0 →
          prependEndpoint 9 row∈rows_6607
    intro row hRow
    have hMember : row∈rows_6590 := cover_6590 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 1 1 1 1 0 →
          prependEndpoint 14 row∈rows_6607
    intro row hRow
    have hMember : row∈rows_6606 := cover_6606 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6608 : List EndpointRow := (rows_6599.map (prependEndpoint 8)) ++ (rows_6607.map (prependEndpoint 8))

private theorem cover_6608 :
    PlainNodeCoverage [8,9,3,6,8,4] [] 1 0 0 1 0 rows_6608 := by
  apply prefix_cons_cover_of_edges 8 [9,3,6,8,4] [] 1 0 0 1 0
    [(8,1,0),(8,1,1)] (fun row => row∈rows_6608) Q7Query2475Cells02.cell_129
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,3,6,8,4] [] 0 1 1 0 8 →
          prependEndpoint 8 row∈rows_6608
    intro row hRow
    have hMember : row∈rows_6599 := cover_6599 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,3,6,8,4] [] 0 1 1 1 9 →
          prependEndpoint 8 row∈rows_6608
    intro row hRow
    have hMember : row∈rows_6607 := cover_6607 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6609 : List EndpointRow := (rows_6592.map (prependEndpoint 4)) ++ (rows_6608.map (prependEndpoint 9))

private theorem cover_6609 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 0 0 1 7 rows_6609 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 0 0 1 7
    [(4,0,1),(9,0,1)] (fun row => row∈rows_6609) Q7Query2475Cells02.cell_130
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,3,6,8,4] [] 0 0 0 1 0 →
          prependEndpoint 4 row∈rows_6609
    intro row hRow
    have hMember : row∈rows_6592 := cover_6592 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,3,6,8,4] [] 1 0 0 1 0 →
          prependEndpoint 9 row∈rows_6609
    intro row hRow
    have hMember : row∈rows_6608 := cover_6608 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6610 : List EndpointRow := (rows_6568.map (prependEndpoint 13)) ++ (rows_6609.map (prependEndpoint 13))

private theorem cover_6610 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 0 1 1 0 5 rows_6610 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈rows_6610) Q7Query2174Cells03.cell_203
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_6610
    intro row hRow
    have hMember : row∈rows_6568 := cover_6568 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_6610
    intro row hRow
    have hMember : row∈rows_6609 := cover_6609 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6611 : List EndpointRow := []

private theorem cover_6611 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 1 1 0 5 rows_6611 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 1 1 0 5
    [] (fun row => row∈rows_6611) Q7Query2475Cells02.cell_131
  intro edge hEdge
  cases hEdge

private def rows_6612 : List EndpointRow := []

private theorem cover_6612 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 1 1 1 6 rows_6612 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 1 1 1 6
    [] (fun row => row∈rows_6612) Q7Query2475Cells02.cell_132
  intro edge hEdge
  cases hEdge

private def rows_6613 : List EndpointRow := (rows_6611.map (prependEndpoint 17)) ++ (rows_6612.map (prependEndpoint 17))

private theorem cover_6613 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 0 1 1 1 6 rows_6613 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈rows_6613) Q7Query2174Cells03.cell_210
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_6613
    intro row hRow
    have hMember : row∈rows_6611 := cover_6611 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_6613
    intro row hRow
    have hMember : row∈rows_6612 := cover_6612 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6614 : List EndpointRow := (rows_6610.map (prependEndpoint 7)) ++ (rows_6613.map (prependEndpoint 7))

private theorem cover_6614 :
    PlainNodeCoverage [13,12,16,8,9,3,6,8,4] [] 0 0 0 1 8 rows_6614 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,3,6,8,4] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun row => row∈rows_6614) Q7Query2174Cells03.cell_211
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_6614
    intro row hRow
    have hMember : row∈rows_6610 := cover_6610 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_6614
    intro row hRow
    have hMember : row∈rows_6613 := cover_6613 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6615 : List EndpointRow := (rows_6567.map (prependEndpoint 3)) ++ (rows_6614.map (prependEndpoint 3))

private theorem cover_6615 :
    PlainNodeCoverage [8,13,12,16,8,9,3,6,8,4] [] 1 0 0 0 1 rows_6615 := by
  apply prefix_cons_cover_of_edges 8 [13,12,16,8,9,3,6,8,4] [] 1 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈rows_6615) Q7Query2174Cells03.cell_212
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,3,6,8,4] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈rows_6615
    intro row hRow
    have hMember : row∈rows_6567 := cover_6567 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,3,6,8,4] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈rows_6615
    intro row hRow
    have hMember : row∈rows_6614 := cover_6614 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6616 : List EndpointRow := []

private theorem cover_6616 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 0 1 0 6 rows_6616 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 0 1 0 6
    [] (fun row => row∈rows_6616) Q7Query2475Cells02.cell_133
  intro edge hEdge
  cases hEdge

private def rows_6617 : List EndpointRow := (rows_6584.map (prependEndpoint 1)) ++ (rows_6585.map (prependEndpoint 1))

private theorem cover_6617 :
    PlainNodeCoverage [6,8,4] [] 1 0 0 0 3 rows_6617 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (fun row => row∈rows_6617) Q7Query2475Cells02.cell_134
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_6617
    intro row hRow
    have hMember : row∈rows_6584 := cover_6584 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_6617
    intro row hRow
    have hMember : row∈rows_6585 := cover_6585 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6618 : List EndpointRow := (rows_6587.map (prependEndpoint 5)) ++ (rows_6588.map (prependEndpoint 5))

private theorem cover_6618 :
    PlainNodeCoverage [6,8,4] [] 1 0 0 1 4 rows_6618 := by
  apply prefix_cons_cover_of_edges 6 [8,4] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (fun row => row∈rows_6618) Q7Query2475Cells02.cell_135
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_6618
    intro row hRow
    have hMember : row∈rows_6587 := cover_6587 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_6618
    intro row hRow
    have hMember : row∈rows_6588 := cover_6588 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6619 : List EndpointRow := (rows_6617.map (prependEndpoint 11)) ++ (rows_6618.map (prependEndpoint 11))

private theorem cover_6619 :
    PlainNodeCoverage [3,6,8,4] [] 1 0 1 0 0 rows_6619 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 1 0 1 0 0
    [(11,0,0),(11,0,1)] (fun row => row∈rows_6619) Q7Query2174Cells01.cell_026
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_6619
    intro row hRow
    have hMember : row∈rows_6617 := cover_6617 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_6619
    intro row hRow
    have hMember : row∈rows_6618 := cover_6618 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6620 : List EndpointRow := (rows_6602.map (prependEndpoint 15)) ++ (rows_6605.map (prependEndpoint 15))

private theorem cover_6620 :
    PlainNodeCoverage [3,6,8,4] [] 1 0 1 1 1 rows_6620 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 1 0 1 1 1
    [(15,1,0),(15,1,1)] (fun row => row∈rows_6620) Q7Query2174Cells01.cell_029
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_6620
    intro row hRow
    have hMember : row∈rows_6602 := cover_6602 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_6620
    intro row hRow
    have hMember : row∈rows_6605 := cover_6605 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6621 : List EndpointRow := (rows_6619.map (prependEndpoint 9)) ++ (rows_6620.map (prependEndpoint 9))

private theorem cover_6621 :
    PlainNodeCoverage [9,3,6,8,4] [] 1 1 1 0 8 rows_6621 := by
  apply prefix_cons_cover_of_edges 9 [3,6,8,4] [] 1 1 1 0 8
    [(9,1,0),(9,1,1)] (fun row => row∈rows_6621) Q7Query2475Cells02.cell_136
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_6621
    intro row hRow
    have hMember : row∈rows_6619 := cover_6619 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_6621
    intro row hRow
    have hMember : row∈rows_6620 := cover_6620 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6622 : List EndpointRow := (rows_6596.map (prependEndpoint 5)) ++ (rows_6597.map (prependEndpoint 5))

private theorem cover_6622 :
    PlainNodeCoverage [3,6,8,4] [] 1 1 0 1 0 rows_6622 := by
  apply prefix_cons_cover_of_edges 3 [6,8,4] [] 1 1 0 1 0
    [(5,1,0),(5,1,1)] (fun row => row∈rows_6622) Q7Query2174Cells01.cell_039
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_6622
    intro row hRow
    have hMember : row∈rows_6596 := cover_6596 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,8,4] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_6622
    intro row hRow
    have hMember : row∈rows_6597 := cover_6597 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6623 : List EndpointRow := (rows_6622.map (prependEndpoint 14))

private theorem cover_6623 :
    PlainNodeCoverage [9,3,6,8,4] [] 1 1 1 1 9 rows_6623 := by
  apply prefix_cons_cover_of_edges 9 [3,6,8,4] [] 1 1 1 1 9
    [(14,0,1)] (fun row => row∈rows_6623) Q7Query2475Cells02.cell_137
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,6,8,4] [] 1 1 0 1 0 →
          prependEndpoint 14 row∈rows_6623
    intro row hRow
    have hMember : row∈rows_6622 := cover_6622 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_6624 : List EndpointRow := (rows_6621.map (prependEndpoint 18)) ++ (rows_6623.map (prependEndpoint 18))

private theorem cover_6624 :
    PlainNodeCoverage [8,9,3,6,8,4] [] 1 0 1 1 0 rows_6624 := by
  apply prefix_cons_cover_of_edges 8 [9,3,6,8,4] [] 1 0 1 1 0
    [(18,1,0),(18,1,1)] (fun row => row∈rows_6624) Q7Query2475Cells02.cell_138
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,3,6,8,4] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_6624
    intro row hRow
    have hMember : row∈rows_6621 := cover_6621 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,3,6,8,4] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_6624
    intro row hRow
    have hMember : row∈rows_6623 := cover_6623 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6625 : List EndpointRow := (rows_6561.map (prependEndpoint 9)) ++ (rows_6624.map (prependEndpoint 14))

private theorem cover_6625 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 0 1 1 7 rows_6625 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 0 1 1 7
    [(9,1,1),(14,1,1)] (fun row => row∈rows_6625) Q7Query2475Cells02.cell_139
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,3,6,8,4] [] 0 0 1 1 0 →
          prependEndpoint 9 row∈rows_6625
    intro row hRow
    have hMember : row∈rows_6561 := cover_6561 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,3,6,8,4] [] 1 0 1 1 0 →
          prependEndpoint 14 row∈rows_6625
    intro row hRow
    have hMember : row∈rows_6624 := cover_6624 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6626 : List EndpointRow := (rows_6616.map (prependEndpoint 2)) ++ (rows_6625.map (prependEndpoint 2))

private theorem cover_6626 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 1 0 0 0 6 rows_6626 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_6626) Q7Query2174Cells03.cell_215
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_6626
    intro row hRow
    have hMember : row∈rows_6616 := cover_6616 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_6626
    intro row hRow
    have hMember : row∈rows_6625 := cover_6625 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6627 : List EndpointRow := []

private theorem cover_6627 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 1 0 0 5 rows_6627 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 1 0 0 5
    [] (fun row => row∈rows_6627) Q7Query2475Cells02.cell_140
  intro edge hEdge
  cases hEdge

private def rows_6628 : List EndpointRow := []

private theorem cover_6628 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 0 1 0 1 6 rows_6628 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 0 1 0 1 6
    [] (fun row => row∈rows_6628) Q7Query2475Cells02.cell_141
  intro edge hEdge
  cases hEdge

private def rows_6629 : List EndpointRow := (rows_6627.map (prependEndpoint 7)) ++ (rows_6628.map (prependEndpoint 7))

private theorem cover_6629 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 1 0 0 1 7 rows_6629 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_6629) Q7Query2174Cells03.cell_218
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_6629
    intro row hRow
    have hMember : row∈rows_6627 := cover_6627 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_6629
    intro row hRow
    have hMember : row∈rows_6628 := cover_6628 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6630 : List EndpointRow := (rows_6626.map (prependEndpoint 13)) ++ (rows_6629.map (prependEndpoint 13))

private theorem cover_6630 :
    PlainNodeCoverage [13,12,16,8,9,3,6,8,4] [] 0 1 1 0 6 rows_6630 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,3,6,8,4] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈rows_6630) Q7Query2174Cells03.cell_219
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_6630
    intro row hRow
    have hMember : row∈rows_6626 := cover_6626 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_6630
    intro row hRow
    have hMember : row∈rows_6629 := cover_6629 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6631 : List EndpointRow := []

private theorem cover_6631 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 0 1 0 6 rows_6631 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 0 1 0 6
    [] (fun row => row∈rows_6631) Q7Query2475Cells02.cell_142
  intro edge hEdge
  cases hEdge

private def rows_6632 : List EndpointRow := (rows_6608.map (prependEndpoint 14))

private theorem cover_6632 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 0 1 1 7 rows_6632 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 0 1 1 7
    [(14,0,1)] (fun row => row∈rows_6632) Q7Query2475Cells02.cell_143
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,9,3,6,8,4] [] 1 0 0 1 0 →
          prependEndpoint 14 row∈rows_6632
    intro row hRow
    have hMember : row∈rows_6608 := cover_6608 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_6633 : List EndpointRow := (rows_6631.map (prependEndpoint 12)) ++ (rows_6632.map (prependEndpoint 12))

private theorem cover_6633 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 1 1 1 0 5 rows_6633 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈rows_6633) Q7Query2174Cells03.cell_222
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_6633
    intro row hRow
    have hMember : row∈rows_6631 := cover_6631 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_6633
    intro row hRow
    have hMember : row∈rows_6632 := cover_6632 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6634 : List EndpointRow := []

private theorem cover_6634 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 1 0 0 5 rows_6634 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 1 0 0 5
    [] (fun row => row∈rows_6634) Q7Query2475Cells02.cell_144
  intro edge hEdge
  cases hEdge

private def rows_6635 : List EndpointRow := []

private theorem cover_6635 :
    PlainNodeCoverage [16,8,9,3,6,8,4] [] 1 1 0 1 6 rows_6635 := by
  apply prefix_cons_cover_of_edges 16 [8,9,3,6,8,4] [] 1 1 0 1 6
    [] (fun row => row∈rows_6635) Q7Query2475Cells02.cell_145
  intro edge hEdge
  cases hEdge

private def rows_6636 : List EndpointRow := (rows_6634.map (prependEndpoint 17)) ++ (rows_6635.map (prependEndpoint 17))

private theorem cover_6636 :
    PlainNodeCoverage [12,16,8,9,3,6,8,4] [] 1 1 1 1 6 rows_6636 := by
  apply prefix_cons_cover_of_edges 12 [16,8,9,3,6,8,4] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈rows_6636) Q7Query2174Cells03.cell_225
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_6636
    intro row hRow
    have hMember : row∈rows_6634 := cover_6634 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,8,9,3,6,8,4] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_6636
    intro row hRow
    have hMember : row∈rows_6635 := cover_6635 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6637 : List EndpointRow := (rows_6633.map (prependEndpoint 17)) ++ (rows_6636.map (prependEndpoint 17))

private theorem cover_6637 :
    PlainNodeCoverage [13,12,16,8,9,3,6,8,4] [] 0 1 1 1 7 rows_6637 := by
  apply prefix_cons_cover_of_edges 13 [12,16,8,9,3,6,8,4] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈rows_6637) Q7Query2174Cells03.cell_226
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_6637
    intro row hRow
    have hMember : row∈rows_6633 := cover_6633 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,16,8,9,3,6,8,4] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_6637
    intro row hRow
    have hMember : row∈rows_6636 := cover_6636 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_6638 : List EndpointRow := (rows_6630.map (prependEndpoint 7)) ++ (rows_6637.map (prependEndpoint 7))

private theorem cover_6638 :
    PlainNodeCoverage [8,13,12,16,8,9,3,6,8,4] [] 1 0 0 1 2 rows_6638 := by
  apply prefix_cons_cover_of_edges 8 [13,12,16,8,9,3,6,8,4] [] 1 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈rows_6638) Q7Query2174Cells03.cell_227
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,3,6,8,4] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈rows_6638
    intro row hRow
    have hMember : row∈rows_6630 := cover_6630 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,12,16,8,9,3,6,8,4] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈rows_6638
    intro row hRow
    have hMember : row∈rows_6637 := cover_6637 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def memoRows : List EndpointRow := rows_6615++rows_6638

theorem memo_plain_cover :
    ∀ row : EndpointRow, row∈invWithPorts savedTarget [] 1 0 1 → row∈memoRows := by
  apply inv_with_ports_cover savedTarget [] 1 0 1 (fun row => row∈memoRows)
  · intro row hRow
    exact List.mem_append.mpr (Or.inl (cover_6615 row hRow))
  · intro row hRow
    exact List.mem_append.mpr (Or.inr (cover_6638 row hRow))

theorem memo_terminal_cover_all :
    memoRows.all (fun row => if terminal16ExactPrefixPossible row.1 1 row.2.1=true
      then decide (row∈savedOutputs) else true)=true := by
  decide

theorem saved_query142_memoized_coverage :
    FilteredEndpointCoverage [8,13,12,16,8,9,3,6,8,4] [] 1 0 1 1 savedOutputs := by
  intro row hRow hCheck
  have hFinite : row∈memoRows := memo_plain_cover row hRow
  have hDecision := (List.all_eq_true.mp memo_terminal_cover_all) row hFinite
  rw [if_pos hCheck] at hDecision
  exact of_decide_eq_true hDecision

#print axioms cover_8
#print axioms cover_9
#print axioms cover_10
#print axioms cover_11
#print axioms cover_5656
#print axioms cover_5657
#print axioms cover_5659
#print axioms cover_5660
#print axioms cover_5669
#print axioms cover_5670
#print axioms cover_5687
#print axioms cover_5688
#print axioms cover_5810
#print axioms cover_5811
#print axioms cover_5815
#print axioms cover_5816
#print axioms cover_5821
#print axioms cover_5822
#print axioms cover_5826
#print axioms cover_5827
#print axioms cover_6560
#print axioms cover_6561
#print axioms cover_6562
#print axioms cover_6563
#print axioms cover_6564
#print axioms cover_6565
#print axioms cover_6566
#print axioms cover_6567
#print axioms cover_6568
#print axioms cover_6569
#print axioms cover_6570
#print axioms cover_6571
#print axioms cover_6572
#print axioms cover_6573
#print axioms cover_6574
#print axioms cover_6575
#print axioms cover_6576
#print axioms cover_6577
#print axioms cover_6578
#print axioms cover_6579
#print axioms cover_6580
#print axioms cover_6581
#print axioms cover_6582
#print axioms cover_6583
#print axioms cover_6584
#print axioms cover_6585
#print axioms cover_6586
#print axioms cover_6587
#print axioms cover_6588
#print axioms cover_6589
#print axioms cover_6590
#print axioms cover_6591
#print axioms cover_6592
#print axioms cover_6593
#print axioms cover_6594
#print axioms cover_6595
#print axioms cover_6596
#print axioms cover_6597
#print axioms cover_6598
#print axioms cover_6599
#print axioms cover_6600
#print axioms cover_6601
#print axioms cover_6602
#print axioms cover_6603
#print axioms cover_6604
#print axioms cover_6605
#print axioms cover_6606
#print axioms cover_6607
#print axioms cover_6608
#print axioms cover_6609
#print axioms cover_6610
#print axioms cover_6611
#print axioms cover_6612
#print axioms cover_6613
#print axioms cover_6614
#print axioms cover_6615
#print axioms cover_6616
#print axioms cover_6617
#print axioms cover_6618
#print axioms cover_6619
#print axioms cover_6620
#print axioms cover_6621
#print axioms cover_6622
#print axioms cover_6623
#print axioms cover_6624
#print axioms cover_6625
#print axioms cover_6626
#print axioms cover_6627
#print axioms cover_6628
#print axioms cover_6629
#print axioms cover_6630
#print axioms cover_6631
#print axioms cover_6632
#print axioms cover_6633
#print axioms cover_6634
#print axioms cover_6635
#print axioms cover_6636
#print axioms cover_6637
#print axioms cover_6638
#print axioms memo_plain_cover
#print axioms memo_terminal_cover_all
#print axioms saved_query142_memoized_coverage

end Q5MemoizedFilteredQuery142
end UniformCapLeftTailDynamics
