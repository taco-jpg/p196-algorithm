import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q1 query6236 coverage from recorded child identifiers.
The complete original terminal alternative is retained.
Local equations contain one cell only; the final check uses only the
finite node-output list. No computational mask is a proof premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeSaved6236PrefixCover

def query6236Target : List Nat := [12,17,14,7,10,12,3,14,8,14]
def query6236Alternatives : List EndpointRow :=
  [([13,18,16,15,8,6,14,11,11,14],0,1)]

private def rows_151 : List EndpointRow := [([],1,1)]

private theorem cover_151 :
    PlainNodeCoverage [] [] 0 0 1 1 0 rows_151 :=
  plain_node_nil [] 0 0 1 1 0 rows_151 List.mem_cons_self

private def rows_152 : List EndpointRow := [([],1,1)]

private theorem cover_152 :
    PlainNodeCoverage [] [] 1 0 1 1 0 rows_152 :=
  plain_node_nil [] 1 0 1 1 0 rows_152 List.mem_cons_self

private def rows_153 : List EndpointRow := [([],0,1)]

private theorem cover_153 :
    PlainNodeCoverage [] [] 1 0 0 1 0 rows_153 :=
  plain_node_nil [] 1 0 0 1 0 rows_153 List.mem_cons_self

private def rows_154 : List EndpointRow := [([],0,1)]

private theorem cover_154 :
    PlainNodeCoverage [] [] 0 0 0 1 0 rows_154 :=
  plain_node_nil [] 0 0 0 1 0 rows_154 List.mem_cons_self

private def rows_19799 : List EndpointRow := []

private theorem edges_19799 :
    prefixPortTransitions 14 [] 1 1 1 0 3=[] := by
  decide

private theorem cover_19799 :
    PlainNodeCoverage [14] [] 1 1 1 0 3 rows_19799 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 1 0 3
    [] (fun row => row∈rows_19799) edges_19799
  intro edge hEdge
  cases hEdge

private def rows_19800 : List EndpointRow := []

private theorem edges_19800 :
    prefixPortTransitions 14 [] 1 1 1 1 4=[] := by
  decide

private theorem cover_19800 :
    PlainNodeCoverage [14] [] 1 1 1 1 4 rows_19800 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 1 1 4
    [] (fun row => row∈rows_19800) edges_19800
  intro edge hEdge
  cases hEdge

private def rows_19802 : List EndpointRow := []

private theorem edges_19802 :
    prefixPortTransitions 14 [] 1 1 0 0 3=[] := by
  decide

private theorem cover_19802 :
    PlainNodeCoverage [14] [] 1 1 0 0 3 rows_19802 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 0 0 3
    [] (fun row => row∈rows_19802) edges_19802
  intro edge hEdge
  cases hEdge

private def rows_19803 : List EndpointRow := []

private theorem edges_19803 :
    prefixPortTransitions 14 [] 1 1 0 1 4=[] := by
  decide

private theorem cover_19803 :
    PlainNodeCoverage [14] [] 1 1 0 1 4 rows_19803 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 1 0 1 4
    [] (fun row => row∈rows_19803) edges_19803
  intro edge hEdge
  cases hEdge

private def rows_19806 : List EndpointRow := []

private theorem edges_19806 :
    prefixPortTransitions 14 [] 0 1 0 0 3=[] := by
  decide

private theorem cover_19806 :
    PlainNodeCoverage [14] [] 0 1 0 0 3 rows_19806 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 1 0 0 3
    [] (fun row => row∈rows_19806) edges_19806
  intro edge hEdge
  cases hEdge

private def rows_19807 : List EndpointRow := []

private theorem edges_19807 :
    prefixPortTransitions 14 [] 0 1 0 1 4=[] := by
  decide

private theorem cover_19807 :
    PlainNodeCoverage [14] [] 0 1 0 1 4 rows_19807 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 1 0 1 4
    [] (fun row => row∈rows_19807) edges_19807
  intro edge hEdge
  cases hEdge

private def rows_19822 : List EndpointRow := []

private theorem edges_19822 :
    prefixPortTransitions 14 [] 0 1 1 0 3=[] := by
  decide

private theorem cover_19822 :
    PlainNodeCoverage [14] [] 0 1 1 0 3 rows_19822 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 1 1 0 3
    [] (fun row => row∈rows_19822) edges_19822
  intro edge hEdge
  cases hEdge

private def rows_19823 : List EndpointRow := []

private theorem edges_19823 :
    prefixPortTransitions 14 [] 0 1 1 1 4=[] := by
  decide

private theorem cover_19823 :
    PlainNodeCoverage [14] [] 0 1 1 1 4 rows_19823 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 1 1 1 4
    [] (fun row => row∈rows_19823) edges_19823
  intro edge hEdge
  cases hEdge

private def rows_20539 : List EndpointRow := []

private theorem edges_20539 :
    prefixPortTransitions 14 [] 0 0 0 0 4=[] := by
  decide

private theorem cover_20539 :
    PlainNodeCoverage [14] [] 0 0 0 0 4 rows_20539 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 0 0 4
    [] (fun row => row∈rows_20539) edges_20539
  intro edge hEdge
  cases hEdge

private def rows_20540 : List EndpointRow := (rows_151.map (prependEndpoint 4))

private theorem edges_20540 :
    prefixPortTransitions 14 [] 0 0 0 1 5=[(4,1,1)] := by
  decide

private theorem cover_20540 :
    PlainNodeCoverage [14] [] 0 0 0 1 5 rows_20540 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 0 1 5
    [(4,1,1)] (fun row => row∈rows_20540) edges_20540
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 0 →
          prependEndpoint 4 row∈rows_20540
    intro row hRow
    have hMember : row∈rows_151 := cover_151 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_20546 : List EndpointRow := []

private theorem edges_20546 :
    prefixPortTransitions 14 [] 0 0 1 0 4=[] := by
  decide

private theorem cover_20546 :
    PlainNodeCoverage [14] [] 0 0 1 0 4 rows_20546 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 1 0 4
    [] (fun row => row∈rows_20546) edges_20546
  intro edge hEdge
  cases hEdge

private def rows_20547 : List EndpointRow := (rows_151.map (prependEndpoint 9)) ++ (rows_152.map (prependEndpoint 14))

private theorem edges_20547 :
    prefixPortTransitions 14 [] 0 0 1 1 5=[(9,1,1),(14,1,1)] := by
  decide

private theorem cover_20547 :
    PlainNodeCoverage [14] [] 0 0 1 1 5 rows_20547 := by
  apply prefix_cons_cover_of_edges 14 [] [] 0 0 1 1 5
    [(9,1,1),(14,1,1)] (fun row => row∈rows_20547) edges_20547
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 0 →
          prependEndpoint 9 row∈rows_20547
    intro row hRow
    have hMember : row∈rows_151 := cover_151 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 1 0 →
          prependEndpoint 14 row∈rows_20547
    intro row hRow
    have hMember : row∈rows_152 := cover_152 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_20559 : List EndpointRow := []

private theorem edges_20559 :
    prefixPortTransitions 14 [] 1 0 1 0 4=[] := by
  decide

private theorem cover_20559 :
    PlainNodeCoverage [14] [] 1 0 1 0 4 rows_20559 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 1 0 4
    [] (fun row => row∈rows_20559) edges_20559
  intro edge hEdge
  cases hEdge

private def rows_20560 : List EndpointRow := (rows_153.map (prependEndpoint 14))

private theorem edges_20560 :
    prefixPortTransitions 14 [] 1 0 1 1 5=[(14,0,1)] := by
  decide

private theorem cover_20560 :
    PlainNodeCoverage [14] [] 1 0 1 1 5 rows_20560 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 1 1 5
    [(14,0,1)] (fun row => row∈rows_20560) edges_20560
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 14 row∈rows_20560
    intro row hRow
    have hMember : row∈rows_153 := cover_153 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21678 : List EndpointRow := []

private theorem edges_21678 :
    prefixPortTransitions 14 [] 1 0 0 0 4=[] := by
  decide

private theorem cover_21678 :
    PlainNodeCoverage [14] [] 1 0 0 0 4 rows_21678 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 0 0 4
    [] (fun row => row∈rows_21678) edges_21678
  intro edge hEdge
  cases hEdge

private def rows_21679 : List EndpointRow := (rows_154.map (prependEndpoint 4)) ++ (rows_153.map (prependEndpoint 9))

private theorem edges_21679 :
    prefixPortTransitions 14 [] 1 0 0 1 5=[(4,0,1),(9,0,1)] := by
  decide

private theorem cover_21679 :
    PlainNodeCoverage [14] [] 1 0 0 1 5 rows_21679 := by
  apply prefix_cons_cover_of_edges 14 [] [] 1 0 0 1 5
    [(4,0,1),(9,0,1)] (fun row => row∈rows_21679) edges_21679
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 1 0 →
          prependEndpoint 4 row∈rows_21679
    intro row hRow
    have hMember : row∈rows_154 := cover_154 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 9 row∈rows_21679
    intro row hRow
    have hMember : row∈rows_153 := cover_153 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27111 : List EndpointRow := (rows_20539.map (prependEndpoint 2)) ++ (rows_20540.map (prependEndpoint 2))

private theorem edges_27111 :
    prefixPortTransitions 8 [] 0 0 0 0 4=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_27111 :
    PlainNodeCoverage [8,14] [] 0 0 0 0 4 rows_27111 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 0 0 0 0 4
    [(2,0,0),(2,0,1)] (fun row => row∈rows_27111) edges_27111
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_27111
    intro row hRow
    have hMember : row∈rows_20539 := cover_20539 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_27111
    intro row hRow
    have hMember : row∈rows_20540 := cover_20540 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27112 : List EndpointRow := (rows_19822.map (prependEndpoint 6)) ++ (rows_19823.map (prependEndpoint 6))

private theorem edges_27112 :
    prefixPortTransitions 8 [] 0 0 0 1 5=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_27112 :
    PlainNodeCoverage [8,14] [] 0 0 0 1 5 rows_27112 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 0 0 0 1 5
    [(6,1,0),(6,1,1)] (fun row => row∈rows_27112) edges_27112
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_27112
    intro row hRow
    have hMember : row∈rows_19822 := cover_19822 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_27112
    intro row hRow
    have hMember : row∈rows_19823 := cover_19823 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27118 : List EndpointRow := (rows_20546.map (prependEndpoint 1)) ++ (rows_20547.map (prependEndpoint 1))

private theorem edges_27118 :
    prefixPortTransitions 8 [] 1 0 0 0 4=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_27118 :
    PlainNodeCoverage [8,14] [] 1 0 0 0 4 rows_27118 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 1 0 0 0 4
    [(1,1,0),(1,1,1)] (fun row => row∈rows_27118) edges_27118
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_27118
    intro row hRow
    have hMember : row∈rows_20546 := cover_20546 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_27118
    intro row hRow
    have hMember : row∈rows_20547 := cover_20547 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27119 : List EndpointRow := (rows_19806.map (prependEndpoint 6)) ++ (rows_19807.map (prependEndpoint 6))

private theorem edges_27119 :
    prefixPortTransitions 8 [] 1 0 0 1 5=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_27119 :
    PlainNodeCoverage [8,14] [] 1 0 0 1 5 rows_27119 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 1 0 0 1 5
    [(6,0,0),(6,0,1)] (fun row => row∈rows_27119) edges_27119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_27119
    intro row hRow
    have hMember : row∈rows_19806 := cover_19806 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_27119
    intro row hRow
    have hMember : row∈rows_19807 := cover_19807 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27126 : List EndpointRow := (rows_21678.map (prependEndpoint 12)) ++ (rows_21679.map (prependEndpoint 12))

private theorem edges_27126 :
    prefixPortTransitions 8 [] 0 0 1 0 4=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_27126 :
    PlainNodeCoverage [8,14] [] 0 0 1 0 4 rows_27126 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 0 0 1 0 4
    [(12,0,0),(12,0,1)] (fun row => row∈rows_27126) edges_27126
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_27126
    intro row hRow
    have hMember : row∈rows_21678 := cover_21678 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_27126
    intro row hRow
    have hMember : row∈rows_21679 := cover_21679 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27127 : List EndpointRow := (rows_19799.map (prependEndpoint 16)) ++ (rows_19800.map (prependEndpoint 16))

private theorem edges_27127 :
    prefixPortTransitions 8 [] 0 0 1 1 5=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_27127 :
    PlainNodeCoverage [8,14] [] 0 0 1 1 5 rows_27127 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 0 0 1 1 5
    [(16,1,0),(16,1,1)] (fun row => row∈rows_27127) edges_27127
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_27127
    intro row hRow
    have hMember : row∈rows_19799 := cover_19799 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_27127
    intro row hRow
    have hMember : row∈rows_19800 := cover_19800 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27133 : List EndpointRow := (rows_20559.map (prependEndpoint 11)) ++ (rows_20560.map (prependEndpoint 11))

private theorem edges_27133 :
    prefixPortTransitions 8 [] 1 0 1 0 4=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_27133 :
    PlainNodeCoverage [8,14] [] 1 0 1 0 4 rows_27133 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 1 0 1 0 4
    [(11,1,0),(11,1,1)] (fun row => row∈rows_27133) edges_27133
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_27133
    intro row hRow
    have hMember : row∈rows_20559 := cover_20559 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_27133
    intro row hRow
    have hMember : row∈rows_20560 := cover_20560 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27134 : List EndpointRow := (rows_19802.map (prependEndpoint 16)) ++ (rows_19803.map (prependEndpoint 16))

private theorem edges_27134 :
    prefixPortTransitions 8 [] 1 0 1 1 5=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_27134 :
    PlainNodeCoverage [8,14] [] 1 0 1 1 5 rows_27134 := by
  apply prefix_cons_cover_of_edges 8 [14] [] 1 0 1 1 5
    [(16,0,0),(16,0,1)] (fun row => row∈rows_27134) edges_27134
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_27134
    intro row hRow
    have hMember : row∈rows_19802 := cover_19802 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_27134
    intro row hRow
    have hMember : row∈rows_19803 := cover_19803 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27874 : List EndpointRow := []

private theorem edges_27874 :
    prefixPortTransitions 3 [] 0 0 0 0 4=[] := by
  decide

private theorem cover_27874 :
    PlainNodeCoverage [3,14,8,14] [] 0 0 0 0 4 rows_27874 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 0 0 0 4
    [] (fun row => row∈rows_27874) edges_27874
  intro edge hEdge
  cases hEdge

private def rows_27875 : List EndpointRow := []

private theorem edges_27875 :
    prefixPortTransitions 3 [] 0 0 0 1 5=[] := by
  decide

private theorem cover_27875 :
    PlainNodeCoverage [3,14,8,14] [] 0 0 0 1 5 rows_27875 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 0 0 1 5
    [] (fun row => row∈rows_27875) edges_27875
  intro edge hEdge
  cases hEdge

private def rows_27876 : List EndpointRow := (rows_27874.map (prependEndpoint 2)) ++ (rows_27875.map (prependEndpoint 2))

private theorem edges_27876 :
    prefixPortTransitions 12 [] 0 0 0 0 8=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_27876 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 0 0 0 8 rows_27876 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 0 0 0 8
    [(2,0,0),(2,0,1)] (fun row => row∈rows_27876) edges_27876
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_27876
    intro row hRow
    have hMember : row∈rows_27874 := cover_27874 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_27876
    intro row hRow
    have hMember : row∈rows_27875 := cover_27875 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27877 : List EndpointRow := (rows_27118.map (prependEndpoint 12)) ++ (rows_27119.map (prependEndpoint 12))

private theorem edges_27877 :
    prefixPortTransitions 14 [] 0 1 1 0 9=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_27877 :
    PlainNodeCoverage [14,8,14] [] 0 1 1 0 9 rows_27877 := by
  apply prefix_cons_cover_of_edges 14 [8,14] [] 0 1 1 0 9
    [(12,0,0),(12,0,1)] (fun row => row∈rows_27877) edges_27877
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_27877
    intro row hRow
    have hMember : row∈rows_27118 := cover_27118 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_27877
    intro row hRow
    have hMember : row∈rows_27119 := cover_27119 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27878 : List EndpointRow := (rows_27133.map (prependEndpoint 11)) ++ (rows_27134.map (prependEndpoint 11))

private theorem edges_27878 :
    prefixPortTransitions 14 [] 1 1 1 0 9=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_27878 :
    PlainNodeCoverage [14,8,14] [] 1 1 1 0 9 rows_27878 := by
  apply prefix_cons_cover_of_edges 14 [8,14] [] 1 1 1 0 9
    [(11,1,0),(11,1,1)] (fun row => row∈rows_27878) edges_27878
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_27878
    intro row hRow
    have hMember : row∈rows_27133 := cover_27133 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_27878
    intro row hRow
    have hMember : row∈rows_27134 := cover_27134 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27879 : List EndpointRow := (rows_27877.map (prependEndpoint 9)) ++ (rows_27878.map (prependEndpoint 14))

private theorem edges_27879 :
    prefixPortTransitions 3 [] 0 1 1 0 3=[(9,1,0),(14,1,0)] := by
  decide

private theorem cover_27879 :
    PlainNodeCoverage [3,14,8,14] [] 0 1 1 0 3 rows_27879 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 1 1 0 3
    [(9,1,0),(14,1,0)] (fun row => row∈rows_27879) edges_27879
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,8,14] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_27879
    intro row hRow
    have hMember : row∈rows_27877 := cover_27877 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,8,14] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_27879
    intro row hRow
    have hMember : row∈rows_27878 := cover_27878 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27880 : List EndpointRow := []

private theorem edges_27880 :
    prefixPortTransitions 3 [] 0 1 1 1 4=[] := by
  decide

private theorem cover_27880 :
    PlainNodeCoverage [3,14,8,14] [] 0 1 1 1 4 rows_27880 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 1 1 1 4
    [] (fun row => row∈rows_27880) edges_27880
  intro edge hEdge
  cases hEdge

private def rows_27881 : List EndpointRow := (rows_27879.map (prependEndpoint 6)) ++ (rows_27880.map (prependEndpoint 6))

private theorem edges_27881 :
    prefixPortTransitions 12 [] 0 0 0 1 9=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_27881 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 0 0 1 9 rows_27881 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 0 0 1 9
    [(6,1,0),(6,1,1)] (fun row => row∈rows_27881) edges_27881
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_27881
    intro row hRow
    have hMember : row∈rows_27879 := cover_27879 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_27881
    intro row hRow
    have hMember : row∈rows_27880 := cover_27880 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27882 : List EndpointRow := (rows_27876.map (prependEndpoint 4)) ++ (rows_27881.map (prependEndpoint 4))

private theorem edges_27882 :
    prefixPortTransitions 10 [] 0 0 0 0 2=[(4,0,0),(4,0,1)] := by
  decide

private theorem cover_27882 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 0 0 0 2 rows_27882 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 0 0 0 2
    [(4,0,0),(4,0,1)] (fun row => row∈rows_27882) edges_27882
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_27882
    intro row hRow
    have hMember : row∈rows_27876 := cover_27876 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_27882
    intro row hRow
    have hMember : row∈rows_27881 := cover_27881 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27883 : List EndpointRow := []

private theorem edges_27883 :
    prefixPortTransitions 3 [] 1 0 0 0 4=[] := by
  decide

private theorem cover_27883 :
    PlainNodeCoverage [3,14,8,14] [] 1 0 0 0 4 rows_27883 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 0 0 0 4
    [] (fun row => row∈rows_27883) edges_27883
  intro edge hEdge
  cases hEdge

private def rows_27884 : List EndpointRow := []

private theorem edges_27884 :
    prefixPortTransitions 3 [] 1 0 0 1 5=[] := by
  decide

private theorem cover_27884 :
    PlainNodeCoverage [3,14,8,14] [] 1 0 0 1 5 rows_27884 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 0 0 1 5
    [] (fun row => row∈rows_27884) edges_27884
  intro edge hEdge
  cases hEdge

private def rows_27885 : List EndpointRow := (rows_27883.map (prependEndpoint 12)) ++ (rows_27884.map (prependEndpoint 12))

private theorem edges_27885 :
    prefixPortTransitions 12 [] 0 1 1 0 7=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_27885 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 1 1 0 7 rows_27885 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 1 1 0 7
    [(12,0,0),(12,0,1)] (fun row => row∈rows_27885) edges_27885
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_27885
    intro row hRow
    have hMember : row∈rows_27883 := cover_27883 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_27885
    intro row hRow
    have hMember : row∈rows_27884 := cover_27884 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27886 : List EndpointRow := (rows_27126.map (prependEndpoint 1)) ++ (rows_27127.map (prependEndpoint 1))

private theorem edges_27886 :
    prefixPortTransitions 14 [] 1 1 0 0 9=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_27886 :
    PlainNodeCoverage [14,8,14] [] 1 1 0 0 9 rows_27886 := by
  apply prefix_cons_cover_of_edges 14 [8,14] [] 1 1 0 0 9
    [(1,1,0),(1,1,1)] (fun row => row∈rows_27886) edges_27886
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_27886
    intro row hRow
    have hMember : row∈rows_27126 := cover_27126 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_27886
    intro row hRow
    have hMember : row∈rows_27127 := cover_27127 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27887 : List EndpointRow := (rows_27886.map (prependEndpoint 14))

private theorem edges_27887 :
    prefixPortTransitions 3 [] 1 1 1 0 3=[(14,0,0)] := by
  decide

private theorem cover_27887 :
    PlainNodeCoverage [3,14,8,14] [] 1 1 1 0 3 rows_27887 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 1 1 0 3
    [(14,0,0)] (fun row => row∈rows_27887) edges_27887
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,8,14] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_27887
    intro row hRow
    have hMember : row∈rows_27886 := cover_27886 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_27888 : List EndpointRow := []

private theorem edges_27888 :
    prefixPortTransitions 3 [] 1 1 1 1 4=[] := by
  decide

private theorem cover_27888 :
    PlainNodeCoverage [3,14,8,14] [] 1 1 1 1 4 rows_27888 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 1 1 1 4
    [] (fun row => row∈rows_27888) edges_27888
  intro edge hEdge
  cases hEdge

private def rows_27889 : List EndpointRow := (rows_27887.map (prependEndpoint 16)) ++ (rows_27888.map (prependEndpoint 16))

private theorem edges_27889 :
    prefixPortTransitions 12 [] 0 1 1 1 8=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_27889 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 1 1 1 8 rows_27889 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 1 1 1 8
    [(16,1,0),(16,1,1)] (fun row => row∈rows_27889) edges_27889
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_27889
    intro row hRow
    have hMember : row∈rows_27887 := cover_27887 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_27889
    intro row hRow
    have hMember : row∈rows_27888 := cover_27888 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27890 : List EndpointRow := (rows_27885.map (prependEndpoint 8)) ++ (rows_27889.map (prependEndpoint 8))

private theorem edges_27890 :
    prefixPortTransitions 10 [] 0 0 0 1 3=[(8,1,0),(8,1,1)] := by
  decide

private theorem cover_27890 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 0 0 1 3 rows_27890 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 0 0 1 3
    [(8,1,0),(8,1,1)] (fun row => row∈rows_27890) edges_27890
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_27890
    intro row hRow
    have hMember : row∈rows_27885 := cover_27885 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_27890
    intro row hRow
    have hMember : row∈rows_27889 := cover_27889 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27891 : List EndpointRow := (rows_27882.map (prependEndpoint 1)) ++ (rows_27890.map (prependEndpoint 1))

private theorem edges_27891 :
    prefixPortTransitions 7 [] 0 0 0 0 5=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_27891 :
    PlainNodeCoverage [7,10,12,3,14,8,14] [] 0 0 0 0 5 rows_27891 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,14,8,14] [] 0 0 0 0 5
    [(1,0,0),(1,0,1)] (fun row => row∈rows_27891) edges_27891
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 0 0 0 2 →
          prependEndpoint 1 row∈rows_27891
    intro row hRow
    have hMember : row∈rows_27882 := cover_27882 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 0 0 1 3 →
          prependEndpoint 1 row∈rows_27891
    intro row hRow
    have hMember : row∈rows_27890 := cover_27890 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27892 : List EndpointRow := []

private theorem edges_27892 :
    prefixPortTransitions 3 [] 0 0 1 0 4=[] := by
  decide

private theorem cover_27892 :
    PlainNodeCoverage [3,14,8,14] [] 0 0 1 0 4 rows_27892 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 0 1 0 4
    [] (fun row => row∈rows_27892) edges_27892
  intro edge hEdge
  cases hEdge

private def rows_27893 : List EndpointRow := []

private theorem edges_27893 :
    prefixPortTransitions 3 [] 0 0 1 1 5=[] := by
  decide

private theorem cover_27893 :
    PlainNodeCoverage [3,14,8,14] [] 0 0 1 1 5 rows_27893 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 0 1 1 5
    [] (fun row => row∈rows_27893) edges_27893
  intro edge hEdge
  cases hEdge

private def rows_27894 : List EndpointRow := (rows_27892.map (prependEndpoint 1)) ++ (rows_27893.map (prependEndpoint 1))

private theorem edges_27894 :
    prefixPortTransitions 12 [] 1 0 0 0 8=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_27894 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 0 0 0 8 rows_27894 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 0 0 0 8
    [(1,1,0),(1,1,1)] (fun row => row∈rows_27894) edges_27894
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_27894
    intro row hRow
    have hMember : row∈rows_27892 := cover_27892 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_27894
    intro row hRow
    have hMember : row∈rows_27893 := cover_27893 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27895 : List EndpointRow := (rows_27877.map (prependEndpoint 4))

private theorem edges_27895 :
    prefixPortTransitions 3 [] 0 1 0 0 3=[(4,1,0)] := by
  decide

private theorem cover_27895 :
    PlainNodeCoverage [3,14,8,14] [] 0 1 0 0 3 rows_27895 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 1 0 0 3
    [(4,1,0)] (fun row => row∈rows_27895) edges_27895
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,8,14] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_27895
    intro row hRow
    have hMember : row∈rows_27877 := cover_27877 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_27896 : List EndpointRow := []

private theorem edges_27896 :
    prefixPortTransitions 3 [] 0 1 0 1 4=[] := by
  decide

private theorem cover_27896 :
    PlainNodeCoverage [3,14,8,14] [] 0 1 0 1 4 rows_27896 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 0 1 0 1 4
    [] (fun row => row∈rows_27896) edges_27896
  intro edge hEdge
  cases hEdge

private def rows_27897 : List EndpointRow := (rows_27895.map (prependEndpoint 6)) ++ (rows_27896.map (prependEndpoint 6))

private theorem edges_27897 :
    prefixPortTransitions 12 [] 1 0 0 1 9=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_27897 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 0 0 1 9 rows_27897 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 0 0 1 9
    [(6,0,0),(6,0,1)] (fun row => row∈rows_27897) edges_27897
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_27897
    intro row hRow
    have hMember : row∈rows_27895 := cover_27895 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_27897
    intro row hRow
    have hMember : row∈rows_27896 := cover_27896 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27898 : List EndpointRow := (rows_27894.map (prependEndpoint 14)) ++ (rows_27897.map (prependEndpoint 14))

private theorem edges_27898 :
    prefixPortTransitions 10 [] 0 1 1 0 1=[(14,0,0),(14,0,1)] := by
  decide

private theorem cover_27898 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 1 1 0 1 rows_27898 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 1 1 0 1
    [(14,0,0),(14,0,1)] (fun row => row∈rows_27898) edges_27898
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_27898
    intro row hRow
    have hMember : row∈rows_27894 := cover_27894 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_27898
    intro row hRow
    have hMember : row∈rows_27897 := cover_27897 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27899 : List EndpointRow := []

private theorem edges_27899 :
    prefixPortTransitions 3 [] 1 0 1 0 4=[] := by
  decide

private theorem cover_27899 :
    PlainNodeCoverage [3,14,8,14] [] 1 0 1 0 4 rows_27899 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 0 1 0 4
    [] (fun row => row∈rows_27899) edges_27899
  intro edge hEdge
  cases hEdge

private def rows_27900 : List EndpointRow := []

private theorem edges_27900 :
    prefixPortTransitions 3 [] 1 0 1 1 5=[] := by
  decide

private theorem cover_27900 :
    PlainNodeCoverage [3,14,8,14] [] 1 0 1 1 5 rows_27900 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 0 1 1 5
    [] (fun row => row∈rows_27900) edges_27900
  intro edge hEdge
  cases hEdge

private def rows_27901 : List EndpointRow := (rows_27899.map (prependEndpoint 11)) ++ (rows_27900.map (prependEndpoint 11))

private theorem edges_27901 :
    prefixPortTransitions 12 [] 1 1 1 0 7=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_27901 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 1 1 0 7 rows_27901 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 1 1 0 7
    [(11,1,0),(11,1,1)] (fun row => row∈rows_27901) edges_27901
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_27901
    intro row hRow
    have hMember : row∈rows_27899 := cover_27899 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_27901
    intro row hRow
    have hMember : row∈rows_27900 := cover_27900 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27902 : List EndpointRow := (rows_27111.map (prependEndpoint 2)) ++ (rows_27112.map (prependEndpoint 2))

private theorem edges_27902 :
    prefixPortTransitions 14 [] 0 1 0 0 9=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_27902 :
    PlainNodeCoverage [14,8,14] [] 0 1 0 0 9 rows_27902 := by
  apply prefix_cons_cover_of_edges 14 [8,14] [] 0 1 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_27902) edges_27902
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_27902
    intro row hRow
    have hMember : row∈rows_27111 := cover_27111 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,14] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_27902
    intro row hRow
    have hMember : row∈rows_27112 := cover_27112 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27903 : List EndpointRow := (rows_27902.map (prependEndpoint 4)) ++ (rows_27886.map (prependEndpoint 9))

private theorem edges_27903 :
    prefixPortTransitions 3 [] 1 1 0 0 3=[(4,0,0),(9,0,0)] := by
  decide

private theorem cover_27903 :
    PlainNodeCoverage [3,14,8,14] [] 1 1 0 0 3 rows_27903 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 1 0 0 3
    [(4,0,0),(9,0,0)] (fun row => row∈rows_27903) edges_27903
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,8,14] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_27903
    intro row hRow
    have hMember : row∈rows_27902 := cover_27902 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,8,14] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_27903
    intro row hRow
    have hMember : row∈rows_27886 := cover_27886 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27904 : List EndpointRow := []

private theorem edges_27904 :
    prefixPortTransitions 3 [] 1 1 0 1 4=[] := by
  decide

private theorem cover_27904 :
    PlainNodeCoverage [3,14,8,14] [] 1 1 0 1 4 rows_27904 := by
  apply prefix_cons_cover_of_edges 3 [14,8,14] [] 1 1 0 1 4
    [] (fun row => row∈rows_27904) edges_27904
  intro edge hEdge
  cases hEdge

private def rows_27905 : List EndpointRow := (rows_27903.map (prependEndpoint 16)) ++ (rows_27904.map (prependEndpoint 16))

private theorem edges_27905 :
    prefixPortTransitions 12 [] 1 1 1 1 8=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_27905 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 1 1 1 8 rows_27905 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 1 1 1 8
    [(16,0,0),(16,0,1)] (fun row => row∈rows_27905) edges_27905
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_27905
    intro row hRow
    have hMember : row∈rows_27903 := cover_27903 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_27905
    intro row hRow
    have hMember : row∈rows_27904 := cover_27904 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27906 : List EndpointRow := (rows_27901.map (prependEndpoint 18)) ++ (rows_27905.map (prependEndpoint 18))

private theorem edges_27906 :
    prefixPortTransitions 10 [] 0 1 1 1 2=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_27906 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 1 1 1 2 rows_27906 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 1 1 1 2
    [(18,1,0),(18,1,1)] (fun row => row∈rows_27906) edges_27906
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_27906
    intro row hRow
    have hMember : row∈rows_27901 := cover_27901 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_27906
    intro row hRow
    have hMember : row∈rows_27905 := cover_27905 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27907 : List EndpointRow := (rows_27898.map (prependEndpoint 5)) ++ (rows_27906.map (prependEndpoint 5))

private theorem edges_27907 :
    prefixPortTransitions 7 [] 0 0 0 1 6=[(5,1,0),(5,1,1)] := by
  decide

private theorem cover_27907 :
    PlainNodeCoverage [7,10,12,3,14,8,14] [] 0 0 0 1 6 rows_27907 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,14,8,14] [] 0 0 0 1 6
    [(5,1,0),(5,1,1)] (fun row => row∈rows_27907) edges_27907
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 1 1 0 1 →
          prependEndpoint 5 row∈rows_27907
    intro row hRow
    have hMember : row∈rows_27898 := cover_27898 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 1 1 1 2 →
          prependEndpoint 5 row∈rows_27907
    intro row hRow
    have hMember : row∈rows_27906 := cover_27906 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27908 : List EndpointRow := (rows_27891.map (prependEndpoint 2)) ++ (rows_27907.map (prependEndpoint 2))

private theorem edges_27908 :
    prefixPortTransitions 14 [] 1 0 0 0 9=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_27908 :
    PlainNodeCoverage [14,7,10,12,3,14,8,14] [] 1 0 0 0 9 rows_27908 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,14,8,14] [] 1 0 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_27908) edges_27908
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,14,8,14] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_27908
    intro row hRow
    have hMember : row∈rows_27891 := cover_27891 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,14,8,14] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_27908
    intro row hRow
    have hMember : row∈rows_27907 := cover_27907 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27909 : List EndpointRow := (rows_27908.map (prependEndpoint 14))

private theorem edges_27909 :
    prefixPortTransitions 17 [] 1 0 1 0 8=[(14,0,0)] := by
  decide

private theorem cover_27909 :
    PlainNodeCoverage [17,14,7,10,12,3,14,8,14] [] 1 0 1 0 8 rows_27909 := by
  apply prefix_cons_cover_of_edges 17 [14,7,10,12,3,14,8,14] [] 1 0 1 0 8
    [(14,0,0)] (fun row => row∈rows_27909) edges_27909
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,14,8,14] [] 1 0 0 0 9 →
          prependEndpoint 14 row∈rows_27909
    intro row hRow
    have hMember : row∈rows_27908 := cover_27908 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_27910 : List EndpointRow := (rows_27894.map (prependEndpoint 14)) ++ (rows_27897.map (prependEndpoint 14))

private theorem edges_27910 :
    prefixPortTransitions 10 [] 0 0 1 0 2=[(14,0,0),(14,0,1)] := by
  decide

private theorem cover_27910 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 0 1 0 2 rows_27910 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 0 1 0 2
    [(14,0,0),(14,0,1)] (fun row => row∈rows_27910) edges_27910
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_27910
    intro row hRow
    have hMember : row∈rows_27894 := cover_27894 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_27910
    intro row hRow
    have hMember : row∈rows_27897 := cover_27897 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27911 : List EndpointRow := (rows_27901.map (prependEndpoint 18)) ++ (rows_27905.map (prependEndpoint 18))

private theorem edges_27911 :
    prefixPortTransitions 10 [] 0 0 1 1 3=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_27911 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 0 1 1 3 rows_27911 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 0 1 1 3
    [(18,1,0),(18,1,1)] (fun row => row∈rows_27911) edges_27911
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_27911
    intro row hRow
    have hMember : row∈rows_27901 := cover_27901 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_27911
    intro row hRow
    have hMember : row∈rows_27905 := cover_27905 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27912 : List EndpointRow := (rows_27910.map (prependEndpoint 0)) ++ (rows_27911.map (prependEndpoint 0))

private theorem edges_27912 :
    prefixPortTransitions 7 [] 1 0 0 0 5=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_27912 :
    PlainNodeCoverage [7,10,12,3,14,8,14] [] 1 0 0 0 5 rows_27912 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,14,8,14] [] 1 0 0 0 5
    [(0,1,0),(0,1,1)] (fun row => row∈rows_27912) edges_27912
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 0 1 0 2 →
          prependEndpoint 0 row∈rows_27912
    intro row hRow
    have hMember : row∈rows_27910 := cover_27910 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 0 1 1 3 →
          prependEndpoint 0 row∈rows_27912
    intro row hRow
    have hMember : row∈rows_27911 := cover_27911 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27913 : List EndpointRow := (rows_27876.map (prependEndpoint 4)) ++ (rows_27881.map (prependEndpoint 4))

private theorem edges_27913 :
    prefixPortTransitions 10 [] 0 1 0 0 1=[(4,0,0),(4,0,1)] := by
  decide

private theorem cover_27913 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 1 0 0 1 rows_27913 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 1 0 0 1
    [(4,0,0),(4,0,1)] (fun row => row∈rows_27913) edges_27913
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_27913
    intro row hRow
    have hMember : row∈rows_27876 := cover_27876 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_27913
    intro row hRow
    have hMember : row∈rows_27881 := cover_27881 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27914 : List EndpointRow := (rows_27885.map (prependEndpoint 8)) ++ (rows_27889.map (prependEndpoint 8))

private theorem edges_27914 :
    prefixPortTransitions 10 [] 0 1 0 1 2=[(8,1,0),(8,1,1)] := by
  decide

private theorem cover_27914 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 0 1 0 1 2 rows_27914 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 0 1 0 1 2
    [(8,1,0),(8,1,1)] (fun row => row∈rows_27914) edges_27914
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_27914
    intro row hRow
    have hMember : row∈rows_27885 := cover_27885 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_27914
    intro row hRow
    have hMember : row∈rows_27889 := cover_27889 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27915 : List EndpointRow := (rows_27913.map (prependEndpoint 5)) ++ (rows_27914.map (prependEndpoint 5))

private theorem edges_27915 :
    prefixPortTransitions 7 [] 1 0 0 1 6=[(5,0,0),(5,0,1)] := by
  decide

private theorem cover_27915 :
    PlainNodeCoverage [7,10,12,3,14,8,14] [] 1 0 0 1 6 rows_27915 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,14,8,14] [] 1 0 0 1 6
    [(5,0,0),(5,0,1)] (fun row => row∈rows_27915) edges_27915
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 1 0 0 1 →
          prependEndpoint 5 row∈rows_27915
    intro row hRow
    have hMember : row∈rows_27913 := cover_27913 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 0 1 0 1 2 →
          prependEndpoint 5 row∈rows_27915
    intro row hRow
    have hMember : row∈rows_27914 := cover_27914 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27916 : List EndpointRow := (rows_27912.map (prependEndpoint 12)) ++ (rows_27915.map (prependEndpoint 12))

private theorem edges_27916 :
    prefixPortTransitions 14 [] 1 1 1 0 8=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_27916 :
    PlainNodeCoverage [14,7,10,12,3,14,8,14] [] 1 1 1 0 8 rows_27916 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,14,8,14] [] 1 1 1 0 8
    [(12,0,0),(12,0,1)] (fun row => row∈rows_27916) edges_27916
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,14,8,14] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_27916
    intro row hRow
    have hMember : row∈rows_27912 := cover_27912 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,14,8,14] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_27916
    intro row hRow
    have hMember : row∈rows_27915 := cover_27915 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27917 : List EndpointRow := (rows_27899.map (prependEndpoint 11)) ++ (rows_27900.map (prependEndpoint 11))

private theorem edges_27917 :
    prefixPortTransitions 12 [] 1 0 1 0 8=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_27917 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 0 1 0 8 rows_27917 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 0 1 0 8
    [(11,1,0),(11,1,1)] (fun row => row∈rows_27917) edges_27917
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_27917
    intro row hRow
    have hMember : row∈rows_27899 := cover_27899 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_27917
    intro row hRow
    have hMember : row∈rows_27900 := cover_27900 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27918 : List EndpointRow := (rows_27903.map (prependEndpoint 16)) ++ (rows_27904.map (prependEndpoint 16))

private theorem edges_27918 :
    prefixPortTransitions 12 [] 1 0 1 1 9=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_27918 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 0 1 1 9 rows_27918 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 0 1 1 9
    [(16,0,0),(16,0,1)] (fun row => row∈rows_27918) edges_27918
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_27918
    intro row hRow
    have hMember : row∈rows_27903 := cover_27903 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_27918
    intro row hRow
    have hMember : row∈rows_27904 := cover_27904 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27919 : List EndpointRow := (rows_27917.map (prependEndpoint 13)) ++ (rows_27918.map (prependEndpoint 13))

private theorem edges_27919 :
    prefixPortTransitions 10 [] 1 0 1 0 2=[(13,1,0),(13,1,1)] := by
  decide

private theorem cover_27919 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 1 0 1 0 2 rows_27919 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 1 0 1 0 2
    [(13,1,0),(13,1,1)] (fun row => row∈rows_27919) edges_27919
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_27919
    intro row hRow
    have hMember : row∈rows_27917 := cover_27917 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_27919
    intro row hRow
    have hMember : row∈rows_27918 := cover_27918 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27920 : List EndpointRow := (rows_27892.map (prependEndpoint 1)) ++ (rows_27893.map (prependEndpoint 1))

private theorem edges_27920 :
    prefixPortTransitions 12 [] 1 1 0 0 7=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_27920 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 1 0 0 7 rows_27920 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 1 0 0 7
    [(1,1,0),(1,1,1)] (fun row => row∈rows_27920) edges_27920
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_27920
    intro row hRow
    have hMember : row∈rows_27892 := cover_27892 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_27920
    intro row hRow
    have hMember : row∈rows_27893 := cover_27893 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27921 : List EndpointRow := (rows_27895.map (prependEndpoint 6)) ++ (rows_27896.map (prependEndpoint 6))

private theorem edges_27921 :
    prefixPortTransitions 12 [] 1 1 0 1 8=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_27921 :
    PlainNodeCoverage [12,3,14,8,14] [] 1 1 0 1 8 rows_27921 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 1 1 0 1 8
    [(6,0,0),(6,0,1)] (fun row => row∈rows_27921) edges_27921
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_27921
    intro row hRow
    have hMember : row∈rows_27895 := cover_27895 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_27921
    intro row hRow
    have hMember : row∈rows_27896 := cover_27896 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27922 : List EndpointRow := (rows_27920.map (prependEndpoint 18)) ++ (rows_27921.map (prependEndpoint 18))

private theorem edges_27922 :
    prefixPortTransitions 10 [] 1 0 1 1 3=[(18,0,0),(18,0,1)] := by
  decide

private theorem cover_27922 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 1 0 1 1 3 rows_27922 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 1 0 1 1 3
    [(18,0,0),(18,0,1)] (fun row => row∈rows_27922) edges_27922
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 1 0 0 7 →
          prependEndpoint 18 row∈rows_27922
    intro row hRow
    have hMember : row∈rows_27920 := cover_27920 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 1 1 0 1 8 →
          prependEndpoint 18 row∈rows_27922
    intro row hRow
    have hMember : row∈rows_27921 := cover_27921 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27923 : List EndpointRow := (rows_27919.map (prependEndpoint 10)) ++ (rows_27922.map (prependEndpoint 10))

private theorem edges_27923 :
    prefixPortTransitions 7 [] 1 1 1 0 4=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_27923 :
    PlainNodeCoverage [7,10,12,3,14,8,14] [] 1 1 1 0 4 rows_27923 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,14,8,14] [] 1 1 1 0 4
    [(10,1,0),(10,1,1)] (fun row => row∈rows_27923) edges_27923
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_27923
    intro row hRow
    have hMember : row∈rows_27919 := cover_27919 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_27923
    intro row hRow
    have hMember : row∈rows_27922 := cover_27922 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27924 : List EndpointRow := (rows_27883.map (prependEndpoint 12)) ++ (rows_27884.map (prependEndpoint 12))

private theorem edges_27924 :
    prefixPortTransitions 12 [] 0 0 1 0 8=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_27924 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 0 1 0 8 rows_27924 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 0 1 0 8
    [(12,0,0),(12,0,1)] (fun row => row∈rows_27924) edges_27924
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_27924
    intro row hRow
    have hMember : row∈rows_27883 := cover_27883 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_27924
    intro row hRow
    have hMember : row∈rows_27884 := cover_27884 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27925 : List EndpointRow := (rows_27887.map (prependEndpoint 16)) ++ (rows_27888.map (prependEndpoint 16))

private theorem edges_27925 :
    prefixPortTransitions 12 [] 0 0 1 1 9=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_27925 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 0 1 1 9 rows_27925 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 0 1 1 9
    [(16,1,0),(16,1,1)] (fun row => row∈rows_27925) edges_27925
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_27925
    intro row hRow
    have hMember : row∈rows_27887 := cover_27887 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_27925
    intro row hRow
    have hMember : row∈rows_27888 := cover_27888 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27926 : List EndpointRow := (rows_27924.map (prependEndpoint 3)) ++ (rows_27925.map (prependEndpoint 3))

private theorem edges_27926 :
    prefixPortTransitions 10 [] 1 1 0 0 1=[(3,1,0),(3,1,1)] := by
  decide

private theorem cover_27926 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 1 1 0 0 1 rows_27926 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 1 1 0 0 1
    [(3,1,0),(3,1,1)] (fun row => row∈rows_27926) edges_27926
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈rows_27926
    intro row hRow
    have hMember : row∈rows_27924 := cover_27924 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈rows_27926
    intro row hRow
    have hMember : row∈rows_27925 := cover_27925 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27927 : List EndpointRow := (rows_27874.map (prependEndpoint 2)) ++ (rows_27875.map (prependEndpoint 2))

private theorem edges_27927 :
    prefixPortTransitions 12 [] 0 1 0 0 7=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_27927 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 1 0 0 7 rows_27927 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 1 0 0 7
    [(2,0,0),(2,0,1)] (fun row => row∈rows_27927) edges_27927
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_27927
    intro row hRow
    have hMember : row∈rows_27874 := cover_27874 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_27927
    intro row hRow
    have hMember : row∈rows_27875 := cover_27875 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27928 : List EndpointRow := (rows_27879.map (prependEndpoint 6)) ++ (rows_27880.map (prependEndpoint 6))

private theorem edges_27928 :
    prefixPortTransitions 12 [] 0 1 0 1 8=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_27928 :
    PlainNodeCoverage [12,3,14,8,14] [] 0 1 0 1 8 rows_27928 := by
  apply prefix_cons_cover_of_edges 12 [3,14,8,14] [] 0 1 0 1 8
    [(6,1,0),(6,1,1)] (fun row => row∈rows_27928) edges_27928
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_27928
    intro row hRow
    have hMember : row∈rows_27879 := cover_27879 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,14,8,14] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_27928
    intro row hRow
    have hMember : row∈rows_27880 := cover_27880 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27929 : List EndpointRow := (rows_27927.map (prependEndpoint 8)) ++ (rows_27928.map (prependEndpoint 8))

private theorem edges_27929 :
    prefixPortTransitions 10 [] 1 1 0 1 2=[(8,0,0),(8,0,1)] := by
  decide

private theorem cover_27929 :
    PlainNodeCoverage [10,12,3,14,8,14] [] 1 1 0 1 2 rows_27929 := by
  apply prefix_cons_cover_of_edges 10 [12,3,14,8,14] [] 1 1 0 1 2
    [(8,0,0),(8,0,1)] (fun row => row∈rows_27929) edges_27929
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 1 0 0 7 →
          prependEndpoint 8 row∈rows_27929
    intro row hRow
    have hMember : row∈rows_27927 := cover_27927 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,14,8,14] [] 0 1 0 1 8 →
          prependEndpoint 8 row∈rows_27929
    intro row hRow
    have hMember : row∈rows_27928 := cover_27928 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27930 : List EndpointRow := (rows_27926.map (prependEndpoint 15)) ++ (rows_27929.map (prependEndpoint 15))

private theorem edges_27930 :
    prefixPortTransitions 7 [] 1 1 1 1 5=[(15,0,0),(15,0,1)] := by
  decide

private theorem cover_27930 :
    PlainNodeCoverage [7,10,12,3,14,8,14] [] 1 1 1 1 5 rows_27930 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,14,8,14] [] 1 1 1 1 5
    [(15,0,0),(15,0,1)] (fun row => row∈rows_27930) edges_27930
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈rows_27930
    intro row hRow
    have hMember : row∈rows_27926 := cover_27926 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,14,8,14] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈rows_27930
    intro row hRow
    have hMember : row∈rows_27929 := cover_27929 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27931 : List EndpointRow := (rows_27923.map (prependEndpoint 16)) ++ (rows_27930.map (prependEndpoint 16))

private theorem edges_27931 :
    prefixPortTransitions 14 [] 1 1 1 1 9=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_27931 :
    PlainNodeCoverage [14,7,10,12,3,14,8,14] [] 1 1 1 1 9 rows_27931 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,14,8,14] [] 1 1 1 1 9
    [(16,1,0),(16,1,1)] (fun row => row∈rows_27931) edges_27931
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,14,8,14] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_27931
    intro row hRow
    have hMember : row∈rows_27923 := cover_27923 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,14,8,14] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_27931
    intro row hRow
    have hMember : row∈rows_27930 := cover_27930 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27932 : List EndpointRow := (rows_27916.map (prependEndpoint 18)) ++ (rows_27931.map (prependEndpoint 18))

private theorem edges_27932 :
    prefixPortTransitions 17 [] 1 0 1 1 9=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_27932 :
    PlainNodeCoverage [17,14,7,10,12,3,14,8,14] [] 1 0 1 1 9 rows_27932 := by
  apply prefix_cons_cover_of_edges 17 [14,7,10,12,3,14,8,14] [] 1 0 1 1 9
    [(18,1,0),(18,1,1)] (fun row => row∈rows_27932) edges_27932
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,14,8,14] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_27932
    intro row hRow
    have hMember : row∈rows_27916 := cover_27916 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,14,8,14] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_27932
    intro row hRow
    have hMember : row∈rows_27931 := cover_27931 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_27933 : List EndpointRow := (rows_27909.map (prependEndpoint 13)) ++ (rows_27932.map (prependEndpoint 13))

private theorem edges_27933 :
    prefixPortTransitions 12 [] 1 0 1 0 4=[(13,1,0),(13,1,1)] := by
  decide

private theorem cover_27933 :
    PlainNodeCoverage [12,17,14,7,10,12,3,14,8,14] [] 1 0 1 0 4 rows_27933 := by
  apply prefix_cons_cover_of_edges 12 [17,14,7,10,12,3,14,8,14] [] 1 0 1 0 4
    [(13,1,0),(13,1,1)] (fun row => row∈rows_27933) edges_27933
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,14,7,10,12,3,14,8,14] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_27933
    intro row hRow
    have hMember : row∈rows_27909 := cover_27909 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,14,7,10,12,3,14,8,14] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_27933
    intro row hRow
    have hMember : row∈rows_27932 := cover_27932 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def query6236Rows : List EndpointRow := rows_27933

theorem query6236_plain_cover :
    PlainNodeCoverage query6236Target [] 1 0 1 0 4 query6236Rows :=
  cover_27933

theorem query6236_terminal_filter_exact :
    query6236Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=
      query6236Alternatives := by
  decide

theorem query6236_terminal_row_mem
    (row : EndpointRow)
    (hRow : row∈prefixPreimagesWithPorts query6236Target [] 1 0 1 0 4)
    (hCheck : terminal16ExactPrefixPossible row.1 4 row.2.1=true) :
    row∈query6236Alternatives := by
  have hFinite : row∈query6236Rows := query6236_plain_cover row hRow
  have hFiltered : row∈query6236Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [query6236_terminal_filter_exact] at hFiltered
  exact hFiltered

#print axioms cover_151
#print axioms cover_152
#print axioms cover_153
#print axioms cover_154
#print axioms edges_19799
#print axioms cover_19799
#print axioms edges_19800
#print axioms cover_19800
#print axioms edges_19802
#print axioms cover_19802
#print axioms edges_19803
#print axioms cover_19803
#print axioms edges_19806
#print axioms cover_19806
#print axioms edges_19807
#print axioms cover_19807
#print axioms edges_19822
#print axioms cover_19822
#print axioms edges_19823
#print axioms cover_19823
#print axioms edges_20539
#print axioms cover_20539
#print axioms edges_20540
#print axioms cover_20540
#print axioms edges_20546
#print axioms cover_20546
#print axioms edges_20547
#print axioms cover_20547
#print axioms edges_20559
#print axioms cover_20559
#print axioms edges_20560
#print axioms cover_20560
#print axioms edges_21678
#print axioms cover_21678
#print axioms edges_21679
#print axioms cover_21679
#print axioms edges_27111
#print axioms cover_27111
#print axioms edges_27112
#print axioms cover_27112
#print axioms edges_27118
#print axioms cover_27118
#print axioms edges_27119
#print axioms cover_27119
#print axioms edges_27126
#print axioms cover_27126
#print axioms edges_27127
#print axioms cover_27127
#print axioms edges_27133
#print axioms cover_27133
#print axioms edges_27134
#print axioms cover_27134
#print axioms edges_27874
#print axioms cover_27874
#print axioms edges_27875
#print axioms cover_27875
#print axioms edges_27876
#print axioms cover_27876
#print axioms edges_27877
#print axioms cover_27877
#print axioms edges_27878
#print axioms cover_27878
#print axioms edges_27879
#print axioms cover_27879
#print axioms edges_27880
#print axioms cover_27880
#print axioms edges_27881
#print axioms cover_27881
#print axioms edges_27882
#print axioms cover_27882
#print axioms edges_27883
#print axioms cover_27883
#print axioms edges_27884
#print axioms cover_27884
#print axioms edges_27885
#print axioms cover_27885
#print axioms edges_27886
#print axioms cover_27886
#print axioms edges_27887
#print axioms cover_27887
#print axioms edges_27888
#print axioms cover_27888
#print axioms edges_27889
#print axioms cover_27889
#print axioms edges_27890
#print axioms cover_27890
#print axioms edges_27891
#print axioms cover_27891
#print axioms edges_27892
#print axioms cover_27892
#print axioms edges_27893
#print axioms cover_27893
#print axioms edges_27894
#print axioms cover_27894
#print axioms edges_27895
#print axioms cover_27895
#print axioms edges_27896
#print axioms cover_27896
#print axioms edges_27897
#print axioms cover_27897
#print axioms edges_27898
#print axioms cover_27898
#print axioms edges_27899
#print axioms cover_27899
#print axioms edges_27900
#print axioms cover_27900
#print axioms edges_27901
#print axioms cover_27901
#print axioms edges_27902
#print axioms cover_27902
#print axioms edges_27903
#print axioms cover_27903
#print axioms edges_27904
#print axioms cover_27904
#print axioms edges_27905
#print axioms cover_27905
#print axioms edges_27906
#print axioms cover_27906
#print axioms edges_27907
#print axioms cover_27907
#print axioms edges_27908
#print axioms cover_27908
#print axioms edges_27909
#print axioms cover_27909
#print axioms edges_27910
#print axioms cover_27910
#print axioms edges_27911
#print axioms cover_27911
#print axioms edges_27912
#print axioms cover_27912
#print axioms edges_27913
#print axioms cover_27913
#print axioms edges_27914
#print axioms cover_27914
#print axioms edges_27915
#print axioms cover_27915
#print axioms edges_27916
#print axioms cover_27916
#print axioms edges_27917
#print axioms cover_27917
#print axioms edges_27918
#print axioms cover_27918
#print axioms edges_27919
#print axioms cover_27919
#print axioms edges_27920
#print axioms cover_27920
#print axioms edges_27921
#print axioms cover_27921
#print axioms edges_27922
#print axioms cover_27922
#print axioms edges_27923
#print axioms cover_27923
#print axioms edges_27924
#print axioms cover_27924
#print axioms edges_27925
#print axioms cover_27925
#print axioms edges_27926
#print axioms cover_27926
#print axioms edges_27927
#print axioms cover_27927
#print axioms edges_27928
#print axioms cover_27928
#print axioms edges_27929
#print axioms cover_27929
#print axioms edges_27930
#print axioms cover_27930
#print axioms edges_27931
#print axioms cover_27931
#print axioms edges_27932
#print axioms cover_27932
#print axioms edges_27933
#print axioms cover_27933
#print axioms query6236_plain_cover
#print axioms query6236_terminal_filter_exact
#print axioms query6236_terminal_row_mem

end PhaseOneThreeSaved6236PrefixCover
end UniformCapLeftTailDynamics
