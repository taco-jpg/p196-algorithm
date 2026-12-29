import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q1 query7187 coverage from recorded child identifiers.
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
namespace PhaseOneThreeSaved7187PrefixCover

def query7187Target : List Nat := [10,10,5,7,6,6,9,2,16,16]
def query7187Alternatives : List EndpointRow :=
  [([12,11,10,7,0,7,16,9,2,9],1,1)]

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

private def rows_11389 : List EndpointRow := []

private theorem edges_11389 :
    prefixPortTransitions 16 [] 1 0 1 0 6=[] := by
  decide

private theorem cover_11389 :
    PlainNodeCoverage [16] [] 1 0 1 0 6 rows_11389 := by
  apply prefix_cons_cover_of_edges 16 [] [] 1 0 1 0 6
    [] (fun row => row∈rows_11389) edges_11389
  intro edge hEdge
  cases hEdge

private def rows_11390 : List EndpointRow := (rows_153.map (prependEndpoint 14))

private theorem edges_11390 :
    prefixPortTransitions 16 [] 1 0 1 1 7=[(14,0,1)] := by
  decide

private theorem cover_11390 :
    PlainNodeCoverage [16] [] 1 0 1 1 7 rows_11390 := by
  apply prefix_cons_cover_of_edges 16 [] [] 1 0 1 1 7
    [(14,0,1)] (fun row => row∈rows_11390) edges_11390
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 14 row∈rows_11390
    intro row hRow
    have hMember : row∈rows_153 := cover_153 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_11396 : List EndpointRow := []

private theorem edges_11396 :
    prefixPortTransitions 16 [] 0 0 1 0 6=[] := by
  decide

private theorem cover_11396 :
    PlainNodeCoverage [16] [] 0 0 1 0 6 rows_11396 := by
  apply prefix_cons_cover_of_edges 16 [] [] 0 0 1 0 6
    [] (fun row => row∈rows_11396) edges_11396
  intro edge hEdge
  cases hEdge

private def rows_11397 : List EndpointRow := (rows_151.map (prependEndpoint 9)) ++ (rows_152.map (prependEndpoint 14))

private theorem edges_11397 :
    prefixPortTransitions 16 [] 0 0 1 1 7=[(9,1,1),(14,1,1)] := by
  decide

private theorem cover_11397 :
    PlainNodeCoverage [16] [] 0 0 1 1 7 rows_11397 := by
  apply prefix_cons_cover_of_edges 16 [] [] 0 0 1 1 7
    [(9,1,1),(14,1,1)] (fun row => row∈rows_11397) edges_11397
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 0 →
          prependEndpoint 9 row∈rows_11397
    intro row hRow
    have hMember : row∈rows_151 := cover_151 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 1 0 →
          prependEndpoint 14 row∈rows_11397
    intro row hRow
    have hMember : row∈rows_152 := cover_152 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_11404 : List EndpointRow := []

private theorem edges_11404 :
    prefixPortTransitions 16 [] 1 0 0 0 6=[] := by
  decide

private theorem cover_11404 :
    PlainNodeCoverage [16] [] 1 0 0 0 6 rows_11404 := by
  apply prefix_cons_cover_of_edges 16 [] [] 1 0 0 0 6
    [] (fun row => row∈rows_11404) edges_11404
  intro edge hEdge
  cases hEdge

private def rows_11405 : List EndpointRow := (rows_154.map (prependEndpoint 4)) ++ (rows_153.map (prependEndpoint 9))

private theorem edges_11405 :
    prefixPortTransitions 16 [] 1 0 0 1 7=[(4,0,1),(9,0,1)] := by
  decide

private theorem cover_11405 :
    PlainNodeCoverage [16] [] 1 0 0 1 7 rows_11405 := by
  apply prefix_cons_cover_of_edges 16 [] [] 1 0 0 1 7
    [(4,0,1),(9,0,1)] (fun row => row∈rows_11405) edges_11405
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 1 0 →
          prependEndpoint 4 row∈rows_11405
    intro row hRow
    have hMember : row∈rows_154 := cover_154 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 9 row∈rows_11405
    intro row hRow
    have hMember : row∈rows_153 := cover_153 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_11411 : List EndpointRow := []

private theorem edges_11411 :
    prefixPortTransitions 16 [] 0 0 0 0 6=[] := by
  decide

private theorem cover_11411 :
    PlainNodeCoverage [16] [] 0 0 0 0 6 rows_11411 := by
  apply prefix_cons_cover_of_edges 16 [] [] 0 0 0 0 6
    [] (fun row => row∈rows_11411) edges_11411
  intro edge hEdge
  cases hEdge

private def rows_11412 : List EndpointRow := (rows_151.map (prependEndpoint 4))

private theorem edges_11412 :
    prefixPortTransitions 16 [] 0 0 0 1 7=[(4,1,1)] := by
  decide

private theorem cover_11412 :
    PlainNodeCoverage [16] [] 0 0 0 1 7 rows_11412 := by
  apply prefix_cons_cover_of_edges 16 [] [] 0 0 0 1 7
    [(4,1,1)] (fun row => row∈rows_11412) edges_11412
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 0 →
          prependEndpoint 4 row∈rows_11412
    intro row hRow
    have hMember : row∈rows_151 := cover_151 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21220 : List EndpointRow := (rows_11404.map (prependEndpoint 13)) ++ (rows_11405.map (prependEndpoint 13))

private theorem edges_21220 :
    prefixPortTransitions 16 [] 0 1 1 0 9=[(13,0,0),(13,0,1)] := by
  decide

private theorem cover_21220 :
    PlainNodeCoverage [16,16] [] 0 1 1 0 9 rows_21220 := by
  apply prefix_cons_cover_of_edges 16 [16] [] 0 1 1 0 9
    [(13,0,0),(13,0,1)] (fun row => row∈rows_21220) edges_21220
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_21220
    intro row hRow
    have hMember : row∈rows_11404 := cover_11404 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_21220
    intro row hRow
    have hMember : row∈rows_11405 := cover_11405 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21228 : List EndpointRow := (rows_11411.map (prependEndpoint 3)) ++ (rows_11412.map (prependEndpoint 3))

private theorem edges_21228 :
    prefixPortTransitions 16 [] 0 1 0 0 9=[(3,0,0),(3,0,1)] := by
  decide

private theorem cover_21228 :
    PlainNodeCoverage [16,16] [] 0 1 0 0 9 rows_21228 := by
  apply prefix_cons_cover_of_edges 16 [16] [] 0 1 0 0 9
    [(3,0,0),(3,0,1)] (fun row => row∈rows_21228) edges_21228
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_21228
    intro row hRow
    have hMember : row∈rows_11411 := cover_11411 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_21228
    intro row hRow
    have hMember : row∈rows_11412 := cover_11412 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21229 : List EndpointRow := (rows_11396.map (prependEndpoint 2)) ++ (rows_11397.map (prependEndpoint 2))

private theorem edges_21229 :
    prefixPortTransitions 16 [] 1 1 0 0 9=[(2,1,0),(2,1,1)] := by
  decide

private theorem cover_21229 :
    PlainNodeCoverage [16,16] [] 1 1 0 0 9 rows_21229 := by
  apply prefix_cons_cover_of_edges 16 [16] [] 1 1 0 0 9
    [(2,1,0),(2,1,1)] (fun row => row∈rows_21229) edges_21229
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_21229
    intro row hRow
    have hMember : row∈rows_11396 := cover_11396 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_21229
    intro row hRow
    have hMember : row∈rows_11397 := cover_11397 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21238 : List EndpointRow := (rows_11389.map (prependEndpoint 12)) ++ (rows_11390.map (prependEndpoint 12))

private theorem edges_21238 :
    prefixPortTransitions 16 [] 1 1 1 0 9=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21238 :
    PlainNodeCoverage [16,16] [] 1 1 1 0 9 rows_21238 := by
  apply prefix_cons_cover_of_edges 16 [16] [] 1 1 1 0 9
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21238) edges_21238
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_21238
    intro row hRow
    have hMember : row∈rows_11389 := cover_11389 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_21238
    intro row hRow
    have hMember : row∈rows_11390 := cover_11390 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21513 : List EndpointRow := []

private theorem edges_21513 :
    prefixPortTransitions 2 [] 1 0 1 0 3=[] := by
  decide

private theorem cover_21513 :
    PlainNodeCoverage [2,16,16] [] 1 0 1 0 3 rows_21513 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 0 1 0 3
    [] (fun row => row∈rows_21513) edges_21513
  intro edge hEdge
  cases hEdge

private def rows_21514 : List EndpointRow := []

private theorem edges_21514 :
    prefixPortTransitions 2 [] 1 0 1 1 4=[] := by
  decide

private theorem cover_21514 :
    PlainNodeCoverage [2,16,16] [] 1 0 1 1 4 rows_21514 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 0 1 1 4
    [] (fun row => row∈rows_21514) edges_21514
  intro edge hEdge
  cases hEdge

private def rows_21515 : List EndpointRow := (rows_21513.map (prependEndpoint 11)) ++ (rows_21514.map (prependEndpoint 11))

private theorem edges_21515 :
    prefixPortTransitions 9 [] 0 0 1 0 6=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_21515 :
    PlainNodeCoverage [9,2,16,16] [] 0 0 1 0 6 rows_21515 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 0 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_21515) edges_21515
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_21515
    intro row hRow
    have hMember : row∈rows_21513 := cover_21513 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_21515
    intro row hRow
    have hMember : row∈rows_21514 := cover_21514 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21516 : List EndpointRow := (rows_21228.map (prependEndpoint 4)) ++ (rows_21229.map (prependEndpoint 9))

private theorem edges_21516 :
    prefixPortTransitions 2 [] 1 1 0 0 2=[(4,0,0),(9,0,0)] := by
  decide

private theorem cover_21516 :
    PlainNodeCoverage [2,16,16] [] 1 1 0 0 2 rows_21516 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 1 0 0 2
    [(4,0,0),(9,0,0)] (fun row => row∈rows_21516) edges_21516
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,16] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_21516
    intro row hRow
    have hMember : row∈rows_21228 := cover_21228 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,16] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_21516
    intro row hRow
    have hMember : row∈rows_21229 := cover_21229 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21517 : List EndpointRow := []

private theorem edges_21517 :
    prefixPortTransitions 2 [] 1 1 0 1 3=[] := by
  decide

private theorem cover_21517 :
    PlainNodeCoverage [2,16,16] [] 1 1 0 1 3 rows_21517 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 1 0 1 3
    [] (fun row => row∈rows_21517) edges_21517
  intro edge hEdge
  cases hEdge

private def rows_21518 : List EndpointRow := (rows_21516.map (prependEndpoint 16)) ++ (rows_21517.map (prependEndpoint 16))

private theorem edges_21518 :
    prefixPortTransitions 9 [] 0 0 1 1 7=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_21518 :
    PlainNodeCoverage [9,2,16,16] [] 0 0 1 1 7 rows_21518 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 0 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_21518) edges_21518
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_21518
    intro row hRow
    have hMember : row∈rows_21516 := cover_21516 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_21518
    intro row hRow
    have hMember : row∈rows_21517 := cover_21517 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21519 : List EndpointRow := (rows_21515.map (prependEndpoint 2)) ++ (rows_21518.map (prependEndpoint 2))

private theorem edges_21519 :
    prefixPortTransitions 6 [] 1 0 0 0 0=[(2,1,0),(2,1,1)] := by
  decide

private theorem cover_21519 :
    PlainNodeCoverage [6,9,2,16,16] [] 1 0 0 0 0 rows_21519 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 1 0 0 0 0
    [(2,1,0),(2,1,1)] (fun row => row∈rows_21519) edges_21519
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_21519
    intro row hRow
    have hMember : row∈rows_21515 := cover_21515 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_21519
    intro row hRow
    have hMember : row∈rows_21518 := cover_21518 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21520 : List EndpointRow := []

private theorem edges_21520 :
    prefixPortTransitions 2 [] 0 0 1 0 3=[] := by
  decide

private theorem cover_21520 :
    PlainNodeCoverage [2,16,16] [] 0 0 1 0 3 rows_21520 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 0 1 0 3
    [] (fun row => row∈rows_21520) edges_21520
  intro edge hEdge
  cases hEdge

private def rows_21521 : List EndpointRow := []

private theorem edges_21521 :
    prefixPortTransitions 2 [] 0 0 1 1 4=[] := by
  decide

private theorem cover_21521 :
    PlainNodeCoverage [2,16,16] [] 0 0 1 1 4 rows_21521 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 0 1 1 4
    [] (fun row => row∈rows_21521) edges_21521
  intro edge hEdge
  cases hEdge

private def rows_21522 : List EndpointRow := (rows_21520.map (prependEndpoint 1)) ++ (rows_21521.map (prependEndpoint 1))

private theorem edges_21522 :
    prefixPortTransitions 9 [] 0 1 0 0 5=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_21522 :
    PlainNodeCoverage [9,2,16,16] [] 0 1 0 0 5 rows_21522 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 1 0 0 5
    [(1,1,0),(1,1,1)] (fun row => row∈rows_21522) edges_21522
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_21522
    intro row hRow
    have hMember : row∈rows_21520 := cover_21520 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_21522
    intro row hRow
    have hMember : row∈rows_21521 := cover_21521 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21523 : List EndpointRow := (rows_21220.map (prependEndpoint 4))

private theorem edges_21523 :
    prefixPortTransitions 2 [] 0 1 0 0 2=[(4,1,0)] := by
  decide

private theorem cover_21523 :
    PlainNodeCoverage [2,16,16] [] 0 1 0 0 2 rows_21523 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 1 0 0 2
    [(4,1,0)] (fun row => row∈rows_21523) edges_21523
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,16] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_21523
    intro row hRow
    have hMember : row∈rows_21220 := cover_21220 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21524 : List EndpointRow := []

private theorem edges_21524 :
    prefixPortTransitions 2 [] 0 1 0 1 3=[] := by
  decide

private theorem cover_21524 :
    PlainNodeCoverage [2,16,16] [] 0 1 0 1 3 rows_21524 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 1 0 1 3
    [] (fun row => row∈rows_21524) edges_21524
  intro edge hEdge
  cases hEdge

private def rows_21525 : List EndpointRow := (rows_21523.map (prependEndpoint 6)) ++ (rows_21524.map (prependEndpoint 6))

private theorem edges_21525 :
    prefixPortTransitions 9 [] 0 1 0 1 6=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_21525 :
    PlainNodeCoverage [9,2,16,16] [] 0 1 0 1 6 rows_21525 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 1 0 1 6
    [(6,0,0),(6,0,1)] (fun row => row∈rows_21525) edges_21525
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_21525
    intro row hRow
    have hMember : row∈rows_21523 := cover_21523 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_21525
    intro row hRow
    have hMember : row∈rows_21524 := cover_21524 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21526 : List EndpointRow := (rows_21522.map (prependEndpoint 7)) ++ (rows_21525.map (prependEndpoint 7))

private theorem edges_21526 :
    prefixPortTransitions 6 [] 1 0 0 1 1=[(7,0,0),(7,0,1)] := by
  decide

private theorem cover_21526 :
    PlainNodeCoverage [6,9,2,16,16] [] 1 0 0 1 1 rows_21526 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 1 0 0 1 1
    [(7,0,0),(7,0,1)] (fun row => row∈rows_21526) edges_21526
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_21526
    intro row hRow
    have hMember : row∈rows_21522 := cover_21522 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_21526
    intro row hRow
    have hMember : row∈rows_21525 := cover_21525 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21527 : List EndpointRow := (rows_21519.map (prependEndpoint 10)) ++ (rows_21526.map (prependEndpoint 10))

private theorem edges_21527 :
    prefixPortTransitions 6 [] 0 0 1 0 6=[(10,0,0),(10,0,1)] := by
  decide

private theorem cover_21527 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 0 1 0 6 rows_21527 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 0 1 0 6
    [(10,0,0),(10,0,1)] (fun row => row∈rows_21527) edges_21527
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_21527
    intro row hRow
    have hMember : row∈rows_21519 := cover_21519 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_21527
    intro row hRow
    have hMember : row∈rows_21526 := cover_21526 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21528 : List EndpointRow := []

private theorem edges_21528 :
    prefixPortTransitions 6 [] 0 0 1 1 7=[] := by
  decide

private theorem cover_21528 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 0 1 1 7 rows_21528 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 0 1 1 7
    [] (fun row => row∈rows_21528) edges_21528
  intro edge hEdge
  cases hEdge

private def rows_21529 : List EndpointRow := (rows_21527.map (prependEndpoint 2)) ++ (rows_21528.map (prependEndpoint 2))

private theorem edges_21529 :
    prefixPortTransitions 7 [] 1 0 0 0 1=[(2,1,0),(2,1,1)] := by
  decide

private theorem cover_21529 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 1 0 0 0 1 rows_21529 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 1 0 0 0 1
    [(2,1,0),(2,1,1)] (fun row => row∈rows_21529) edges_21529
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_21529
    intro row hRow
    have hMember : row∈rows_21527 := cover_21527 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_21529
    intro row hRow
    have hMember : row∈rows_21528 := cover_21528 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21530 : List EndpointRow := (rows_21520.map (prependEndpoint 1)) ++ (rows_21521.map (prependEndpoint 1))

private theorem edges_21530 :
    prefixPortTransitions 9 [] 0 0 0 0 6=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_21530 :
    PlainNodeCoverage [9,2,16,16] [] 0 0 0 0 6 rows_21530 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 0 0 0 6
    [(1,1,0),(1,1,1)] (fun row => row∈rows_21530) edges_21530
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_21530
    intro row hRow
    have hMember : row∈rows_21520 := cover_21520 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_21530
    intro row hRow
    have hMember : row∈rows_21521 := cover_21521 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21531 : List EndpointRow := (rows_21523.map (prependEndpoint 6)) ++ (rows_21524.map (prependEndpoint 6))

private theorem edges_21531 :
    prefixPortTransitions 9 [] 0 0 0 1 7=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_21531 :
    PlainNodeCoverage [9,2,16,16] [] 0 0 0 1 7 rows_21531 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 0 0 1 7
    [(6,0,0),(6,0,1)] (fun row => row∈rows_21531) edges_21531
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_21531
    intro row hRow
    have hMember : row∈rows_21523 := cover_21523 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_21531
    intro row hRow
    have hMember : row∈rows_21524 := cover_21524 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21532 : List EndpointRow := (rows_21530.map (prependEndpoint 3)) ++ (rows_21531.map (prependEndpoint 3))

private theorem edges_21532 :
    prefixPortTransitions 6 [] 0 0 0 0 0=[(3,0,0),(3,0,1)] := by
  decide

private theorem cover_21532 :
    PlainNodeCoverage [6,9,2,16,16] [] 0 0 0 0 0 rows_21532 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 0 0 0 0 0
    [(3,0,0),(3,0,1)] (fun row => row∈rows_21532) edges_21532
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_21532
    intro row hRow
    have hMember : row∈rows_21530 := cover_21530 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_21532
    intro row hRow
    have hMember : row∈rows_21531 := cover_21531 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21533 : List EndpointRow := (rows_21513.map (prependEndpoint 11)) ++ (rows_21514.map (prependEndpoint 11))

private theorem edges_21533 :
    prefixPortTransitions 9 [] 0 1 1 0 5=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_21533 :
    PlainNodeCoverage [9,2,16,16] [] 0 1 1 0 5 rows_21533 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 1 1 0 5
    [(11,1,0),(11,1,1)] (fun row => row∈rows_21533) edges_21533
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_21533
    intro row hRow
    have hMember : row∈rows_21513 := cover_21513 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_21533
    intro row hRow
    have hMember : row∈rows_21514 := cover_21514 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21534 : List EndpointRow := (rows_21516.map (prependEndpoint 16)) ++ (rows_21517.map (prependEndpoint 16))

private theorem edges_21534 :
    prefixPortTransitions 9 [] 0 1 1 1 6=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_21534 :
    PlainNodeCoverage [9,2,16,16] [] 0 1 1 1 6 rows_21534 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 0 1 1 1 6
    [(16,0,0),(16,0,1)] (fun row => row∈rows_21534) edges_21534
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_21534
    intro row hRow
    have hMember : row∈rows_21516 := cover_21516 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_21534
    intro row hRow
    have hMember : row∈rows_21517 := cover_21517 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21535 : List EndpointRow := (rows_21533.map (prependEndpoint 7)) ++ (rows_21534.map (prependEndpoint 7))

private theorem edges_21535 :
    prefixPortTransitions 6 [] 0 0 0 1 1=[(7,1,0),(7,1,1)] := by
  decide

private theorem cover_21535 :
    PlainNodeCoverage [6,9,2,16,16] [] 0 0 0 1 1 rows_21535 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 0 0 0 1 1
    [(7,1,0),(7,1,1)] (fun row => row∈rows_21535) edges_21535
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_21535
    intro row hRow
    have hMember : row∈rows_21533 := cover_21533 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_21535
    intro row hRow
    have hMember : row∈rows_21534 := cover_21534 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21536 : List EndpointRow := (rows_21532.map (prependEndpoint 0)) ++ (rows_21535.map (prependEndpoint 0))

private theorem edges_21536 :
    prefixPortTransitions 6 [] 0 1 0 0 5=[(0,0,0),(0,0,1)] := by
  decide

private theorem cover_21536 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 1 0 0 5 rows_21536 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun row => row∈rows_21536) edges_21536
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_21536
    intro row hRow
    have hMember : row∈rows_21532 := cover_21532 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_21536
    intro row hRow
    have hMember : row∈rows_21535 := cover_21535 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21537 : List EndpointRow := []

private theorem edges_21537 :
    prefixPortTransitions 2 [] 1 0 0 0 3=[] := by
  decide

private theorem cover_21537 :
    PlainNodeCoverage [2,16,16] [] 1 0 0 0 3 rows_21537 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 0 0 0 3
    [] (fun row => row∈rows_21537) edges_21537
  intro edge hEdge
  cases hEdge

private def rows_21538 : List EndpointRow := []

private theorem edges_21538 :
    prefixPortTransitions 2 [] 1 0 0 1 4=[] := by
  decide

private theorem cover_21538 :
    PlainNodeCoverage [2,16,16] [] 1 0 0 1 4 rows_21538 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 0 0 1 4
    [] (fun row => row∈rows_21538) edges_21538
  intro edge hEdge
  cases hEdge

private def rows_21539 : List EndpointRow := (rows_21537.map (prependEndpoint 11)) ++ (rows_21538.map (prependEndpoint 11))

private theorem edges_21539 :
    prefixPortTransitions 9 [] 1 1 1 0 5=[(11,0,0),(11,0,1)] := by
  decide

private theorem cover_21539 :
    PlainNodeCoverage [9,2,16,16] [] 1 1 1 0 5 rows_21539 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 1 1 1 0 5
    [(11,0,0),(11,0,1)] (fun row => row∈rows_21539) edges_21539
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_21539
    intro row hRow
    have hMember : row∈rows_21537 := cover_21537 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_21539
    intro row hRow
    have hMember : row∈rows_21538 := cover_21538 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21540 : List EndpointRow := (rows_21229.map (prependEndpoint 14))

private theorem edges_21540 :
    prefixPortTransitions 2 [] 1 1 1 0 2=[(14,0,0)] := by
  decide

private theorem cover_21540 :
    PlainNodeCoverage [2,16,16] [] 1 1 1 0 2 rows_21540 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 1 1 0 2
    [(14,0,0)] (fun row => row∈rows_21540) edges_21540
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,16] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_21540
    intro row hRow
    have hMember : row∈rows_21229 := cover_21229 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21541 : List EndpointRow := []

private theorem edges_21541 :
    prefixPortTransitions 2 [] 1 1 1 1 3=[] := by
  decide

private theorem cover_21541 :
    PlainNodeCoverage [2,16,16] [] 1 1 1 1 3 rows_21541 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 1 1 1 1 3
    [] (fun row => row∈rows_21541) edges_21541
  intro edge hEdge
  cases hEdge

private def rows_21542 : List EndpointRow := (rows_21540.map (prependEndpoint 15)) ++ (rows_21541.map (prependEndpoint 15))

private theorem edges_21542 :
    prefixPortTransitions 9 [] 1 1 1 1 6=[(15,1,0),(15,1,1)] := by
  decide

private theorem cover_21542 :
    PlainNodeCoverage [9,2,16,16] [] 1 1 1 1 6 rows_21542 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 1 1 1 1 6
    [(15,1,0),(15,1,1)] (fun row => row∈rows_21542) edges_21542
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_21542
    intro row hRow
    have hMember : row∈rows_21540 := cover_21540 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_21542
    intro row hRow
    have hMember : row∈rows_21541 := cover_21541 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21543 : List EndpointRow := (rows_21539.map (prependEndpoint 17)) ++ (rows_21542.map (prependEndpoint 17))

private theorem edges_21543 :
    prefixPortTransitions 6 [] 0 1 1 1 0=[(17,1,0),(17,1,1)] := by
  decide

private theorem cover_21543 :
    PlainNodeCoverage [6,9,2,16,16] [] 0 1 1 1 0 rows_21543 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 0 1 1 1 0
    [(17,1,0),(17,1,1)] (fun row => row∈rows_21543) edges_21543
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_21543
    intro row hRow
    have hMember : row∈rows_21539 := cover_21539 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_21543
    intro row hRow
    have hMember : row∈rows_21542 := cover_21542 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21544 : List EndpointRow := (rows_21543.map (prependEndpoint 4))

private theorem edges_21544 :
    prefixPortTransitions 6 [] 0 1 0 1 6=[(4,1,1)] := by
  decide

private theorem cover_21544 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 1 0 1 6 rows_21544 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 1 0 1 6
    [(4,1,1)] (fun row => row∈rows_21544) edges_21544
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 0 1 1 1 0 →
          prependEndpoint 4 row∈rows_21544
    intro row hRow
    have hMember : row∈rows_21543 := cover_21543 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21545 : List EndpointRow := (rows_21536.map (prependEndpoint 7)) ++ (rows_21544.map (prependEndpoint 7))

private theorem edges_21545 :
    prefixPortTransitions 7 [] 1 0 0 1 2=[(7,0,0),(7,0,1)] := by
  decide

private theorem cover_21545 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 1 0 0 1 2 rows_21545 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 1 0 0 1 2
    [(7,0,0),(7,0,1)] (fun row => row∈rows_21545) edges_21545
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_21545
    intro row hRow
    have hMember : row∈rows_21536 := cover_21536 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_21545
    intro row hRow
    have hMember : row∈rows_21544 := cover_21544 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21546 : List EndpointRow := (rows_21529.map (prependEndpoint 10)) ++ (rows_21545.map (prependEndpoint 10))

private theorem edges_21546 :
    prefixPortTransitions 5 [] 1 0 1 0 4=[(10,0,0),(10,0,1)] := by
  decide

private theorem cover_21546 :
    PlainNodeCoverage [5,7,6,6,9,2,16,16] [] 1 0 1 0 4 rows_21546 := by
  apply prefix_cons_cover_of_edges 5 [7,6,6,9,2,16,16] [] 1 0 1 0 4
    [(10,0,0),(10,0,1)] (fun row => row∈rows_21546) edges_21546
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈rows_21546
    intro row hRow
    have hMember : row∈rows_21529 := cover_21529 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈rows_21546
    intro row hRow
    have hMember : row∈rows_21545 := cover_21545 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21547 : List EndpointRow := (rows_21537.map (prependEndpoint 11)) ++ (rows_21538.map (prependEndpoint 11))

private theorem edges_21547 :
    prefixPortTransitions 9 [] 1 0 1 0 6=[(11,0,0),(11,0,1)] := by
  decide

private theorem cover_21547 :
    PlainNodeCoverage [9,2,16,16] [] 1 0 1 0 6 rows_21547 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 1 0 1 0 6
    [(11,0,0),(11,0,1)] (fun row => row∈rows_21547) edges_21547
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_21547
    intro row hRow
    have hMember : row∈rows_21537 := cover_21537 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_21547
    intro row hRow
    have hMember : row∈rows_21538 := cover_21538 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21548 : List EndpointRow := (rows_21540.map (prependEndpoint 15)) ++ (rows_21541.map (prependEndpoint 15))

private theorem edges_21548 :
    prefixPortTransitions 9 [] 1 0 1 1 7=[(15,1,0),(15,1,1)] := by
  decide

private theorem cover_21548 :
    PlainNodeCoverage [9,2,16,16] [] 1 0 1 1 7 rows_21548 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 1 0 1 1 7
    [(15,1,0),(15,1,1)] (fun row => row∈rows_21548) edges_21548
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_21548
    intro row hRow
    have hMember : row∈rows_21540 := cover_21540 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_21548
    intro row hRow
    have hMember : row∈rows_21541 := cover_21541 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21549 : List EndpointRow := (rows_21547.map (prependEndpoint 12)) ++ (rows_21548.map (prependEndpoint 12))

private theorem edges_21549 :
    prefixPortTransitions 6 [] 1 0 1 0 0=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21549 :
    PlainNodeCoverage [6,9,2,16,16] [] 1 0 1 0 0 rows_21549 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 1 0 1 0 0
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21549) edges_21549
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_21549
    intro row hRow
    have hMember : row∈rows_21547 := cover_21547 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_21549
    intro row hRow
    have hMember : row∈rows_21548 := cover_21548 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21550 : List EndpointRow := []

private theorem edges_21550 :
    prefixPortTransitions 2 [] 0 0 0 0 3=[] := by
  decide

private theorem cover_21550 :
    PlainNodeCoverage [2,16,16] [] 0 0 0 0 3 rows_21550 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 0 0 0 3
    [] (fun row => row∈rows_21550) edges_21550
  intro edge hEdge
  cases hEdge

private def rows_21551 : List EndpointRow := []

private theorem edges_21551 :
    prefixPortTransitions 2 [] 0 0 0 1 4=[] := by
  decide

private theorem cover_21551 :
    PlainNodeCoverage [2,16,16] [] 0 0 0 1 4 rows_21551 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 0 0 1 4
    [] (fun row => row∈rows_21551) edges_21551
  intro edge hEdge
  cases hEdge

private def rows_21552 : List EndpointRow := (rows_21550.map (prependEndpoint 1)) ++ (rows_21551.map (prependEndpoint 1))

private theorem edges_21552 :
    prefixPortTransitions 9 [] 1 1 0 0 5=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_21552 :
    PlainNodeCoverage [9,2,16,16] [] 1 1 0 0 5 rows_21552 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 1 1 0 0 5
    [(1,0,0),(1,0,1)] (fun row => row∈rows_21552) edges_21552
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_21552
    intro row hRow
    have hMember : row∈rows_21550 := cover_21550 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_21552
    intro row hRow
    have hMember : row∈rows_21551 := cover_21551 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21553 : List EndpointRow := (rows_21220.map (prependEndpoint 9)) ++ (rows_21238.map (prependEndpoint 14))

private theorem edges_21553 :
    prefixPortTransitions 2 [] 0 1 1 0 2=[(9,1,0),(14,1,0)] := by
  decide

private theorem cover_21553 :
    PlainNodeCoverage [2,16,16] [] 0 1 1 0 2 rows_21553 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 1 1 0 2
    [(9,1,0),(14,1,0)] (fun row => row∈rows_21553) edges_21553
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,16] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_21553
    intro row hRow
    have hMember : row∈rows_21220 := cover_21220 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,16] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_21553
    intro row hRow
    have hMember : row∈rows_21238 := cover_21238 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21554 : List EndpointRow := []

private theorem edges_21554 :
    prefixPortTransitions 2 [] 0 1 1 1 3=[] := by
  decide

private theorem cover_21554 :
    PlainNodeCoverage [2,16,16] [] 0 1 1 1 3 rows_21554 := by
  apply prefix_cons_cover_of_edges 2 [16,16] [] 0 1 1 1 3
    [] (fun row => row∈rows_21554) edges_21554
  intro edge hEdge
  cases hEdge

private def rows_21555 : List EndpointRow := (rows_21553.map (prependEndpoint 5)) ++ (rows_21554.map (prependEndpoint 5))

private theorem edges_21555 :
    prefixPortTransitions 9 [] 1 1 0 1 6=[(5,1,0),(5,1,1)] := by
  decide

private theorem cover_21555 :
    PlainNodeCoverage [9,2,16,16] [] 1 1 0 1 6 rows_21555 := by
  apply prefix_cons_cover_of_edges 9 [2,16,16] [] 1 1 0 1 6
    [(5,1,0),(5,1,1)] (fun row => row∈rows_21555) edges_21555
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_21555
    intro row hRow
    have hMember : row∈rows_21553 := cover_21553 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [2,16,16] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_21555
    intro row hRow
    have hMember : row∈rows_21554 := cover_21554 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21556 : List EndpointRow := (rows_21552.map (prependEndpoint 17)) ++ (rows_21555.map (prependEndpoint 17))

private theorem edges_21556 :
    prefixPortTransitions 6 [] 1 0 1 1 1=[(17,0,0),(17,0,1)] := by
  decide

private theorem cover_21556 :
    PlainNodeCoverage [6,9,2,16,16] [] 1 0 1 1 1 rows_21556 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 1 0 1 1 1
    [(17,0,0),(17,0,1)] (fun row => row∈rows_21556) edges_21556
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_21556
    intro row hRow
    have hMember : row∈rows_21552 := cover_21552 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_21556
    intro row hRow
    have hMember : row∈rows_21555 := cover_21555 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21557 : List EndpointRow := (rows_21549.map (prependEndpoint 9)) ++ (rows_21556.map (prependEndpoint 9))

private theorem edges_21557 :
    prefixPortTransitions 6 [] 1 0 1 0 6=[(9,1,0),(9,1,1)] := by
  decide

private theorem cover_21557 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 0 1 0 6 rows_21557 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 0 1 0 6
    [(9,1,0),(9,1,1)] (fun row => row∈rows_21557) edges_21557
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_21557
    intro row hRow
    have hMember : row∈rows_21549 := cover_21549 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_21557
    intro row hRow
    have hMember : row∈rows_21556 := cover_21556 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21558 : List EndpointRow := []

private theorem edges_21558 :
    prefixPortTransitions 6 [] 1 0 1 1 7=[] := by
  decide

private theorem cover_21558 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 0 1 1 7 rows_21558 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 0 1 1 7
    [] (fun row => row∈rows_21558) edges_21558
  intro edge hEdge
  cases hEdge

private def rows_21559 : List EndpointRow := (rows_21557.map (prependEndpoint 12)) ++ (rows_21558.map (prependEndpoint 12))

private theorem edges_21559 :
    prefixPortTransitions 7 [] 1 1 1 0 0=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21559 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 1 1 1 0 0 rows_21559 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 1 1 1 0 0
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21559) edges_21559
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_21559
    intro row hRow
    have hMember : row∈rows_21557 := cover_21557 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_21559
    intro row hRow
    have hMember : row∈rows_21558 := cover_21558 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21560 : List EndpointRow := []

private theorem edges_21560 :
    prefixPortTransitions 6 [] 1 1 0 0 5=[] := by
  decide

private theorem cover_21560 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 1 0 0 5 rows_21560 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 1 0 0 5
    [] (fun row => row∈rows_21560) edges_21560
  intro edge hEdge
  cases hEdge

private def rows_21561 : List EndpointRow := (rows_21533.map (prependEndpoint 7)) ++ (rows_21534.map (prependEndpoint 7))

private theorem edges_21561 :
    prefixPortTransitions 6 [] 0 1 0 1 0=[(7,1,0),(7,1,1)] := by
  decide

private theorem cover_21561 :
    PlainNodeCoverage [6,9,2,16,16] [] 0 1 0 1 0 rows_21561 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 0 1 0 1 0
    [(7,1,0),(7,1,1)] (fun row => row∈rows_21561) edges_21561
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_21561
    intro row hRow
    have hMember : row∈rows_21533 := cover_21533 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_21561
    intro row hRow
    have hMember : row∈rows_21534 := cover_21534 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21562 : List EndpointRow := (rows_21522.map (prependEndpoint 7)) ++ (rows_21525.map (prependEndpoint 7))

private theorem edges_21562 :
    prefixPortTransitions 6 [] 1 1 0 1 0=[(7,0,0),(7,0,1)] := by
  decide

private theorem cover_21562 :
    PlainNodeCoverage [6,9,2,16,16] [] 1 1 0 1 0 rows_21562 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 1 1 0 1 0
    [(7,0,0),(7,0,1)] (fun row => row∈rows_21562) edges_21562
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈rows_21562
    intro row hRow
    have hMember : row∈rows_21522 := cover_21522 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈rows_21562
    intro row hRow
    have hMember : row∈rows_21525 := cover_21525 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21563 : List EndpointRow := (rows_21561.map (prependEndpoint 4)) ++ (rows_21562.map (prependEndpoint 9))

private theorem edges_21563 :
    prefixPortTransitions 6 [] 1 1 0 1 6=[(4,0,1),(9,0,1)] := by
  decide

private theorem cover_21563 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 1 0 1 6 rows_21563 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 1 0 1 6
    [(4,0,1),(9,0,1)] (fun row => row∈rows_21563) edges_21563
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 0 1 0 1 0 →
          prependEndpoint 4 row∈rows_21563
    intro row hRow
    have hMember : row∈rows_21561 := cover_21561 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 1 0 1 0 →
          prependEndpoint 9 row∈rows_21563
    intro row hRow
    have hMember : row∈rows_21562 := cover_21562 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21564 : List EndpointRow := (rows_21560.map (prependEndpoint 17)) ++ (rows_21563.map (prependEndpoint 17))

private theorem edges_21564 :
    prefixPortTransitions 7 [] 1 1 1 1 1=[(17,0,0),(17,0,1)] := by
  decide

private theorem cover_21564 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 1 1 1 1 1 rows_21564 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 1 1 1 1 1
    [(17,0,0),(17,0,1)] (fun row => row∈rows_21564) edges_21564
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_21564
    intro row hRow
    have hMember : row∈rows_21560 := cover_21560 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_21564
    intro row hRow
    have hMember : row∈rows_21563 := cover_21563 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21565 : List EndpointRow := (rows_21559.map (prependEndpoint 14)) ++ (rows_21564.map (prependEndpoint 14))

private theorem edges_21565 :
    prefixPortTransitions 5 [] 1 0 1 1 5=[(14,1,0),(14,1,1)] := by
  decide

private theorem cover_21565 :
    PlainNodeCoverage [5,7,6,6,9,2,16,16] [] 1 0 1 1 5 rows_21565 := by
  apply prefix_cons_cover_of_edges 5 [7,6,6,9,2,16,16] [] 1 0 1 1 5
    [(14,1,0),(14,1,1)] (fun row => row∈rows_21565) edges_21565
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈rows_21565
    intro row hRow
    have hMember : row∈rows_21559 := cover_21559 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈rows_21565
    intro row hRow
    have hMember : row∈rows_21564 := cover_21564 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21566 : List EndpointRow := (rows_21546.map (prependEndpoint 11)) ++ (rows_21565.map (prependEndpoint 11))

private theorem edges_21566 :
    prefixPortTransitions 10 [] 1 0 1 0 6=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_21566 :
    PlainNodeCoverage [10,5,7,6,6,9,2,16,16] [] 1 0 1 0 6 rows_21566 := by
  apply prefix_cons_cover_of_edges 10 [5,7,6,6,9,2,16,16] [] 1 0 1 0 6
    [(11,1,0),(11,1,1)] (fun row => row∈rows_21566) edges_21566
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,7,6,6,9,2,16,16] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_21566
    intro row hRow
    have hMember : row∈rows_21546 := cover_21546 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,7,6,6,9,2,16,16] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_21566
    intro row hRow
    have hMember : row∈rows_21565 := cover_21565 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21567 : List EndpointRow := (rows_21532.map (prependEndpoint 0)) ++ (rows_21535.map (prependEndpoint 0))

private theorem edges_21567 :
    prefixPortTransitions 6 [] 0 0 0 0 6=[(0,0,0),(0,0,1)] := by
  decide

private theorem cover_21567 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 0 0 0 6 rows_21567 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 0 0 0 6
    [(0,0,0),(0,0,1)] (fun row => row∈rows_21567) edges_21567
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_21567
    intro row hRow
    have hMember : row∈rows_21532 := cover_21532 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_21567
    intro row hRow
    have hMember : row∈rows_21535 := cover_21535 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21568 : List EndpointRow := []

private theorem edges_21568 :
    prefixPortTransitions 6 [] 0 0 0 1 7=[] := by
  decide

private theorem cover_21568 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 0 0 1 7 rows_21568 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 0 0 1 7
    [] (fun row => row∈rows_21568) edges_21568
  intro edge hEdge
  cases hEdge

private def rows_21569 : List EndpointRow := (rows_21567.map (prependEndpoint 3)) ++ (rows_21568.map (prependEndpoint 3))

private theorem edges_21569 :
    prefixPortTransitions 7 [] 0 0 0 0 1=[(3,0,0),(3,0,1)] := by
  decide

private theorem cover_21569 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 0 0 0 0 1 rows_21569 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 0 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈rows_21569) edges_21569
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_21569
    intro row hRow
    have hMember : row∈rows_21567 := cover_21567 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_21569
    intro row hRow
    have hMember : row∈rows_21568 := cover_21568 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21570 : List EndpointRow := (rows_21519.map (prependEndpoint 10)) ++ (rows_21526.map (prependEndpoint 10))

private theorem edges_21570 :
    prefixPortTransitions 6 [] 0 1 1 0 5=[(10,0,0),(10,0,1)] := by
  decide

private theorem cover_21570 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 1 1 0 5 rows_21570 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 1 1 0 5
    [(10,0,0),(10,0,1)] (fun row => row∈rows_21570) edges_21570
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_21570
    intro row hRow
    have hMember : row∈rows_21519 := cover_21519 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_21570
    intro row hRow
    have hMember : row∈rows_21526 := cover_21526 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21571 : List EndpointRow := (rows_21552.map (prependEndpoint 17)) ++ (rows_21555.map (prependEndpoint 17))

private theorem edges_21571 :
    prefixPortTransitions 6 [] 1 1 1 1 0=[(17,0,0),(17,0,1)] := by
  decide

private theorem cover_21571 :
    PlainNodeCoverage [6,9,2,16,16] [] 1 1 1 1 0 rows_21571 := by
  apply prefix_cons_cover_of_edges 6 [9,2,16,16] [] 1 1 1 1 0
    [(17,0,0),(17,0,1)] (fun row => row∈rows_21571) edges_21571
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_21571
    intro row hRow
    have hMember : row∈rows_21552 := cover_21552 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [9,2,16,16] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_21571
    intro row hRow
    have hMember : row∈rows_21555 := cover_21555 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21572 : List EndpointRow := (rows_21543.map (prependEndpoint 9)) ++ (rows_21571.map (prependEndpoint 14))

private theorem edges_21572 :
    prefixPortTransitions 6 [] 0 1 1 1 6=[(9,1,1),(14,1,1)] := by
  decide

private theorem cover_21572 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 0 1 1 1 6 rows_21572 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 0 1 1 1 6
    [(9,1,1),(14,1,1)] (fun row => row∈rows_21572) edges_21572
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 0 1 1 1 0 →
          prependEndpoint 9 row∈rows_21572
    intro row hRow
    have hMember : row∈rows_21543 := cover_21543 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 1 1 1 0 →
          prependEndpoint 14 row∈rows_21572
    intro row hRow
    have hMember : row∈rows_21571 := cover_21571 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21573 : List EndpointRow := (rows_21570.map (prependEndpoint 7)) ++ (rows_21572.map (prependEndpoint 7))

private theorem edges_21573 :
    prefixPortTransitions 7 [] 0 0 0 1 2=[(7,1,0),(7,1,1)] := by
  decide

private theorem cover_21573 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 0 0 0 1 2 rows_21573 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 0 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈rows_21573) edges_21573
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈rows_21573
    intro row hRow
    have hMember : row∈rows_21570 := cover_21570 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈rows_21573
    intro row hRow
    have hMember : row∈rows_21572 := cover_21572 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21574 : List EndpointRow := (rows_21569.map (prependEndpoint 0)) ++ (rows_21573.map (prependEndpoint 0))

private theorem edges_21574 :
    prefixPortTransitions 5 [] 1 1 0 0 3=[(0,0,0),(0,0,1)] := by
  decide

private theorem cover_21574 :
    PlainNodeCoverage [5,7,6,6,9,2,16,16] [] 1 1 0 0 3 rows_21574 := by
  apply prefix_cons_cover_of_edges 5 [7,6,6,9,2,16,16] [] 1 1 0 0 3
    [(0,0,0),(0,0,1)] (fun row => row∈rows_21574) edges_21574
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈rows_21574
    intro row hRow
    have hMember : row∈rows_21569 := cover_21569 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈rows_21574
    intro row hRow
    have hMember : row∈rows_21573 := cover_21573 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21575 : List EndpointRow := []

private theorem edges_21575 :
    prefixPortTransitions 6 [] 1 0 0 0 6=[] := by
  decide

private theorem cover_21575 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 0 0 0 6 rows_21575 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 0 0 0 6
    [] (fun row => row∈rows_21575) edges_21575
  intro edge hEdge
  cases hEdge

private def rows_21576 : List EndpointRow := []

private theorem edges_21576 :
    prefixPortTransitions 6 [] 1 0 0 1 7=[] := by
  decide

private theorem cover_21576 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 0 0 1 7 rows_21576 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 0 0 1 7
    [] (fun row => row∈rows_21576) edges_21576
  intro edge hEdge
  cases hEdge

private def rows_21577 : List EndpointRow := (rows_21575.map (prependEndpoint 13)) ++ (rows_21576.map (prependEndpoint 13))

private theorem edges_21577 :
    prefixPortTransitions 7 [] 0 1 1 0 0=[(13,0,0),(13,0,1)] := by
  decide

private theorem cover_21577 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 0 1 1 0 0 rows_21577 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 0 1 1 0 0
    [(13,0,0),(13,0,1)] (fun row => row∈rows_21577) edges_21577
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_21577
    intro row hRow
    have hMember : row∈rows_21575 := cover_21575 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_21577
    intro row hRow
    have hMember : row∈rows_21576 := cover_21576 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21578 : List EndpointRow := (rows_21549.map (prependEndpoint 9)) ++ (rows_21556.map (prependEndpoint 9))

private theorem edges_21578 :
    prefixPortTransitions 6 [] 1 1 1 0 5=[(9,1,0),(9,1,1)] := by
  decide

private theorem cover_21578 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 1 1 0 5 rows_21578 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 1 1 0 5
    [(9,1,0),(9,1,1)] (fun row => row∈rows_21578) edges_21578
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_21578
    intro row hRow
    have hMember : row∈rows_21549 := cover_21549 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_21578
    intro row hRow
    have hMember : row∈rows_21556 := cover_21556 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21579 : List EndpointRow := (rows_21562.map (prependEndpoint 14))

private theorem edges_21579 :
    prefixPortTransitions 6 [] 1 1 1 1 6=[(14,0,1)] := by
  decide

private theorem cover_21579 :
    PlainNodeCoverage [6,6,9,2,16,16] [] 1 1 1 1 6 rows_21579 := by
  apply prefix_cons_cover_of_edges 6 [6,9,2,16,16] [] 1 1 1 1 6
    [(14,0,1)] (fun row => row∈rows_21579) edges_21579
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,9,2,16,16] [] 1 1 0 1 0 →
          prependEndpoint 14 row∈rows_21579
    intro row hRow
    have hMember : row∈rows_21562 := cover_21562 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21580 : List EndpointRow := (rows_21578.map (prependEndpoint 17)) ++ (rows_21579.map (prependEndpoint 17))

private theorem edges_21580 :
    prefixPortTransitions 7 [] 0 1 1 1 1=[(17,1,0),(17,1,1)] := by
  decide

private theorem cover_21580 :
    PlainNodeCoverage [7,6,6,9,2,16,16] [] 0 1 1 1 1 rows_21580 := by
  apply prefix_cons_cover_of_edges 7 [6,6,9,2,16,16] [] 0 1 1 1 1
    [(17,1,0),(17,1,1)] (fun row => row∈rows_21580) edges_21580
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈rows_21580
    intro row hRow
    have hMember : row∈rows_21578 := cover_21578 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,6,9,2,16,16] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈rows_21580
    intro row hRow
    have hMember : row∈rows_21579 := cover_21579 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21581 : List EndpointRow := (rows_21577.map (prependEndpoint 4)) ++ (rows_21580.map (prependEndpoint 4))

private theorem edges_21581 :
    prefixPortTransitions 5 [] 1 1 0 1 4=[(4,1,0),(4,1,1)] := by
  decide

private theorem cover_21581 :
    PlainNodeCoverage [5,7,6,6,9,2,16,16] [] 1 1 0 1 4 rows_21581 := by
  apply prefix_cons_cover_of_edges 5 [7,6,6,9,2,16,16] [] 1 1 0 1 4
    [(4,1,0),(4,1,1)] (fun row => row∈rows_21581) edges_21581
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈rows_21581
    intro row hRow
    have hMember : row∈rows_21577 := cover_21577 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,6,6,9,2,16,16] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈rows_21581
    intro row hRow
    have hMember : row∈rows_21580 := cover_21580 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21582 : List EndpointRow := (rows_21574.map (prependEndpoint 16)) ++ (rows_21581.map (prependEndpoint 16))

private theorem edges_21582 :
    prefixPortTransitions 10 [] 1 0 1 1 7=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_21582 :
    PlainNodeCoverage [10,5,7,6,6,9,2,16,16] [] 1 0 1 1 7 rows_21582 := by
  apply prefix_cons_cover_of_edges 10 [5,7,6,6,9,2,16,16] [] 1 0 1 1 7
    [(16,0,0),(16,0,1)] (fun row => row∈rows_21582) edges_21582
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,7,6,6,9,2,16,16] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_21582
    intro row hRow
    have hMember : row∈rows_21574 := cover_21574 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,7,6,6,9,2,16,16] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_21582
    intro row hRow
    have hMember : row∈rows_21581 := cover_21581 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21583 : List EndpointRow := (rows_21566.map (prependEndpoint 12)) ++ (rows_21582.map (prependEndpoint 12))

private theorem edges_21583 :
    prefixPortTransitions 10 [] 1 0 1 0 4=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21583 :
    PlainNodeCoverage [10,10,5,7,6,6,9,2,16,16] [] 1 0 1 0 4 rows_21583 := by
  apply prefix_cons_cover_of_edges 10 [10,5,7,6,6,9,2,16,16] [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21583) edges_21583
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,5,7,6,6,9,2,16,16] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_21583
    intro row hRow
    have hMember : row∈rows_21566 := cover_21566 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,5,7,6,6,9,2,16,16] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_21583
    intro row hRow
    have hMember : row∈rows_21582 := cover_21582 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def query7187Rows : List EndpointRow := rows_21583

theorem query7187_plain_cover :
    PlainNodeCoverage query7187Target [] 1 0 1 0 4 query7187Rows :=
  cover_21583

theorem query7187_terminal_filter_exact :
    query7187Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=
      query7187Alternatives := by
  decide

theorem query7187_terminal_row_mem
    (row : EndpointRow)
    (hRow : row∈prefixPreimagesWithPorts query7187Target [] 1 0 1 0 4)
    (hCheck : terminal16ExactPrefixPossible row.1 4 row.2.1=true) :
    row∈query7187Alternatives := by
  have hFinite : row∈query7187Rows := query7187_plain_cover row hRow
  have hFiltered : row∈query7187Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [query7187_terminal_filter_exact] at hFiltered
  exact hFiltered

#print axioms cover_151
#print axioms cover_152
#print axioms cover_153
#print axioms cover_154
#print axioms edges_11389
#print axioms cover_11389
#print axioms edges_11390
#print axioms cover_11390
#print axioms edges_11396
#print axioms cover_11396
#print axioms edges_11397
#print axioms cover_11397
#print axioms edges_11404
#print axioms cover_11404
#print axioms edges_11405
#print axioms cover_11405
#print axioms edges_11411
#print axioms cover_11411
#print axioms edges_11412
#print axioms cover_11412
#print axioms edges_21220
#print axioms cover_21220
#print axioms edges_21228
#print axioms cover_21228
#print axioms edges_21229
#print axioms cover_21229
#print axioms edges_21238
#print axioms cover_21238
#print axioms edges_21513
#print axioms cover_21513
#print axioms edges_21514
#print axioms cover_21514
#print axioms edges_21515
#print axioms cover_21515
#print axioms edges_21516
#print axioms cover_21516
#print axioms edges_21517
#print axioms cover_21517
#print axioms edges_21518
#print axioms cover_21518
#print axioms edges_21519
#print axioms cover_21519
#print axioms edges_21520
#print axioms cover_21520
#print axioms edges_21521
#print axioms cover_21521
#print axioms edges_21522
#print axioms cover_21522
#print axioms edges_21523
#print axioms cover_21523
#print axioms edges_21524
#print axioms cover_21524
#print axioms edges_21525
#print axioms cover_21525
#print axioms edges_21526
#print axioms cover_21526
#print axioms edges_21527
#print axioms cover_21527
#print axioms edges_21528
#print axioms cover_21528
#print axioms edges_21529
#print axioms cover_21529
#print axioms edges_21530
#print axioms cover_21530
#print axioms edges_21531
#print axioms cover_21531
#print axioms edges_21532
#print axioms cover_21532
#print axioms edges_21533
#print axioms cover_21533
#print axioms edges_21534
#print axioms cover_21534
#print axioms edges_21535
#print axioms cover_21535
#print axioms edges_21536
#print axioms cover_21536
#print axioms edges_21537
#print axioms cover_21537
#print axioms edges_21538
#print axioms cover_21538
#print axioms edges_21539
#print axioms cover_21539
#print axioms edges_21540
#print axioms cover_21540
#print axioms edges_21541
#print axioms cover_21541
#print axioms edges_21542
#print axioms cover_21542
#print axioms edges_21543
#print axioms cover_21543
#print axioms edges_21544
#print axioms cover_21544
#print axioms edges_21545
#print axioms cover_21545
#print axioms edges_21546
#print axioms cover_21546
#print axioms edges_21547
#print axioms cover_21547
#print axioms edges_21548
#print axioms cover_21548
#print axioms edges_21549
#print axioms cover_21549
#print axioms edges_21550
#print axioms cover_21550
#print axioms edges_21551
#print axioms cover_21551
#print axioms edges_21552
#print axioms cover_21552
#print axioms edges_21553
#print axioms cover_21553
#print axioms edges_21554
#print axioms cover_21554
#print axioms edges_21555
#print axioms cover_21555
#print axioms edges_21556
#print axioms cover_21556
#print axioms edges_21557
#print axioms cover_21557
#print axioms edges_21558
#print axioms cover_21558
#print axioms edges_21559
#print axioms cover_21559
#print axioms edges_21560
#print axioms cover_21560
#print axioms edges_21561
#print axioms cover_21561
#print axioms edges_21562
#print axioms cover_21562
#print axioms edges_21563
#print axioms cover_21563
#print axioms edges_21564
#print axioms cover_21564
#print axioms edges_21565
#print axioms cover_21565
#print axioms edges_21566
#print axioms cover_21566
#print axioms edges_21567
#print axioms cover_21567
#print axioms edges_21568
#print axioms cover_21568
#print axioms edges_21569
#print axioms cover_21569
#print axioms edges_21570
#print axioms cover_21570
#print axioms edges_21571
#print axioms cover_21571
#print axioms edges_21572
#print axioms cover_21572
#print axioms edges_21573
#print axioms cover_21573
#print axioms edges_21574
#print axioms cover_21574
#print axioms edges_21575
#print axioms cover_21575
#print axioms edges_21576
#print axioms cover_21576
#print axioms edges_21577
#print axioms cover_21577
#print axioms edges_21578
#print axioms cover_21578
#print axioms edges_21579
#print axioms cover_21579
#print axioms edges_21580
#print axioms cover_21580
#print axioms edges_21581
#print axioms cover_21581
#print axioms edges_21582
#print axioms cover_21582
#print axioms edges_21583
#print axioms cover_21583
#print axioms query7187_plain_cover
#print axioms query7187_terminal_filter_exact
#print axioms query7187_terminal_row_mem

end PhaseOneThreeSaved7187PrefixCover
end UniformCapLeftTailDynamics
