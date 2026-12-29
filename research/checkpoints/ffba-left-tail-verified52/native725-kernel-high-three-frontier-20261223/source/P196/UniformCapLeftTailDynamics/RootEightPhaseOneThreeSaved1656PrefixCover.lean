import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q1 query1656 coverage from recorded child identifiers.
The two terminal alternatives are retained in their original order.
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
namespace PhaseOneThreeSaved1656PrefixCover

def query1656Target : List Nat := [12,17,14,7,10,12,3,16,11,4]
def query1656Alternatives : List EndpointRow :=
  [([13,18,16,15,8,6,9,13,6,9],1,0),([13,18,16,15,8,6,9,13,6,14],1,0)]

private def rows_8 : List EndpointRow := [([],0,0)]

private theorem cover_8 :
    PlainNodeCoverage [] [] 0 1 0 0 9 rows_8 :=
  plain_node_nil [] 0 1 0 0 9 rows_8 List.mem_cons_self

private def rows_9 : List EndpointRow := [([],0,0)]

private theorem cover_9 :
    PlainNodeCoverage [] [] 1 1 0 0 9 rows_9 :=
  plain_node_nil [] 1 1 0 0 9 rows_9 List.mem_cons_self

private def rows_10 : List EndpointRow := [([],1,0)]

private theorem cover_10 :
    PlainNodeCoverage [] [] 0 1 1 0 9 rows_10 :=
  plain_node_nil [] 0 1 1 0 9 rows_10 List.mem_cons_self

private def rows_11 : List EndpointRow := [([],1,0)]

private theorem cover_11 :
    PlainNodeCoverage [] [] 1 1 1 0 9 rows_11 :=
  plain_node_nil [] 1 1 1 0 9 rows_11 List.mem_cons_self

private def rows_14202 : List EndpointRow := (rows_8.map (prependEndpoint 4)) ++ (rows_9.map (prependEndpoint 9))

private theorem edges_14202 :
    prefixPortTransitions 4 [] 1 1 0 0 4=[(4,0,0),(9,0,0)] := by
  decide

private theorem cover_14202 :
    PlainNodeCoverage [4] [] 1 1 0 0 4 rows_14202 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 0 0 4
    [(4,0,0),(9,0,0)] (fun row => row∈rows_14202) edges_14202
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_14202
    intro row hRow
    have hMember : row∈rows_8 := cover_8 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_14202
    intro row hRow
    have hMember : row∈rows_9 := cover_9 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_14203 : List EndpointRow := []

private theorem edges_14203 :
    prefixPortTransitions 4 [] 1 1 0 1 5=[] := by
  decide

private theorem cover_14203 :
    PlainNodeCoverage [4] [] 1 1 0 1 5 rows_14203 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 0 1 5
    [] (fun row => row∈rows_14203) edges_14203
  intro edge hEdge
  cases hEdge

private def rows_14205 : List EndpointRow := (rows_9.map (prependEndpoint 14))

private theorem edges_14205 :
    prefixPortTransitions 4 [] 1 1 1 0 4=[(14,0,0)] := by
  decide

private theorem cover_14205 :
    PlainNodeCoverage [4] [] 1 1 1 0 4 rows_14205 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 1 0 4
    [(14,0,0)] (fun row => row∈rows_14205) edges_14205
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_14205
    intro row hRow
    have hMember : row∈rows_9 := cover_9 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_14206 : List EndpointRow := []

private theorem edges_14206 :
    prefixPortTransitions 4 [] 1 1 1 1 5=[] := by
  decide

private theorem cover_14206 :
    PlainNodeCoverage [4] [] 1 1 1 1 5 rows_14206 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 1 1 1 5
    [] (fun row => row∈rows_14206) edges_14206
  intro edge hEdge
  cases hEdge

private def rows_14209 : List EndpointRow := (rows_10.map (prependEndpoint 9)) ++ (rows_11.map (prependEndpoint 14))

private theorem edges_14209 :
    prefixPortTransitions 4 [] 0 1 1 0 4=[(9,1,0),(14,1,0)] := by
  decide

private theorem cover_14209 :
    PlainNodeCoverage [4] [] 0 1 1 0 4 rows_14209 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 1 0 4
    [(9,1,0),(14,1,0)] (fun row => row∈rows_14209) edges_14209
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_14209
    intro row hRow
    have hMember : row∈rows_10 := cover_10 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_14209
    intro row hRow
    have hMember : row∈rows_11 := cover_11 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_14210 : List EndpointRow := []

private theorem edges_14210 :
    prefixPortTransitions 4 [] 0 1 1 1 5=[] := by
  decide

private theorem cover_14210 :
    PlainNodeCoverage [4] [] 0 1 1 1 5 rows_14210 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 1 1 5
    [] (fun row => row∈rows_14210) edges_14210
  intro edge hEdge
  cases hEdge

private def rows_14225 : List EndpointRow := (rows_10.map (prependEndpoint 4))

private theorem edges_14225 :
    prefixPortTransitions 4 [] 0 1 0 0 4=[(4,1,0)] := by
  decide

private theorem cover_14225 :
    PlainNodeCoverage [4] [] 0 1 0 0 4 rows_14225 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 0 0 4
    [(4,1,0)] (fun row => row∈rows_14225) edges_14225
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_14225
    intro row hRow
    have hMember : row∈rows_10 := cover_10 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_14226 : List EndpointRow := []

private theorem edges_14226 :
    prefixPortTransitions 4 [] 0 1 0 1 5=[] := by
  decide

private theorem cover_14226 :
    PlainNodeCoverage [4] [] 0 1 0 1 5 rows_14226 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 1 0 1 5
    [] (fun row => row∈rows_14226) edges_14226
  intro edge hEdge
  cases hEdge

private def rows_17496 : List EndpointRow := []

private theorem edges_17496 :
    prefixPortTransitions 4 [] 0 0 0 0 5=[] := by
  decide

private theorem cover_17496 :
    PlainNodeCoverage [4] [] 0 0 0 0 5 rows_17496 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 0 5
    [] (fun row => row∈rows_17496) edges_17496
  intro edge hEdge
  cases hEdge

private def rows_17497 : List EndpointRow := []

private theorem edges_17497 :
    prefixPortTransitions 4 [] 0 0 0 1 6=[] := by
  decide

private theorem cover_17497 :
    PlainNodeCoverage [4] [] 0 0 0 1 6 rows_17497 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 0 1 6
    [] (fun row => row∈rows_17497) edges_17497
  intro edge hEdge
  cases hEdge

private def rows_17501 : List EndpointRow := []

private theorem edges_17501 :
    prefixPortTransitions 4 [] 1 0 0 0 5=[] := by
  decide

private theorem cover_17501 :
    PlainNodeCoverage [4] [] 1 0 0 0 5 rows_17501 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 0 5
    [] (fun row => row∈rows_17501) edges_17501
  intro edge hEdge
  cases hEdge

private def rows_17502 : List EndpointRow := []

private theorem edges_17502 :
    prefixPortTransitions 4 [] 1 0 0 1 6=[] := by
  decide

private theorem cover_17502 :
    PlainNodeCoverage [4] [] 1 0 0 1 6 rows_17502 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 0 1 6
    [] (fun row => row∈rows_17502) edges_17502
  intro edge hEdge
  cases hEdge

private def rows_17507 : List EndpointRow := []

private theorem edges_17507 :
    prefixPortTransitions 4 [] 0 0 1 0 5=[] := by
  decide

private theorem cover_17507 :
    PlainNodeCoverage [4] [] 0 0 1 0 5 rows_17507 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 1 0 5
    [] (fun row => row∈rows_17507) edges_17507
  intro edge hEdge
  cases hEdge

private def rows_17508 : List EndpointRow := []

private theorem edges_17508 :
    prefixPortTransitions 4 [] 0 0 1 1 6=[] := by
  decide

private theorem cover_17508 :
    PlainNodeCoverage [4] [] 0 0 1 1 6 rows_17508 := by
  apply prefix_cons_cover_of_edges 4 [] [] 0 0 1 1 6
    [] (fun row => row∈rows_17508) edges_17508
  intro edge hEdge
  cases hEdge

private def rows_17512 : List EndpointRow := []

private theorem edges_17512 :
    prefixPortTransitions 4 [] 1 0 1 0 5=[] := by
  decide

private theorem cover_17512 :
    PlainNodeCoverage [4] [] 1 0 1 0 5 rows_17512 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 0 5
    [] (fun row => row∈rows_17512) edges_17512
  intro edge hEdge
  cases hEdge

private def rows_17513 : List EndpointRow := []

private theorem edges_17513 :
    prefixPortTransitions 4 [] 1 0 1 1 6=[] := by
  decide

private theorem cover_17513 :
    PlainNodeCoverage [4] [] 1 0 1 1 6 rows_17513 := by
  apply prefix_cons_cover_of_edges 4 [] [] 1 0 1 1 6
    [] (fun row => row∈rows_17513) edges_17513
  intro edge hEdge
  cases hEdge

private def rows_28051 : List EndpointRow := (rows_17501.map (prependEndpoint 12)) ++ (rows_17502.map (prependEndpoint 12))

private theorem edges_28051 :
    prefixPortTransitions 11 [] 1 0 1 0 6=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_28051 :
    PlainNodeCoverage [11,4] [] 1 0 1 0 6 rows_28051 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 1 0 1 0 6
    [(12,0,0),(12,0,1)] (fun row => row∈rows_28051) edges_28051
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_28051
    intro row hRow
    have hMember : row∈rows_17501 := cover_17501 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_28051
    intro row hRow
    have hMember : row∈rows_17502 := cover_17502 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28052 : List EndpointRow := (rows_14205.map (prependEndpoint 16)) ++ (rows_14206.map (prependEndpoint 16))

private theorem edges_28052 :
    prefixPortTransitions 11 [] 1 0 1 1 7=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_28052 :
    PlainNodeCoverage [11,4] [] 1 0 1 1 7 rows_28052 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 1 0 1 1 7
    [(16,1,0),(16,1,1)] (fun row => row∈rows_28052) edges_28052
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_28052
    intro row hRow
    have hMember : row∈rows_14205 := cover_14205 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_28052
    intro row hRow
    have hMember : row∈rows_14206 := cover_14206 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28058 : List EndpointRow := (rows_17512.map (prependEndpoint 12)) ++ (rows_17513.map (prependEndpoint 12))

private theorem edges_28058 :
    prefixPortTransitions 11 [] 0 0 1 0 6=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_28058 :
    PlainNodeCoverage [11,4] [] 0 0 1 0 6 rows_28058 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun row => row∈rows_28058) edges_28058
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_28058
    intro row hRow
    have hMember : row∈rows_17512 := cover_17512 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_28058
    intro row hRow
    have hMember : row∈rows_17513 := cover_17513 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28059 : List EndpointRow := (rows_14202.map (prependEndpoint 17)) ++ (rows_14203.map (prependEndpoint 17))

private theorem edges_28059 :
    prefixPortTransitions 11 [] 0 0 1 1 7=[(17,0,0),(17,0,1)] := by
  decide

private theorem cover_28059 :
    PlainNodeCoverage [11,4] [] 0 0 1 1 7 rows_28059 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun row => row∈rows_28059) edges_28059
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_28059
    intro row hRow
    have hMember : row∈rows_14202 := cover_14202 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_28059
    intro row hRow
    have hMember : row∈rows_14203 := cover_14203 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28066 : List EndpointRow := (rows_17496.map (prependEndpoint 2)) ++ (rows_17497.map (prependEndpoint 2))

private theorem edges_28066 :
    prefixPortTransitions 11 [] 1 0 0 0 6=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_28066 :
    PlainNodeCoverage [11,4] [] 1 0 0 0 6 rows_28066 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 1 0 0 0 6
    [(2,0,0),(2,0,1)] (fun row => row∈rows_28066) edges_28066
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_28066
    intro row hRow
    have hMember : row∈rows_17496 := cover_17496 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_28066
    intro row hRow
    have hMember : row∈rows_17497 := cover_17497 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28067 : List EndpointRow := (rows_14209.map (prependEndpoint 6)) ++ (rows_14210.map (prependEndpoint 6))

private theorem edges_28067 :
    prefixPortTransitions 11 [] 1 0 0 1 7=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_28067 :
    PlainNodeCoverage [11,4] [] 1 0 0 1 7 rows_28067 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 1 0 0 1 7
    [(6,1,0),(6,1,1)] (fun row => row∈rows_28067) edges_28067
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_28067
    intro row hRow
    have hMember : row∈rows_14209 := cover_14209 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_28067
    intro row hRow
    have hMember : row∈rows_14210 := cover_14210 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28073 : List EndpointRow := (rows_17507.map (prependEndpoint 2)) ++ (rows_17508.map (prependEndpoint 2))

private theorem edges_28073 :
    prefixPortTransitions 11 [] 0 0 0 0 6=[(2,1,0),(2,1,1)] := by
  decide

private theorem cover_28073 :
    PlainNodeCoverage [11,4] [] 0 0 0 0 6 rows_28073 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈rows_28073) edges_28073
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_28073
    intro row hRow
    have hMember : row∈rows_17507 := cover_17507 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_28073
    intro row hRow
    have hMember : row∈rows_17508 := cover_17508 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28074 : List EndpointRow := (rows_14225.map (prependEndpoint 7)) ++ (rows_14226.map (prependEndpoint 7))

private theorem edges_28074 :
    prefixPortTransitions 11 [] 0 0 0 1 7=[(7,0,0),(7,0,1)] := by
  decide

private theorem cover_28074 :
    PlainNodeCoverage [11,4] [] 0 0 0 1 7 rows_28074 := by
  apply prefix_cons_cover_of_edges 11 [4] [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈rows_28074) edges_28074
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_28074
    intro row hRow
    have hMember : row∈rows_14225 := cover_14225 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_28074
    intro row hRow
    have hMember : row∈rows_14226 := cover_14226 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28786 : List EndpointRow := []

private theorem edges_28786 :
    prefixPortTransitions 3 [] 0 0 0 0 4=[] := by
  decide

private theorem cover_28786 :
    PlainNodeCoverage [3,16,11,4] [] 0 0 0 0 4 rows_28786 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 0 0 0 4
    [] (fun row => row∈rows_28786) edges_28786
  intro edge hEdge
  cases hEdge

private def rows_28787 : List EndpointRow := []

private theorem edges_28787 :
    prefixPortTransitions 3 [] 0 0 0 1 5=[] := by
  decide

private theorem cover_28787 :
    PlainNodeCoverage [3,16,11,4] [] 0 0 0 1 5 rows_28787 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 0 0 1 5
    [] (fun row => row∈rows_28787) edges_28787
  intro edge hEdge
  cases hEdge

private def rows_28788 : List EndpointRow := (rows_28786.map (prependEndpoint 2)) ++ (rows_28787.map (prependEndpoint 2))

private theorem edges_28788 :
    prefixPortTransitions 12 [] 0 0 0 0 8=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_28788 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 0 0 0 8 rows_28788 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 0 0 0 8
    [(2,0,0),(2,0,1)] (fun row => row∈rows_28788) edges_28788
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_28788
    intro row hRow
    have hMember : row∈rows_28786 := cover_28786 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_28788
    intro row hRow
    have hMember : row∈rows_28787 := cover_28787 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28789 : List EndpointRow := (rows_28066.map (prependEndpoint 13)) ++ (rows_28067.map (prependEndpoint 13))

private theorem edges_28789 :
    prefixPortTransitions 16 [] 0 1 1 0 9=[(13,0,0),(13,0,1)] := by
  decide

private theorem cover_28789 :
    PlainNodeCoverage [16,11,4] [] 0 1 1 0 9 rows_28789 := by
  apply prefix_cons_cover_of_edges 16 [11,4] [] 0 1 1 0 9
    [(13,0,0),(13,0,1)] (fun row => row∈rows_28789) edges_28789
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈rows_28789
    intro row hRow
    have hMember : row∈rows_28066 := cover_28066 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈rows_28789
    intro row hRow
    have hMember : row∈rows_28067 := cover_28067 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28790 : List EndpointRow := (rows_28051.map (prependEndpoint 12)) ++ (rows_28052.map (prependEndpoint 12))

private theorem edges_28790 :
    prefixPortTransitions 16 [] 1 1 1 0 9=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_28790 :
    PlainNodeCoverage [16,11,4] [] 1 1 1 0 9 rows_28790 := by
  apply prefix_cons_cover_of_edges 16 [11,4] [] 1 1 1 0 9
    [(12,1,0),(12,1,1)] (fun row => row∈rows_28790) edges_28790
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_28790
    intro row hRow
    have hMember : row∈rows_28051 := cover_28051 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_28790
    intro row hRow
    have hMember : row∈rows_28052 := cover_28052 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28791 : List EndpointRow := (rows_28789.map (prependEndpoint 9)) ++ (rows_28790.map (prependEndpoint 14))

private theorem edges_28791 :
    prefixPortTransitions 3 [] 0 1 1 0 3=[(9,1,0),(14,1,0)] := by
  decide

private theorem cover_28791 :
    PlainNodeCoverage [3,16,11,4] [] 0 1 1 0 3 rows_28791 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 1 1 0 3
    [(9,1,0),(14,1,0)] (fun row => row∈rows_28791) edges_28791
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,11,4] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_28791
    intro row hRow
    have hMember : row∈rows_28789 := cover_28789 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,11,4] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_28791
    intro row hRow
    have hMember : row∈rows_28790 := cover_28790 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28792 : List EndpointRow := []

private theorem edges_28792 :
    prefixPortTransitions 3 [] 0 1 1 1 4=[] := by
  decide

private theorem cover_28792 :
    PlainNodeCoverage [3,16,11,4] [] 0 1 1 1 4 rows_28792 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 1 1 1 4
    [] (fun row => row∈rows_28792) edges_28792
  intro edge hEdge
  cases hEdge

private def rows_28793 : List EndpointRow := (rows_28791.map (prependEndpoint 6)) ++ (rows_28792.map (prependEndpoint 6))

private theorem edges_28793 :
    prefixPortTransitions 12 [] 0 0 0 1 9=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_28793 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 0 0 1 9 rows_28793 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 0 0 1 9
    [(6,1,0),(6,1,1)] (fun row => row∈rows_28793) edges_28793
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_28793
    intro row hRow
    have hMember : row∈rows_28791 := cover_28791 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_28793
    intro row hRow
    have hMember : row∈rows_28792 := cover_28792 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28794 : List EndpointRow := (rows_28788.map (prependEndpoint 4)) ++ (rows_28793.map (prependEndpoint 4))

private theorem edges_28794 :
    prefixPortTransitions 10 [] 0 0 0 0 2=[(4,0,0),(4,0,1)] := by
  decide

private theorem cover_28794 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 0 0 0 2 rows_28794 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 0 0 0 2
    [(4,0,0),(4,0,1)] (fun row => row∈rows_28794) edges_28794
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_28794
    intro row hRow
    have hMember : row∈rows_28788 := cover_28788 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_28794
    intro row hRow
    have hMember : row∈rows_28793 := cover_28793 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28795 : List EndpointRow := []

private theorem edges_28795 :
    prefixPortTransitions 3 [] 1 0 0 0 4=[] := by
  decide

private theorem cover_28795 :
    PlainNodeCoverage [3,16,11,4] [] 1 0 0 0 4 rows_28795 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 0 0 0 4
    [] (fun row => row∈rows_28795) edges_28795
  intro edge hEdge
  cases hEdge

private def rows_28796 : List EndpointRow := []

private theorem edges_28796 :
    prefixPortTransitions 3 [] 1 0 0 1 5=[] := by
  decide

private theorem cover_28796 :
    PlainNodeCoverage [3,16,11,4] [] 1 0 0 1 5 rows_28796 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 0 0 1 5
    [] (fun row => row∈rows_28796) edges_28796
  intro edge hEdge
  cases hEdge

private def rows_28797 : List EndpointRow := (rows_28795.map (prependEndpoint 12)) ++ (rows_28796.map (prependEndpoint 12))

private theorem edges_28797 :
    prefixPortTransitions 12 [] 0 1 1 0 7=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_28797 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 1 1 0 7 rows_28797 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 1 1 0 7
    [(12,0,0),(12,0,1)] (fun row => row∈rows_28797) edges_28797
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_28797
    intro row hRow
    have hMember : row∈rows_28795 := cover_28795 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_28797
    intro row hRow
    have hMember : row∈rows_28796 := cover_28796 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28798 : List EndpointRow := (rows_28058.map (prependEndpoint 2)) ++ (rows_28059.map (prependEndpoint 2))

private theorem edges_28798 :
    prefixPortTransitions 16 [] 1 1 0 0 9=[(2,1,0),(2,1,1)] := by
  decide

private theorem cover_28798 :
    PlainNodeCoverage [16,11,4] [] 1 1 0 0 9 rows_28798 := by
  apply prefix_cons_cover_of_edges 16 [11,4] [] 1 1 0 0 9
    [(2,1,0),(2,1,1)] (fun row => row∈rows_28798) edges_28798
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈rows_28798
    intro row hRow
    have hMember : row∈rows_28058 := cover_28058 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈rows_28798
    intro row hRow
    have hMember : row∈rows_28059 := cover_28059 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28799 : List EndpointRow := (rows_28798.map (prependEndpoint 14))

private theorem edges_28799 :
    prefixPortTransitions 3 [] 1 1 1 0 3=[(14,0,0)] := by
  decide

private theorem cover_28799 :
    PlainNodeCoverage [3,16,11,4] [] 1 1 1 0 3 rows_28799 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 1 1 0 3
    [(14,0,0)] (fun row => row∈rows_28799) edges_28799
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,11,4] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_28799
    intro row hRow
    have hMember : row∈rows_28798 := cover_28798 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_28800 : List EndpointRow := []

private theorem edges_28800 :
    prefixPortTransitions 3 [] 1 1 1 1 4=[] := by
  decide

private theorem cover_28800 :
    PlainNodeCoverage [3,16,11,4] [] 1 1 1 1 4 rows_28800 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 1 1 1 4
    [] (fun row => row∈rows_28800) edges_28800
  intro edge hEdge
  cases hEdge

private def rows_28801 : List EndpointRow := (rows_28799.map (prependEndpoint 16)) ++ (rows_28800.map (prependEndpoint 16))

private theorem edges_28801 :
    prefixPortTransitions 12 [] 0 1 1 1 8=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_28801 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 1 1 1 8 rows_28801 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 1 1 1 8
    [(16,1,0),(16,1,1)] (fun row => row∈rows_28801) edges_28801
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_28801
    intro row hRow
    have hMember : row∈rows_28799 := cover_28799 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_28801
    intro row hRow
    have hMember : row∈rows_28800 := cover_28800 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28802 : List EndpointRow := (rows_28797.map (prependEndpoint 8)) ++ (rows_28801.map (prependEndpoint 8))

private theorem edges_28802 :
    prefixPortTransitions 10 [] 0 0 0 1 3=[(8,1,0),(8,1,1)] := by
  decide

private theorem cover_28802 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 0 0 1 3 rows_28802 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 0 0 1 3
    [(8,1,0),(8,1,1)] (fun row => row∈rows_28802) edges_28802
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_28802
    intro row hRow
    have hMember : row∈rows_28797 := cover_28797 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_28802
    intro row hRow
    have hMember : row∈rows_28801 := cover_28801 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28803 : List EndpointRow := (rows_28794.map (prependEndpoint 1)) ++ (rows_28802.map (prependEndpoint 1))

private theorem edges_28803 :
    prefixPortTransitions 7 [] 0 0 0 0 5=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_28803 :
    PlainNodeCoverage [7,10,12,3,16,11,4] [] 0 0 0 0 5 rows_28803 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,16,11,4] [] 0 0 0 0 5
    [(1,0,0),(1,0,1)] (fun row => row∈rows_28803) edges_28803
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 0 0 0 2 →
          prependEndpoint 1 row∈rows_28803
    intro row hRow
    have hMember : row∈rows_28794 := cover_28794 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 0 0 1 3 →
          prependEndpoint 1 row∈rows_28803
    intro row hRow
    have hMember : row∈rows_28802 := cover_28802 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28804 : List EndpointRow := []

private theorem edges_28804 :
    prefixPortTransitions 3 [] 0 0 1 0 4=[] := by
  decide

private theorem cover_28804 :
    PlainNodeCoverage [3,16,11,4] [] 0 0 1 0 4 rows_28804 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 0 1 0 4
    [] (fun row => row∈rows_28804) edges_28804
  intro edge hEdge
  cases hEdge

private def rows_28805 : List EndpointRow := []

private theorem edges_28805 :
    prefixPortTransitions 3 [] 0 0 1 1 5=[] := by
  decide

private theorem cover_28805 :
    PlainNodeCoverage [3,16,11,4] [] 0 0 1 1 5 rows_28805 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 0 1 1 5
    [] (fun row => row∈rows_28805) edges_28805
  intro edge hEdge
  cases hEdge

private def rows_28806 : List EndpointRow := (rows_28804.map (prependEndpoint 1)) ++ (rows_28805.map (prependEndpoint 1))

private theorem edges_28806 :
    prefixPortTransitions 12 [] 1 0 0 0 8=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_28806 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 0 0 0 8 rows_28806 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 0 0 0 8
    [(1,1,0),(1,1,1)] (fun row => row∈rows_28806) edges_28806
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_28806
    intro row hRow
    have hMember : row∈rows_28804 := cover_28804 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_28806
    intro row hRow
    have hMember : row∈rows_28805 := cover_28805 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28807 : List EndpointRow := (rows_28789.map (prependEndpoint 4))

private theorem edges_28807 :
    prefixPortTransitions 3 [] 0 1 0 0 3=[(4,1,0)] := by
  decide

private theorem cover_28807 :
    PlainNodeCoverage [3,16,11,4] [] 0 1 0 0 3 rows_28807 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 1 0 0 3
    [(4,1,0)] (fun row => row∈rows_28807) edges_28807
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,11,4] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_28807
    intro row hRow
    have hMember : row∈rows_28789 := cover_28789 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_28808 : List EndpointRow := []

private theorem edges_28808 :
    prefixPortTransitions 3 [] 0 1 0 1 4=[] := by
  decide

private theorem cover_28808 :
    PlainNodeCoverage [3,16,11,4] [] 0 1 0 1 4 rows_28808 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 0 1 0 1 4
    [] (fun row => row∈rows_28808) edges_28808
  intro edge hEdge
  cases hEdge

private def rows_28809 : List EndpointRow := (rows_28807.map (prependEndpoint 6)) ++ (rows_28808.map (prependEndpoint 6))

private theorem edges_28809 :
    prefixPortTransitions 12 [] 1 0 0 1 9=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_28809 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 0 0 1 9 rows_28809 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 0 0 1 9
    [(6,0,0),(6,0,1)] (fun row => row∈rows_28809) edges_28809
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_28809
    intro row hRow
    have hMember : row∈rows_28807 := cover_28807 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_28809
    intro row hRow
    have hMember : row∈rows_28808 := cover_28808 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28810 : List EndpointRow := (rows_28806.map (prependEndpoint 14)) ++ (rows_28809.map (prependEndpoint 14))

private theorem edges_28810 :
    prefixPortTransitions 10 [] 0 1 1 0 1=[(14,0,0),(14,0,1)] := by
  decide

private theorem cover_28810 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 1 1 0 1 rows_28810 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 1 1 0 1
    [(14,0,0),(14,0,1)] (fun row => row∈rows_28810) edges_28810
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_28810
    intro row hRow
    have hMember : row∈rows_28806 := cover_28806 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_28810
    intro row hRow
    have hMember : row∈rows_28809 := cover_28809 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28811 : List EndpointRow := []

private theorem edges_28811 :
    prefixPortTransitions 3 [] 1 0 1 0 4=[] := by
  decide

private theorem cover_28811 :
    PlainNodeCoverage [3,16,11,4] [] 1 0 1 0 4 rows_28811 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 0 1 0 4
    [] (fun row => row∈rows_28811) edges_28811
  intro edge hEdge
  cases hEdge

private def rows_28812 : List EndpointRow := []

private theorem edges_28812 :
    prefixPortTransitions 3 [] 1 0 1 1 5=[] := by
  decide

private theorem cover_28812 :
    PlainNodeCoverage [3,16,11,4] [] 1 0 1 1 5 rows_28812 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 0 1 1 5
    [] (fun row => row∈rows_28812) edges_28812
  intro edge hEdge
  cases hEdge

private def rows_28813 : List EndpointRow := (rows_28811.map (prependEndpoint 11)) ++ (rows_28812.map (prependEndpoint 11))

private theorem edges_28813 :
    prefixPortTransitions 12 [] 1 1 1 0 7=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_28813 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 1 1 0 7 rows_28813 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 1 1 0 7
    [(11,1,0),(11,1,1)] (fun row => row∈rows_28813) edges_28813
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_28813
    intro row hRow
    have hMember : row∈rows_28811 := cover_28811 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_28813
    intro row hRow
    have hMember : row∈rows_28812 := cover_28812 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28814 : List EndpointRow := (rows_28073.map (prependEndpoint 3)) ++ (rows_28074.map (prependEndpoint 3))

private theorem edges_28814 :
    prefixPortTransitions 16 [] 0 1 0 0 9=[(3,0,0),(3,0,1)] := by
  decide

private theorem cover_28814 :
    PlainNodeCoverage [16,11,4] [] 0 1 0 0 9 rows_28814 := by
  apply prefix_cons_cover_of_edges 16 [11,4] [] 0 1 0 0 9
    [(3,0,0),(3,0,1)] (fun row => row∈rows_28814) edges_28814
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈rows_28814
    intro row hRow
    have hMember : row∈rows_28073 := cover_28073 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11,4] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈rows_28814
    intro row hRow
    have hMember : row∈rows_28074 := cover_28074 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28815 : List EndpointRow := (rows_28814.map (prependEndpoint 4)) ++ (rows_28798.map (prependEndpoint 9))

private theorem edges_28815 :
    prefixPortTransitions 3 [] 1 1 0 0 3=[(4,0,0),(9,0,0)] := by
  decide

private theorem cover_28815 :
    PlainNodeCoverage [3,16,11,4] [] 1 1 0 0 3 rows_28815 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 1 0 0 3
    [(4,0,0),(9,0,0)] (fun row => row∈rows_28815) edges_28815
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,11,4] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_28815
    intro row hRow
    have hMember : row∈rows_28814 := cover_28814 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [16,11,4] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_28815
    intro row hRow
    have hMember : row∈rows_28798 := cover_28798 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28816 : List EndpointRow := []

private theorem edges_28816 :
    prefixPortTransitions 3 [] 1 1 0 1 4=[] := by
  decide

private theorem cover_28816 :
    PlainNodeCoverage [3,16,11,4] [] 1 1 0 1 4 rows_28816 := by
  apply prefix_cons_cover_of_edges 3 [16,11,4] [] 1 1 0 1 4
    [] (fun row => row∈rows_28816) edges_28816
  intro edge hEdge
  cases hEdge

private def rows_28817 : List EndpointRow := (rows_28815.map (prependEndpoint 16)) ++ (rows_28816.map (prependEndpoint 16))

private theorem edges_28817 :
    prefixPortTransitions 12 [] 1 1 1 1 8=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_28817 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 1 1 1 8 rows_28817 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 1 1 1 8
    [(16,0,0),(16,0,1)] (fun row => row∈rows_28817) edges_28817
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_28817
    intro row hRow
    have hMember : row∈rows_28815 := cover_28815 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_28817
    intro row hRow
    have hMember : row∈rows_28816 := cover_28816 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28818 : List EndpointRow := (rows_28813.map (prependEndpoint 18)) ++ (rows_28817.map (prependEndpoint 18))

private theorem edges_28818 :
    prefixPortTransitions 10 [] 0 1 1 1 2=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_28818 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 1 1 1 2 rows_28818 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 1 1 1 2
    [(18,1,0),(18,1,1)] (fun row => row∈rows_28818) edges_28818
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_28818
    intro row hRow
    have hMember : row∈rows_28813 := cover_28813 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_28818
    intro row hRow
    have hMember : row∈rows_28817 := cover_28817 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28819 : List EndpointRow := (rows_28810.map (prependEndpoint 5)) ++ (rows_28818.map (prependEndpoint 5))

private theorem edges_28819 :
    prefixPortTransitions 7 [] 0 0 0 1 6=[(5,1,0),(5,1,1)] := by
  decide

private theorem cover_28819 :
    PlainNodeCoverage [7,10,12,3,16,11,4] [] 0 0 0 1 6 rows_28819 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,16,11,4] [] 0 0 0 1 6
    [(5,1,0),(5,1,1)] (fun row => row∈rows_28819) edges_28819
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 1 1 0 1 →
          prependEndpoint 5 row∈rows_28819
    intro row hRow
    have hMember : row∈rows_28810 := cover_28810 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 1 1 1 2 →
          prependEndpoint 5 row∈rows_28819
    intro row hRow
    have hMember : row∈rows_28818 := cover_28818 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28820 : List EndpointRow := (rows_28803.map (prependEndpoint 2)) ++ (rows_28819.map (prependEndpoint 2))

private theorem edges_28820 :
    prefixPortTransitions 14 [] 1 0 0 0 9=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_28820 :
    PlainNodeCoverage [14,7,10,12,3,16,11,4] [] 1 0 0 0 9 rows_28820 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,16,11,4] [] 1 0 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_28820) edges_28820
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,16,11,4] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_28820
    intro row hRow
    have hMember : row∈rows_28803 := cover_28803 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,16,11,4] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_28820
    intro row hRow
    have hMember : row∈rows_28819 := cover_28819 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28821 : List EndpointRow := (rows_28820.map (prependEndpoint 14))

private theorem edges_28821 :
    prefixPortTransitions 17 [] 1 0 1 0 8=[(14,0,0)] := by
  decide

private theorem cover_28821 :
    PlainNodeCoverage [17,14,7,10,12,3,16,11,4] [] 1 0 1 0 8 rows_28821 := by
  apply prefix_cons_cover_of_edges 17 [14,7,10,12,3,16,11,4] [] 1 0 1 0 8
    [(14,0,0)] (fun row => row∈rows_28821) edges_28821
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,16,11,4] [] 1 0 0 0 9 →
          prependEndpoint 14 row∈rows_28821
    intro row hRow
    have hMember : row∈rows_28820 := cover_28820 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_28822 : List EndpointRow := (rows_28806.map (prependEndpoint 14)) ++ (rows_28809.map (prependEndpoint 14))

private theorem edges_28822 :
    prefixPortTransitions 10 [] 0 0 1 0 2=[(14,0,0),(14,0,1)] := by
  decide

private theorem cover_28822 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 0 1 0 2 rows_28822 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 0 1 0 2
    [(14,0,0),(14,0,1)] (fun row => row∈rows_28822) edges_28822
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_28822
    intro row hRow
    have hMember : row∈rows_28806 := cover_28806 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_28822
    intro row hRow
    have hMember : row∈rows_28809 := cover_28809 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28823 : List EndpointRow := (rows_28813.map (prependEndpoint 18)) ++ (rows_28817.map (prependEndpoint 18))

private theorem edges_28823 :
    prefixPortTransitions 10 [] 0 0 1 1 3=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_28823 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 0 1 1 3 rows_28823 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 0 1 1 3
    [(18,1,0),(18,1,1)] (fun row => row∈rows_28823) edges_28823
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_28823
    intro row hRow
    have hMember : row∈rows_28813 := cover_28813 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_28823
    intro row hRow
    have hMember : row∈rows_28817 := cover_28817 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28824 : List EndpointRow := (rows_28822.map (prependEndpoint 0)) ++ (rows_28823.map (prependEndpoint 0))

private theorem edges_28824 :
    prefixPortTransitions 7 [] 1 0 0 0 5=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_28824 :
    PlainNodeCoverage [7,10,12,3,16,11,4] [] 1 0 0 0 5 rows_28824 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,16,11,4] [] 1 0 0 0 5
    [(0,1,0),(0,1,1)] (fun row => row∈rows_28824) edges_28824
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 0 1 0 2 →
          prependEndpoint 0 row∈rows_28824
    intro row hRow
    have hMember : row∈rows_28822 := cover_28822 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 0 1 1 3 →
          prependEndpoint 0 row∈rows_28824
    intro row hRow
    have hMember : row∈rows_28823 := cover_28823 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28825 : List EndpointRow := (rows_28788.map (prependEndpoint 4)) ++ (rows_28793.map (prependEndpoint 4))

private theorem edges_28825 :
    prefixPortTransitions 10 [] 0 1 0 0 1=[(4,0,0),(4,0,1)] := by
  decide

private theorem cover_28825 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 1 0 0 1 rows_28825 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 1 0 0 1
    [(4,0,0),(4,0,1)] (fun row => row∈rows_28825) edges_28825
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_28825
    intro row hRow
    have hMember : row∈rows_28788 := cover_28788 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_28825
    intro row hRow
    have hMember : row∈rows_28793 := cover_28793 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28826 : List EndpointRow := (rows_28797.map (prependEndpoint 8)) ++ (rows_28801.map (prependEndpoint 8))

private theorem edges_28826 :
    prefixPortTransitions 10 [] 0 1 0 1 2=[(8,1,0),(8,1,1)] := by
  decide

private theorem cover_28826 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 0 1 0 1 2 rows_28826 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 0 1 0 1 2
    [(8,1,0),(8,1,1)] (fun row => row∈rows_28826) edges_28826
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_28826
    intro row hRow
    have hMember : row∈rows_28797 := cover_28797 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_28826
    intro row hRow
    have hMember : row∈rows_28801 := cover_28801 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28827 : List EndpointRow := (rows_28825.map (prependEndpoint 5)) ++ (rows_28826.map (prependEndpoint 5))

private theorem edges_28827 :
    prefixPortTransitions 7 [] 1 0 0 1 6=[(5,0,0),(5,0,1)] := by
  decide

private theorem cover_28827 :
    PlainNodeCoverage [7,10,12,3,16,11,4] [] 1 0 0 1 6 rows_28827 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,16,11,4] [] 1 0 0 1 6
    [(5,0,0),(5,0,1)] (fun row => row∈rows_28827) edges_28827
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 1 0 0 1 →
          prependEndpoint 5 row∈rows_28827
    intro row hRow
    have hMember : row∈rows_28825 := cover_28825 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 0 1 0 1 2 →
          prependEndpoint 5 row∈rows_28827
    intro row hRow
    have hMember : row∈rows_28826 := cover_28826 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28828 : List EndpointRow := (rows_28824.map (prependEndpoint 12)) ++ (rows_28827.map (prependEndpoint 12))

private theorem edges_28828 :
    prefixPortTransitions 14 [] 1 1 1 0 8=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_28828 :
    PlainNodeCoverage [14,7,10,12,3,16,11,4] [] 1 1 1 0 8 rows_28828 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,16,11,4] [] 1 1 1 0 8
    [(12,0,0),(12,0,1)] (fun row => row∈rows_28828) edges_28828
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,16,11,4] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_28828
    intro row hRow
    have hMember : row∈rows_28824 := cover_28824 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,16,11,4] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_28828
    intro row hRow
    have hMember : row∈rows_28827 := cover_28827 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28829 : List EndpointRow := (rows_28811.map (prependEndpoint 11)) ++ (rows_28812.map (prependEndpoint 11))

private theorem edges_28829 :
    prefixPortTransitions 12 [] 1 0 1 0 8=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_28829 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 0 1 0 8 rows_28829 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 0 1 0 8
    [(11,1,0),(11,1,1)] (fun row => row∈rows_28829) edges_28829
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_28829
    intro row hRow
    have hMember : row∈rows_28811 := cover_28811 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_28829
    intro row hRow
    have hMember : row∈rows_28812 := cover_28812 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28830 : List EndpointRow := (rows_28815.map (prependEndpoint 16)) ++ (rows_28816.map (prependEndpoint 16))

private theorem edges_28830 :
    prefixPortTransitions 12 [] 1 0 1 1 9=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_28830 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 0 1 1 9 rows_28830 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 0 1 1 9
    [(16,0,0),(16,0,1)] (fun row => row∈rows_28830) edges_28830
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_28830
    intro row hRow
    have hMember : row∈rows_28815 := cover_28815 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_28830
    intro row hRow
    have hMember : row∈rows_28816 := cover_28816 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28831 : List EndpointRow := (rows_28829.map (prependEndpoint 13)) ++ (rows_28830.map (prependEndpoint 13))

private theorem edges_28831 :
    prefixPortTransitions 10 [] 1 0 1 0 2=[(13,1,0),(13,1,1)] := by
  decide

private theorem cover_28831 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 1 0 1 0 2 rows_28831 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 1 0 1 0 2
    [(13,1,0),(13,1,1)] (fun row => row∈rows_28831) edges_28831
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_28831
    intro row hRow
    have hMember : row∈rows_28829 := cover_28829 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_28831
    intro row hRow
    have hMember : row∈rows_28830 := cover_28830 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28832 : List EndpointRow := (rows_28804.map (prependEndpoint 1)) ++ (rows_28805.map (prependEndpoint 1))

private theorem edges_28832 :
    prefixPortTransitions 12 [] 1 1 0 0 7=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_28832 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 1 0 0 7 rows_28832 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 1 0 0 7
    [(1,1,0),(1,1,1)] (fun row => row∈rows_28832) edges_28832
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_28832
    intro row hRow
    have hMember : row∈rows_28804 := cover_28804 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_28832
    intro row hRow
    have hMember : row∈rows_28805 := cover_28805 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28833 : List EndpointRow := (rows_28807.map (prependEndpoint 6)) ++ (rows_28808.map (prependEndpoint 6))

private theorem edges_28833 :
    prefixPortTransitions 12 [] 1 1 0 1 8=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_28833 :
    PlainNodeCoverage [12,3,16,11,4] [] 1 1 0 1 8 rows_28833 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 1 1 0 1 8
    [(6,0,0),(6,0,1)] (fun row => row∈rows_28833) edges_28833
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_28833
    intro row hRow
    have hMember : row∈rows_28807 := cover_28807 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_28833
    intro row hRow
    have hMember : row∈rows_28808 := cover_28808 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28834 : List EndpointRow := (rows_28832.map (prependEndpoint 18)) ++ (rows_28833.map (prependEndpoint 18))

private theorem edges_28834 :
    prefixPortTransitions 10 [] 1 0 1 1 3=[(18,0,0),(18,0,1)] := by
  decide

private theorem cover_28834 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 1 0 1 1 3 rows_28834 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 1 0 1 1 3
    [(18,0,0),(18,0,1)] (fun row => row∈rows_28834) edges_28834
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 1 0 0 7 →
          prependEndpoint 18 row∈rows_28834
    intro row hRow
    have hMember : row∈rows_28832 := cover_28832 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 1 1 0 1 8 →
          prependEndpoint 18 row∈rows_28834
    intro row hRow
    have hMember : row∈rows_28833 := cover_28833 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28835 : List EndpointRow := (rows_28831.map (prependEndpoint 10)) ++ (rows_28834.map (prependEndpoint 10))

private theorem edges_28835 :
    prefixPortTransitions 7 [] 1 1 1 0 4=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_28835 :
    PlainNodeCoverage [7,10,12,3,16,11,4] [] 1 1 1 0 4 rows_28835 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,16,11,4] [] 1 1 1 0 4
    [(10,1,0),(10,1,1)] (fun row => row∈rows_28835) edges_28835
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_28835
    intro row hRow
    have hMember : row∈rows_28831 := cover_28831 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_28835
    intro row hRow
    have hMember : row∈rows_28834 := cover_28834 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28836 : List EndpointRow := (rows_28795.map (prependEndpoint 12)) ++ (rows_28796.map (prependEndpoint 12))

private theorem edges_28836 :
    prefixPortTransitions 12 [] 0 0 1 0 8=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_28836 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 0 1 0 8 rows_28836 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 0 1 0 8
    [(12,0,0),(12,0,1)] (fun row => row∈rows_28836) edges_28836
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_28836
    intro row hRow
    have hMember : row∈rows_28795 := cover_28795 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_28836
    intro row hRow
    have hMember : row∈rows_28796 := cover_28796 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28837 : List EndpointRow := (rows_28799.map (prependEndpoint 16)) ++ (rows_28800.map (prependEndpoint 16))

private theorem edges_28837 :
    prefixPortTransitions 12 [] 0 0 1 1 9=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_28837 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 0 1 1 9 rows_28837 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 0 1 1 9
    [(16,1,0),(16,1,1)] (fun row => row∈rows_28837) edges_28837
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_28837
    intro row hRow
    have hMember : row∈rows_28799 := cover_28799 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_28837
    intro row hRow
    have hMember : row∈rows_28800 := cover_28800 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28838 : List EndpointRow := (rows_28836.map (prependEndpoint 3)) ++ (rows_28837.map (prependEndpoint 3))

private theorem edges_28838 :
    prefixPortTransitions 10 [] 1 1 0 0 1=[(3,1,0),(3,1,1)] := by
  decide

private theorem cover_28838 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 1 1 0 0 1 rows_28838 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 1 1 0 0 1
    [(3,1,0),(3,1,1)] (fun row => row∈rows_28838) edges_28838
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈rows_28838
    intro row hRow
    have hMember : row∈rows_28836 := cover_28836 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈rows_28838
    intro row hRow
    have hMember : row∈rows_28837 := cover_28837 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28839 : List EndpointRow := (rows_28786.map (prependEndpoint 2)) ++ (rows_28787.map (prependEndpoint 2))

private theorem edges_28839 :
    prefixPortTransitions 12 [] 0 1 0 0 7=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_28839 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 1 0 0 7 rows_28839 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 1 0 0 7
    [(2,0,0),(2,0,1)] (fun row => row∈rows_28839) edges_28839
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_28839
    intro row hRow
    have hMember : row∈rows_28786 := cover_28786 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_28839
    intro row hRow
    have hMember : row∈rows_28787 := cover_28787 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28840 : List EndpointRow := (rows_28791.map (prependEndpoint 6)) ++ (rows_28792.map (prependEndpoint 6))

private theorem edges_28840 :
    prefixPortTransitions 12 [] 0 1 0 1 8=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_28840 :
    PlainNodeCoverage [12,3,16,11,4] [] 0 1 0 1 8 rows_28840 := by
  apply prefix_cons_cover_of_edges 12 [3,16,11,4] [] 0 1 0 1 8
    [(6,1,0),(6,1,1)] (fun row => row∈rows_28840) edges_28840
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_28840
    intro row hRow
    have hMember : row∈rows_28791 := cover_28791 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,16,11,4] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_28840
    intro row hRow
    have hMember : row∈rows_28792 := cover_28792 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28841 : List EndpointRow := (rows_28839.map (prependEndpoint 8)) ++ (rows_28840.map (prependEndpoint 8))

private theorem edges_28841 :
    prefixPortTransitions 10 [] 1 1 0 1 2=[(8,0,0),(8,0,1)] := by
  decide

private theorem cover_28841 :
    PlainNodeCoverage [10,12,3,16,11,4] [] 1 1 0 1 2 rows_28841 := by
  apply prefix_cons_cover_of_edges 10 [12,3,16,11,4] [] 1 1 0 1 2
    [(8,0,0),(8,0,1)] (fun row => row∈rows_28841) edges_28841
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 1 0 0 7 →
          prependEndpoint 8 row∈rows_28841
    intro row hRow
    have hMember : row∈rows_28839 := cover_28839 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,16,11,4] [] 0 1 0 1 8 →
          prependEndpoint 8 row∈rows_28841
    intro row hRow
    have hMember : row∈rows_28840 := cover_28840 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28842 : List EndpointRow := (rows_28838.map (prependEndpoint 15)) ++ (rows_28841.map (prependEndpoint 15))

private theorem edges_28842 :
    prefixPortTransitions 7 [] 1 1 1 1 5=[(15,0,0),(15,0,1)] := by
  decide

private theorem cover_28842 :
    PlainNodeCoverage [7,10,12,3,16,11,4] [] 1 1 1 1 5 rows_28842 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,16,11,4] [] 1 1 1 1 5
    [(15,0,0),(15,0,1)] (fun row => row∈rows_28842) edges_28842
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈rows_28842
    intro row hRow
    have hMember : row∈rows_28838 := cover_28838 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,16,11,4] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈rows_28842
    intro row hRow
    have hMember : row∈rows_28841 := cover_28841 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28843 : List EndpointRow := (rows_28835.map (prependEndpoint 16)) ++ (rows_28842.map (prependEndpoint 16))

private theorem edges_28843 :
    prefixPortTransitions 14 [] 1 1 1 1 9=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_28843 :
    PlainNodeCoverage [14,7,10,12,3,16,11,4] [] 1 1 1 1 9 rows_28843 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,16,11,4] [] 1 1 1 1 9
    [(16,1,0),(16,1,1)] (fun row => row∈rows_28843) edges_28843
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,16,11,4] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_28843
    intro row hRow
    have hMember : row∈rows_28835 := cover_28835 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,16,11,4] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_28843
    intro row hRow
    have hMember : row∈rows_28842 := cover_28842 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28844 : List EndpointRow := (rows_28828.map (prependEndpoint 18)) ++ (rows_28843.map (prependEndpoint 18))

private theorem edges_28844 :
    prefixPortTransitions 17 [] 1 0 1 1 9=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_28844 :
    PlainNodeCoverage [17,14,7,10,12,3,16,11,4] [] 1 0 1 1 9 rows_28844 := by
  apply prefix_cons_cover_of_edges 17 [14,7,10,12,3,16,11,4] [] 1 0 1 1 9
    [(18,1,0),(18,1,1)] (fun row => row∈rows_28844) edges_28844
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,16,11,4] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_28844
    intro row hRow
    have hMember : row∈rows_28828 := cover_28828 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,16,11,4] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_28844
    intro row hRow
    have hMember : row∈rows_28843 := cover_28843 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_28845 : List EndpointRow := (rows_28821.map (prependEndpoint 13)) ++ (rows_28844.map (prependEndpoint 13))

private theorem edges_28845 :
    prefixPortTransitions 12 [] 1 0 1 0 4=[(13,1,0),(13,1,1)] := by
  decide

private theorem cover_28845 :
    PlainNodeCoverage [12,17,14,7,10,12,3,16,11,4] [] 1 0 1 0 4 rows_28845 := by
  apply prefix_cons_cover_of_edges 12 [17,14,7,10,12,3,16,11,4] [] 1 0 1 0 4
    [(13,1,0),(13,1,1)] (fun row => row∈rows_28845) edges_28845
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,14,7,10,12,3,16,11,4] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_28845
    intro row hRow
    have hMember : row∈rows_28821 := cover_28821 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,14,7,10,12,3,16,11,4] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_28845
    intro row hRow
    have hMember : row∈rows_28844 := cover_28844 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def query1656Rows : List EndpointRow := rows_28845

theorem query1656_plain_cover :
    PlainNodeCoverage query1656Target [] 1 0 1 0 4 query1656Rows :=
  cover_28845

theorem query1656_terminal_filter_exact :
    query1656Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=
      query1656Alternatives := by
  decide

theorem query1656_terminal_row_mem
    (row : EndpointRow)
    (hRow : row∈prefixPreimagesWithPorts query1656Target [] 1 0 1 0 4)
    (hCheck : terminal16ExactPrefixPossible row.1 4 row.2.1=true) :
    row∈query1656Alternatives := by
  have hFinite : row∈query1656Rows := query1656_plain_cover row hRow
  have hFiltered : row∈query1656Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [query1656_terminal_filter_exact] at hFiltered
  exact hFiltered

#print axioms cover_8
#print axioms cover_9
#print axioms cover_10
#print axioms cover_11
#print axioms edges_14202
#print axioms cover_14202
#print axioms edges_14203
#print axioms cover_14203
#print axioms edges_14205
#print axioms cover_14205
#print axioms edges_14206
#print axioms cover_14206
#print axioms edges_14209
#print axioms cover_14209
#print axioms edges_14210
#print axioms cover_14210
#print axioms edges_14225
#print axioms cover_14225
#print axioms edges_14226
#print axioms cover_14226
#print axioms edges_17496
#print axioms cover_17496
#print axioms edges_17497
#print axioms cover_17497
#print axioms edges_17501
#print axioms cover_17501
#print axioms edges_17502
#print axioms cover_17502
#print axioms edges_17507
#print axioms cover_17507
#print axioms edges_17508
#print axioms cover_17508
#print axioms edges_17512
#print axioms cover_17512
#print axioms edges_17513
#print axioms cover_17513
#print axioms edges_28051
#print axioms cover_28051
#print axioms edges_28052
#print axioms cover_28052
#print axioms edges_28058
#print axioms cover_28058
#print axioms edges_28059
#print axioms cover_28059
#print axioms edges_28066
#print axioms cover_28066
#print axioms edges_28067
#print axioms cover_28067
#print axioms edges_28073
#print axioms cover_28073
#print axioms edges_28074
#print axioms cover_28074
#print axioms edges_28786
#print axioms cover_28786
#print axioms edges_28787
#print axioms cover_28787
#print axioms edges_28788
#print axioms cover_28788
#print axioms edges_28789
#print axioms cover_28789
#print axioms edges_28790
#print axioms cover_28790
#print axioms edges_28791
#print axioms cover_28791
#print axioms edges_28792
#print axioms cover_28792
#print axioms edges_28793
#print axioms cover_28793
#print axioms edges_28794
#print axioms cover_28794
#print axioms edges_28795
#print axioms cover_28795
#print axioms edges_28796
#print axioms cover_28796
#print axioms edges_28797
#print axioms cover_28797
#print axioms edges_28798
#print axioms cover_28798
#print axioms edges_28799
#print axioms cover_28799
#print axioms edges_28800
#print axioms cover_28800
#print axioms edges_28801
#print axioms cover_28801
#print axioms edges_28802
#print axioms cover_28802
#print axioms edges_28803
#print axioms cover_28803
#print axioms edges_28804
#print axioms cover_28804
#print axioms edges_28805
#print axioms cover_28805
#print axioms edges_28806
#print axioms cover_28806
#print axioms edges_28807
#print axioms cover_28807
#print axioms edges_28808
#print axioms cover_28808
#print axioms edges_28809
#print axioms cover_28809
#print axioms edges_28810
#print axioms cover_28810
#print axioms edges_28811
#print axioms cover_28811
#print axioms edges_28812
#print axioms cover_28812
#print axioms edges_28813
#print axioms cover_28813
#print axioms edges_28814
#print axioms cover_28814
#print axioms edges_28815
#print axioms cover_28815
#print axioms edges_28816
#print axioms cover_28816
#print axioms edges_28817
#print axioms cover_28817
#print axioms edges_28818
#print axioms cover_28818
#print axioms edges_28819
#print axioms cover_28819
#print axioms edges_28820
#print axioms cover_28820
#print axioms edges_28821
#print axioms cover_28821
#print axioms edges_28822
#print axioms cover_28822
#print axioms edges_28823
#print axioms cover_28823
#print axioms edges_28824
#print axioms cover_28824
#print axioms edges_28825
#print axioms cover_28825
#print axioms edges_28826
#print axioms cover_28826
#print axioms edges_28827
#print axioms cover_28827
#print axioms edges_28828
#print axioms cover_28828
#print axioms edges_28829
#print axioms cover_28829
#print axioms edges_28830
#print axioms cover_28830
#print axioms edges_28831
#print axioms cover_28831
#print axioms edges_28832
#print axioms cover_28832
#print axioms edges_28833
#print axioms cover_28833
#print axioms edges_28834
#print axioms cover_28834
#print axioms edges_28835
#print axioms cover_28835
#print axioms edges_28836
#print axioms cover_28836
#print axioms edges_28837
#print axioms cover_28837
#print axioms edges_28838
#print axioms cover_28838
#print axioms edges_28839
#print axioms cover_28839
#print axioms edges_28840
#print axioms cover_28840
#print axioms edges_28841
#print axioms cover_28841
#print axioms edges_28842
#print axioms cover_28842
#print axioms edges_28843
#print axioms cover_28843
#print axioms edges_28844
#print axioms cover_28844
#print axioms edges_28845
#print axioms cover_28845
#print axioms query1656_plain_cover
#print axioms query1656_terminal_filter_exact
#print axioms query1656_terminal_row_mem

end PhaseOneThreeSaved1656PrefixCover
end UniformCapLeftTailDynamics
