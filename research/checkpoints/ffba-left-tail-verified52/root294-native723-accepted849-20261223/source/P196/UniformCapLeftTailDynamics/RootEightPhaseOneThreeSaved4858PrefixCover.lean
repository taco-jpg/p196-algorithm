import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete saved-node coverage for original Q1 query4858.
Every local equation contains one cell only. Child references and list order
are copied from the saved DAG. The terminal filter is applied only to the
resulting finite list. No preceding computational mask is a proof premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeSaved4858PrefixCover

def query4858Target : List Nat := [12,17,14,7,10,12,3,12,3,11]
def query4858One : EndpointRow := ([13,18,16,15,8,6,14,10,10,9],0,1)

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

private def rows_3936 : List EndpointRow := []

private theorem edges_3936 :
    prefixPortTransitions 11 [] 1 1 0 0 0=[] := by
  decide

private theorem cover_3936 :
    PlainNodeCoverage [11] [] 1 1 0 0 0 rows_3936 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 1 0 0 0
    [] (fun row => row∈rows_3936) edges_3936
  intro edge hEdge
  cases hEdge

private def rows_3937 : List EndpointRow := []

private theorem edges_3937 :
    prefixPortTransitions 11 [] 1 1 0 1 1=[] := by
  decide

private theorem cover_3937 :
    PlainNodeCoverage [11] [] 1 1 0 1 1 rows_3937 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 1 0 1 1
    [] (fun row => row∈rows_3937) edges_3937
  intro edge hEdge
  cases hEdge

private def rows_3939 : List EndpointRow := []

private theorem edges_3939 :
    prefixPortTransitions 11 [] 1 1 1 0 0=[] := by
  decide

private theorem cover_3939 :
    PlainNodeCoverage [11] [] 1 1 1 0 0 rows_3939 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 1 1 0 0
    [] (fun row => row∈rows_3939) edges_3939
  intro edge hEdge
  cases hEdge

private def rows_3940 : List EndpointRow := []

private theorem edges_3940 :
    prefixPortTransitions 11 [] 1 1 1 1 1=[] := by
  decide

private theorem cover_3940 :
    PlainNodeCoverage [11] [] 1 1 1 1 1 rows_3940 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 1 1 1 1
    [] (fun row => row∈rows_3940) edges_3940
  intro edge hEdge
  cases hEdge

private def rows_3943 : List EndpointRow := []

private theorem edges_3943 :
    prefixPortTransitions 11 [] 0 1 1 0 0=[] := by
  decide

private theorem cover_3943 :
    PlainNodeCoverage [11] [] 0 1 1 0 0 rows_3943 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 1 1 0 0
    [] (fun row => row∈rows_3943) edges_3943
  intro edge hEdge
  cases hEdge

private def rows_3944 : List EndpointRow := []

private theorem edges_3944 :
    prefixPortTransitions 11 [] 0 1 1 1 1=[] := by
  decide

private theorem cover_3944 :
    PlainNodeCoverage [11] [] 0 1 1 1 1 rows_3944 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 1 1 1 1
    [] (fun row => row∈rows_3944) edges_3944
  intro edge hEdge
  cases hEdge

private def rows_3959 : List EndpointRow := []

private theorem edges_3959 :
    prefixPortTransitions 11 [] 0 1 0 0 0=[] := by
  decide

private theorem cover_3959 :
    PlainNodeCoverage [11] [] 0 1 0 0 0 rows_3959 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 1 0 0 0
    [] (fun row => row∈rows_3959) edges_3959
  intro edge hEdge
  cases hEdge

private def rows_3960 : List EndpointRow := []

private theorem edges_3960 :
    prefixPortTransitions 11 [] 0 1 0 1 1=[] := by
  decide

private theorem cover_3960 :
    PlainNodeCoverage [11] [] 0 1 0 1 1 rows_3960 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 1 0 1 1
    [] (fun row => row∈rows_3960) edges_3960
  intro edge hEdge
  cases hEdge

private def rows_4309 : List EndpointRow := []

private theorem edges_4309 :
    prefixPortTransitions 11 [] 0 0 1 0 1=[] := by
  decide

private theorem cover_4309 :
    PlainNodeCoverage [11] [] 0 0 1 0 1 rows_4309 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 0 1 0 1
    [] (fun row => row∈rows_4309) edges_4309
  intro edge hEdge
  cases hEdge

private def rows_4310 : List EndpointRow := (rows_151.map (prependEndpoint 9)) ++ (rows_152.map (prependEndpoint 14))

private theorem edges_4310 :
    prefixPortTransitions 11 [] 0 0 1 1 2=[(9,1,1),(14,1,1)] := by
  decide

private theorem cover_4310 :
    PlainNodeCoverage [11] [] 0 0 1 1 2 rows_4310 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 0 1 1 2
    [(9,1,1),(14,1,1)] (fun row => row∈rows_4310) edges_4310
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 0 →
          prependEndpoint 9 row∈rows_4310
    intro row hRow
    have hMember : row∈rows_151 := cover_151 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 1 1 0 →
          prependEndpoint 14 row∈rows_4310
    intro row hRow
    have hMember : row∈rows_152 := cover_152 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4322 : List EndpointRow := []

private theorem edges_4322 :
    prefixPortTransitions 11 [] 1 0 0 0 1=[] := by
  decide

private theorem cover_4322 :
    PlainNodeCoverage [11] [] 1 0 0 0 1 rows_4322 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 0 0 0 1
    [] (fun row => row∈rows_4322) edges_4322
  intro edge hEdge
  cases hEdge

private def rows_4323 : List EndpointRow := (rows_154.map (prependEndpoint 4)) ++ (rows_153.map (prependEndpoint 9))

private theorem edges_4323 :
    prefixPortTransitions 11 [] 1 0 0 1 2=[(4,0,1),(9,0,1)] := by
  decide

private theorem cover_4323 :
    PlainNodeCoverage [11] [] 1 0 0 1 2 rows_4323 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun row => row∈rows_4323) edges_4323
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 1 0 →
          prependEndpoint 4 row∈rows_4323
    intro row hRow
    have hMember : row∈rows_154 := cover_154 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 9 row∈rows_4323
    intro row hRow
    have hMember : row∈rows_153 := cover_153 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_4546 : List EndpointRow := []

private theorem edges_4546 :
    prefixPortTransitions 11 [] 0 0 0 0 1=[] := by
  decide

private theorem cover_4546 :
    PlainNodeCoverage [11] [] 0 0 0 0 1 rows_4546 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 0 0 0 1
    [] (fun row => row∈rows_4546) edges_4546
  intro edge hEdge
  cases hEdge

private def rows_4547 : List EndpointRow := (rows_151.map (prependEndpoint 4))

private theorem edges_4547 :
    prefixPortTransitions 11 [] 0 0 0 1 2=[(4,1,1)] := by
  decide

private theorem cover_4547 :
    PlainNodeCoverage [11] [] 0 0 0 1 2 rows_4547 := by
  apply prefix_cons_cover_of_edges 11 [] [] 0 0 0 1 2
    [(4,1,1)] (fun row => row∈rows_4547) edges_4547
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 0 →
          prependEndpoint 4 row∈rows_4547
    intro row hRow
    have hMember : row∈rows_151 := cover_151 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_5828 : List EndpointRow := []

private theorem edges_5828 :
    prefixPortTransitions 11 [] 1 0 1 0 1=[] := by
  decide

private theorem cover_5828 :
    PlainNodeCoverage [11] [] 1 0 1 0 1 rows_5828 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 0 1 0 1
    [] (fun row => row∈rows_5828) edges_5828
  intro edge hEdge
  cases hEdge

private def rows_5829 : List EndpointRow := (rows_153.map (prependEndpoint 14))

private theorem edges_5829 :
    prefixPortTransitions 11 [] 1 0 1 1 2=[(14,0,1)] := by
  decide

private theorem cover_5829 :
    PlainNodeCoverage [11] [] 1 0 1 1 2 rows_5829 := by
  apply prefix_cons_cover_of_edges 11 [] [] 1 0 1 1 2
    [(14,0,1)] (fun row => row∈rows_5829) edges_5829
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 14 row∈rows_5829
    intro row hRow
    have hMember : row∈rows_153 := cover_153 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_7359 : List EndpointRow := []

private theorem edges_7359 :
    prefixPortTransitions 3 [] 0 0 0 0 4=[] := by
  decide

private theorem cover_7359 :
    PlainNodeCoverage [3,12,3,11] [] 0 0 0 0 4 rows_7359 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 0 0 0 4
    [] (fun row => row∈rows_7359) edges_7359
  intro edge hEdge
  cases hEdge

private def rows_7360 : List EndpointRow := []

private theorem edges_7360 :
    prefixPortTransitions 3 [] 0 0 0 1 5=[] := by
  decide

private theorem cover_7360 :
    PlainNodeCoverage [3,12,3,11] [] 0 0 0 1 5 rows_7360 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 0 0 1 5
    [] (fun row => row∈rows_7360) edges_7360
  intro edge hEdge
  cases hEdge

private def rows_7361 : List EndpointRow := (rows_7359.map (prependEndpoint 2)) ++ (rows_7360.map (prependEndpoint 2))

private theorem edges_7361 :
    prefixPortTransitions 12 [] 0 0 0 0 8=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_7361 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 0 0 0 8 rows_7361 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 0 0 0 8
    [(2,0,0),(2,0,1)] (fun row => row∈rows_7361) edges_7361
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_7361
    intro row hRow
    have hMember : row∈rows_7359 := cover_7359 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_7361
    intro row hRow
    have hMember : row∈rows_7360 := cover_7360 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7362 : List EndpointRow := (rows_4546.map (prependEndpoint 0)) ++ (rows_4547.map (prependEndpoint 0))

private theorem edges_7362 :
    prefixPortTransitions 3 [] 1 0 0 0 2=[(0,0,0),(0,0,1)] := by
  decide

private theorem cover_7362 :
    PlainNodeCoverage [3,11] [] 1 0 0 0 2 rows_7362 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 1 0 0 0 2
    [(0,0,0),(0,0,1)] (fun row => row∈rows_7362) edges_7362
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈rows_7362
    intro row hRow
    have hMember : row∈rows_4546 := cover_4546 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈rows_7362
    intro row hRow
    have hMember : row∈rows_4547 := cover_4547 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7363 : List EndpointRow := (rows_3943.map (prependEndpoint 4)) ++ (rows_3944.map (prependEndpoint 4))

private theorem edges_7363 :
    prefixPortTransitions 3 [] 1 0 0 1 3=[(4,1,0),(4,1,1)] := by
  decide

private theorem cover_7363 :
    PlainNodeCoverage [3,11] [] 1 0 0 1 3 rows_7363 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 1 0 0 1 3
    [(4,1,0),(4,1,1)] (fun row => row∈rows_7363) edges_7363
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈rows_7363
    intro row hRow
    have hMember : row∈rows_3943 := cover_3943 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈rows_7363
    intro row hRow
    have hMember : row∈rows_3944 := cover_3944 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7364 : List EndpointRow := (rows_7362.map (prependEndpoint 11)) ++ (rows_7363.map (prependEndpoint 11))

private theorem edges_7364 :
    prefixPortTransitions 12 [] 0 1 1 0 9=[(11,0,0),(11,0,1)] := by
  decide

private theorem cover_7364 :
    PlainNodeCoverage [12,3,11] [] 0 1 1 0 9 rows_7364 := by
  apply prefix_cons_cover_of_edges 12 [3,11] [] 0 1 1 0 9
    [(11,0,0),(11,0,1)] (fun row => row∈rows_7364) edges_7364
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 1 0 0 0 2 →
          prependEndpoint 11 row∈rows_7364
    intro row hRow
    have hMember : row∈rows_7362 := cover_7362 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 1 0 0 1 3 →
          prependEndpoint 11 row∈rows_7364
    intro row hRow
    have hMember : row∈rows_7363 := cover_7363 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7365 : List EndpointRow := (rows_4322.map (prependEndpoint 10)) ++ (rows_4323.map (prependEndpoint 10))

private theorem edges_7365 :
    prefixPortTransitions 3 [] 1 0 1 0 2=[(10,0,0),(10,0,1)] := by
  decide

private theorem cover_7365 :
    PlainNodeCoverage [3,11] [] 1 0 1 0 2 rows_7365 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 1 0 1 0 2
    [(10,0,0),(10,0,1)] (fun row => row∈rows_7365) edges_7365
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈rows_7365
    intro row hRow
    have hMember : row∈rows_4322 := cover_4322 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈rows_7365
    intro row hRow
    have hMember : row∈rows_4323 := cover_4323 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7366 : List EndpointRow := (rows_3939.map (prependEndpoint 14)) ++ (rows_3940.map (prependEndpoint 14))

private theorem edges_7366 :
    prefixPortTransitions 3 [] 1 0 1 1 3=[(14,1,0),(14,1,1)] := by
  decide

private theorem cover_7366 :
    PlainNodeCoverage [3,11] [] 1 0 1 1 3 rows_7366 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 1 0 1 1 3
    [(14,1,0),(14,1,1)] (fun row => row∈rows_7366) edges_7366
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈rows_7366
    intro row hRow
    have hMember : row∈rows_3939 := cover_3939 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈rows_7366
    intro row hRow
    have hMember : row∈rows_3940 := cover_3940 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7367 : List EndpointRow := (rows_7365.map (prependEndpoint 10)) ++ (rows_7366.map (prependEndpoint 10))

private theorem edges_7367 :
    prefixPortTransitions 12 [] 1 1 1 0 9=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_7367 :
    PlainNodeCoverage [12,3,11] [] 1 1 1 0 9 rows_7367 := by
  apply prefix_cons_cover_of_edges 12 [3,11] [] 1 1 1 0 9
    [(10,1,0),(10,1,1)] (fun row => row∈rows_7367) edges_7367
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_7367
    intro row hRow
    have hMember : row∈rows_7365 := cover_7365 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_7367
    intro row hRow
    have hMember : row∈rows_7366 := cover_7366 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7368 : List EndpointRow := (rows_7364.map (prependEndpoint 9)) ++ (rows_7367.map (prependEndpoint 14))

private theorem edges_7368 :
    prefixPortTransitions 3 [] 0 1 1 0 3=[(9,1,0),(14,1,0)] := by
  decide

private theorem cover_7368 :
    PlainNodeCoverage [3,12,3,11] [] 0 1 1 0 3 rows_7368 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 1 1 0 3
    [(9,1,0),(14,1,0)] (fun row => row∈rows_7368) edges_7368
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,11] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_7368
    intro row hRow
    have hMember : row∈rows_7364 := cover_7364 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,11] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_7368
    intro row hRow
    have hMember : row∈rows_7367 := cover_7367 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7369 : List EndpointRow := []

private theorem edges_7369 :
    prefixPortTransitions 3 [] 0 1 1 1 4=[] := by
  decide

private theorem cover_7369 :
    PlainNodeCoverage [3,12,3,11] [] 0 1 1 1 4 rows_7369 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 1 1 1 4
    [] (fun row => row∈rows_7369) edges_7369
  intro edge hEdge
  cases hEdge

private def rows_7370 : List EndpointRow := (rows_7368.map (prependEndpoint 6)) ++ (rows_7369.map (prependEndpoint 6))

private theorem edges_7370 :
    prefixPortTransitions 12 [] 0 0 0 1 9=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_7370 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 0 0 1 9 rows_7370 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 0 0 1 9
    [(6,1,0),(6,1,1)] (fun row => row∈rows_7370) edges_7370
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_7370
    intro row hRow
    have hMember : row∈rows_7368 := cover_7368 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_7370
    intro row hRow
    have hMember : row∈rows_7369 := cover_7369 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7371 : List EndpointRow := (rows_7361.map (prependEndpoint 4)) ++ (rows_7370.map (prependEndpoint 4))

private theorem edges_7371 :
    prefixPortTransitions 10 [] 0 0 0 0 2=[(4,0,0),(4,0,1)] := by
  decide

private theorem cover_7371 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 0 0 0 2 rows_7371 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 0 0 0 2
    [(4,0,0),(4,0,1)] (fun row => row∈rows_7371) edges_7371
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_7371
    intro row hRow
    have hMember : row∈rows_7361 := cover_7361 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_7371
    intro row hRow
    have hMember : row∈rows_7370 := cover_7370 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7372 : List EndpointRow := []

private theorem edges_7372 :
    prefixPortTransitions 3 [] 1 0 0 0 4=[] := by
  decide

private theorem cover_7372 :
    PlainNodeCoverage [3,12,3,11] [] 1 0 0 0 4 rows_7372 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 0 0 0 4
    [] (fun row => row∈rows_7372) edges_7372
  intro edge hEdge
  cases hEdge

private def rows_7373 : List EndpointRow := []

private theorem edges_7373 :
    prefixPortTransitions 3 [] 1 0 0 1 5=[] := by
  decide

private theorem cover_7373 :
    PlainNodeCoverage [3,12,3,11] [] 1 0 0 1 5 rows_7373 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 0 0 1 5
    [] (fun row => row∈rows_7373) edges_7373
  intro edge hEdge
  cases hEdge

private def rows_7374 : List EndpointRow := (rows_7372.map (prependEndpoint 12)) ++ (rows_7373.map (prependEndpoint 12))

private theorem edges_7374 :
    prefixPortTransitions 12 [] 0 1 1 0 7=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_7374 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 1 1 0 7 rows_7374 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 1 1 0 7
    [(12,0,0),(12,0,1)] (fun row => row∈rows_7374) edges_7374
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_7374
    intro row hRow
    have hMember : row∈rows_7372 := cover_7372 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_7374
    intro row hRow
    have hMember : row∈rows_7373 := cover_7373 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7375 : List EndpointRow := (rows_5828.map (prependEndpoint 10)) ++ (rows_5829.map (prependEndpoint 10))

private theorem edges_7375 :
    prefixPortTransitions 3 [] 0 0 1 0 2=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_7375 :
    PlainNodeCoverage [3,11] [] 0 0 1 0 2 rows_7375 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 0 0 1 0 2
    [(10,1,0),(10,1,1)] (fun row => row∈rows_7375) edges_7375
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 0 1 0 1 →
          prependEndpoint 10 row∈rows_7375
    intro row hRow
    have hMember : row∈rows_5828 := cover_5828 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 0 1 1 2 →
          prependEndpoint 10 row∈rows_7375
    intro row hRow
    have hMember : row∈rows_5829 := cover_5829 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7376 : List EndpointRow := (rows_3936.map (prependEndpoint 15)) ++ (rows_3937.map (prependEndpoint 15))

private theorem edges_7376 :
    prefixPortTransitions 3 [] 0 0 1 1 3=[(15,0,0),(15,0,1)] := by
  decide

private theorem cover_7376 :
    PlainNodeCoverage [3,11] [] 0 0 1 1 3 rows_7376 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 0 0 1 1 3
    [(15,0,0),(15,0,1)] (fun row => row∈rows_7376) edges_7376
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 1 0 0 0 →
          prependEndpoint 15 row∈rows_7376
    intro row hRow
    have hMember : row∈rows_3936 := cover_3936 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 1 1 0 1 1 →
          prependEndpoint 15 row∈rows_7376
    intro row hRow
    have hMember : row∈rows_3937 := cover_3937 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7377 : List EndpointRow := (rows_7375.map (prependEndpoint 0)) ++ (rows_7376.map (prependEndpoint 0))

private theorem edges_7377 :
    prefixPortTransitions 12 [] 1 1 0 0 9=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_7377 :
    PlainNodeCoverage [12,3,11] [] 1 1 0 0 9 rows_7377 := by
  apply prefix_cons_cover_of_edges 12 [3,11] [] 1 1 0 0 9
    [(0,1,0),(0,1,1)] (fun row => row∈rows_7377) edges_7377
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 0 0 1 0 2 →
          prependEndpoint 0 row∈rows_7377
    intro row hRow
    have hMember : row∈rows_7375 := cover_7375 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 0 0 1 1 3 →
          prependEndpoint 0 row∈rows_7377
    intro row hRow
    have hMember : row∈rows_7376 := cover_7376 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7378 : List EndpointRow := (rows_7377.map (prependEndpoint 14))

private theorem edges_7378 :
    prefixPortTransitions 3 [] 1 1 1 0 3=[(14,0,0)] := by
  decide

private theorem cover_7378 :
    PlainNodeCoverage [3,12,3,11] [] 1 1 1 0 3 rows_7378 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 1 1 0 3
    [(14,0,0)] (fun row => row∈rows_7378) edges_7378
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,11] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_7378
    intro row hRow
    have hMember : row∈rows_7377 := cover_7377 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_7379 : List EndpointRow := []

private theorem edges_7379 :
    prefixPortTransitions 3 [] 1 1 1 1 4=[] := by
  decide

private theorem cover_7379 :
    PlainNodeCoverage [3,12,3,11] [] 1 1 1 1 4 rows_7379 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 1 1 1 4
    [] (fun row => row∈rows_7379) edges_7379
  intro edge hEdge
  cases hEdge

private def rows_7380 : List EndpointRow := (rows_7378.map (prependEndpoint 16)) ++ (rows_7379.map (prependEndpoint 16))

private theorem edges_7380 :
    prefixPortTransitions 12 [] 0 1 1 1 8=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_7380 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 1 1 1 8 rows_7380 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 1 1 1 8
    [(16,1,0),(16,1,1)] (fun row => row∈rows_7380) edges_7380
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_7380
    intro row hRow
    have hMember : row∈rows_7378 := cover_7378 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_7380
    intro row hRow
    have hMember : row∈rows_7379 := cover_7379 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7381 : List EndpointRow := (rows_7374.map (prependEndpoint 8)) ++ (rows_7380.map (prependEndpoint 8))

private theorem edges_7381 :
    prefixPortTransitions 10 [] 0 0 0 1 3=[(8,1,0),(8,1,1)] := by
  decide

private theorem cover_7381 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 0 0 1 3 rows_7381 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 0 0 1 3
    [(8,1,0),(8,1,1)] (fun row => row∈rows_7381) edges_7381
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_7381
    intro row hRow
    have hMember : row∈rows_7374 := cover_7374 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_7381
    intro row hRow
    have hMember : row∈rows_7380 := cover_7380 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7382 : List EndpointRow := (rows_7371.map (prependEndpoint 1)) ++ (rows_7381.map (prependEndpoint 1))

private theorem edges_7382 :
    prefixPortTransitions 7 [] 0 0 0 0 5=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_7382 :
    PlainNodeCoverage [7,10,12,3,12,3,11] [] 0 0 0 0 5 rows_7382 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,12,3,11] [] 0 0 0 0 5
    [(1,0,0),(1,0,1)] (fun row => row∈rows_7382) edges_7382
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 0 0 0 2 →
          prependEndpoint 1 row∈rows_7382
    intro row hRow
    have hMember : row∈rows_7371 := cover_7371 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 0 0 1 3 →
          prependEndpoint 1 row∈rows_7382
    intro row hRow
    have hMember : row∈rows_7381 := cover_7381 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7383 : List EndpointRow := []

private theorem edges_7383 :
    prefixPortTransitions 3 [] 0 0 1 0 4=[] := by
  decide

private theorem cover_7383 :
    PlainNodeCoverage [3,12,3,11] [] 0 0 1 0 4 rows_7383 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 0 1 0 4
    [] (fun row => row∈rows_7383) edges_7383
  intro edge hEdge
  cases hEdge

private def rows_7384 : List EndpointRow := []

private theorem edges_7384 :
    prefixPortTransitions 3 [] 0 0 1 1 5=[] := by
  decide

private theorem cover_7384 :
    PlainNodeCoverage [3,12,3,11] [] 0 0 1 1 5 rows_7384 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 0 1 1 5
    [] (fun row => row∈rows_7384) edges_7384
  intro edge hEdge
  cases hEdge

private def rows_7385 : List EndpointRow := (rows_7383.map (prependEndpoint 1)) ++ (rows_7384.map (prependEndpoint 1))

private theorem edges_7385 :
    prefixPortTransitions 12 [] 1 0 0 0 8=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_7385 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 0 0 0 8 rows_7385 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 0 0 0 8
    [(1,1,0),(1,1,1)] (fun row => row∈rows_7385) edges_7385
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_7385
    intro row hRow
    have hMember : row∈rows_7383 := cover_7383 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_7385
    intro row hRow
    have hMember : row∈rows_7384 := cover_7384 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7386 : List EndpointRow := (rows_7364.map (prependEndpoint 4))

private theorem edges_7386 :
    prefixPortTransitions 3 [] 0 1 0 0 3=[(4,1,0)] := by
  decide

private theorem cover_7386 :
    PlainNodeCoverage [3,12,3,11] [] 0 1 0 0 3 rows_7386 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 1 0 0 3
    [(4,1,0)] (fun row => row∈rows_7386) edges_7386
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,11] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_7386
    intro row hRow
    have hMember : row∈rows_7364 := cover_7364 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_7387 : List EndpointRow := []

private theorem edges_7387 :
    prefixPortTransitions 3 [] 0 1 0 1 4=[] := by
  decide

private theorem cover_7387 :
    PlainNodeCoverage [3,12,3,11] [] 0 1 0 1 4 rows_7387 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 0 1 0 1 4
    [] (fun row => row∈rows_7387) edges_7387
  intro edge hEdge
  cases hEdge

private def rows_7388 : List EndpointRow := (rows_7386.map (prependEndpoint 6)) ++ (rows_7387.map (prependEndpoint 6))

private theorem edges_7388 :
    prefixPortTransitions 12 [] 1 0 0 1 9=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_7388 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 0 0 1 9 rows_7388 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 0 0 1 9
    [(6,0,0),(6,0,1)] (fun row => row∈rows_7388) edges_7388
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_7388
    intro row hRow
    have hMember : row∈rows_7386 := cover_7386 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_7388
    intro row hRow
    have hMember : row∈rows_7387 := cover_7387 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7389 : List EndpointRow := (rows_7385.map (prependEndpoint 14)) ++ (rows_7388.map (prependEndpoint 14))

private theorem edges_7389 :
    prefixPortTransitions 10 [] 0 1 1 0 1=[(14,0,0),(14,0,1)] := by
  decide

private theorem cover_7389 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 1 1 0 1 rows_7389 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 1 1 0 1
    [(14,0,0),(14,0,1)] (fun row => row∈rows_7389) edges_7389
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_7389
    intro row hRow
    have hMember : row∈rows_7385 := cover_7385 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_7389
    intro row hRow
    have hMember : row∈rows_7388 := cover_7388 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7390 : List EndpointRow := []

private theorem edges_7390 :
    prefixPortTransitions 3 [] 1 0 1 0 4=[] := by
  decide

private theorem cover_7390 :
    PlainNodeCoverage [3,12,3,11] [] 1 0 1 0 4 rows_7390 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 0 1 0 4
    [] (fun row => row∈rows_7390) edges_7390
  intro edge hEdge
  cases hEdge

private def rows_7391 : List EndpointRow := []

private theorem edges_7391 :
    prefixPortTransitions 3 [] 1 0 1 1 5=[] := by
  decide

private theorem cover_7391 :
    PlainNodeCoverage [3,12,3,11] [] 1 0 1 1 5 rows_7391 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 0 1 1 5
    [] (fun row => row∈rows_7391) edges_7391
  intro edge hEdge
  cases hEdge

private def rows_7392 : List EndpointRow := (rows_7390.map (prependEndpoint 11)) ++ (rows_7391.map (prependEndpoint 11))

private theorem edges_7392 :
    prefixPortTransitions 12 [] 1 1 1 0 7=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_7392 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 1 1 0 7 rows_7392 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 1 1 0 7
    [(11,1,0),(11,1,1)] (fun row => row∈rows_7392) edges_7392
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_7392
    intro row hRow
    have hMember : row∈rows_7390 := cover_7390 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_7392
    intro row hRow
    have hMember : row∈rows_7391 := cover_7391 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7393 : List EndpointRow := (rows_4309.map (prependEndpoint 0)) ++ (rows_4310.map (prependEndpoint 0))

private theorem edges_7393 :
    prefixPortTransitions 3 [] 0 0 0 0 2=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_7393 :
    PlainNodeCoverage [3,11] [] 0 0 0 0 2 rows_7393 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 0 0 0 0 2
    [(0,1,0),(0,1,1)] (fun row => row∈rows_7393) edges_7393
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 0 1 0 1 →
          prependEndpoint 0 row∈rows_7393
    intro row hRow
    have hMember : row∈rows_4309 := cover_4309 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 0 1 1 2 →
          prependEndpoint 0 row∈rows_7393
    intro row hRow
    have hMember : row∈rows_4310 := cover_4310 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7394 : List EndpointRow := (rows_3959.map (prependEndpoint 5)) ++ (rows_3960.map (prependEndpoint 5))

private theorem edges_7394 :
    prefixPortTransitions 3 [] 0 0 0 1 3=[(5,0,0),(5,0,1)] := by
  decide

private theorem cover_7394 :
    PlainNodeCoverage [3,11] [] 0 0 0 1 3 rows_7394 := by
  apply prefix_cons_cover_of_edges 3 [11] [] 0 0 0 1 3
    [(5,0,0),(5,0,1)] (fun row => row∈rows_7394) edges_7394
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 1 0 0 0 →
          prependEndpoint 5 row∈rows_7394
    intro row hRow
    have hMember : row∈rows_3959 := cover_3959 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [11] [] 0 1 0 1 1 →
          prependEndpoint 5 row∈rows_7394
    intro row hRow
    have hMember : row∈rows_3960 := cover_3960 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7395 : List EndpointRow := (rows_7393.map (prependEndpoint 1)) ++ (rows_7394.map (prependEndpoint 1))

private theorem edges_7395 :
    prefixPortTransitions 12 [] 0 1 0 0 9=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_7395 :
    PlainNodeCoverage [12,3,11] [] 0 1 0 0 9 rows_7395 := by
  apply prefix_cons_cover_of_edges 12 [3,11] [] 0 1 0 0 9
    [(1,0,0),(1,0,1)] (fun row => row∈rows_7395) edges_7395
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 0 0 0 0 2 →
          prependEndpoint 1 row∈rows_7395
    intro row hRow
    have hMember : row∈rows_7393 := cover_7393 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,11] [] 0 0 0 1 3 →
          prependEndpoint 1 row∈rows_7395
    intro row hRow
    have hMember : row∈rows_7394 := cover_7394 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7396 : List EndpointRow := (rows_7395.map (prependEndpoint 4)) ++ (rows_7377.map (prependEndpoint 9))

private theorem edges_7396 :
    prefixPortTransitions 3 [] 1 1 0 0 3=[(4,0,0),(9,0,0)] := by
  decide

private theorem cover_7396 :
    PlainNodeCoverage [3,12,3,11] [] 1 1 0 0 3 rows_7396 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 1 0 0 3
    [(4,0,0),(9,0,0)] (fun row => row∈rows_7396) edges_7396
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,11] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_7396
    intro row hRow
    have hMember : row∈rows_7395 := cover_7395 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,11] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_7396
    intro row hRow
    have hMember : row∈rows_7377 := cover_7377 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7397 : List EndpointRow := []

private theorem edges_7397 :
    prefixPortTransitions 3 [] 1 1 0 1 4=[] := by
  decide

private theorem cover_7397 :
    PlainNodeCoverage [3,12,3,11] [] 1 1 0 1 4 rows_7397 := by
  apply prefix_cons_cover_of_edges 3 [12,3,11] [] 1 1 0 1 4
    [] (fun row => row∈rows_7397) edges_7397
  intro edge hEdge
  cases hEdge

private def rows_7398 : List EndpointRow := (rows_7396.map (prependEndpoint 16)) ++ (rows_7397.map (prependEndpoint 16))

private theorem edges_7398 :
    prefixPortTransitions 12 [] 1 1 1 1 8=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_7398 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 1 1 1 8 rows_7398 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 1 1 1 8
    [(16,0,0),(16,0,1)] (fun row => row∈rows_7398) edges_7398
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_7398
    intro row hRow
    have hMember : row∈rows_7396 := cover_7396 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_7398
    intro row hRow
    have hMember : row∈rows_7397 := cover_7397 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7399 : List EndpointRow := (rows_7392.map (prependEndpoint 18)) ++ (rows_7398.map (prependEndpoint 18))

private theorem edges_7399 :
    prefixPortTransitions 10 [] 0 1 1 1 2=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_7399 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 1 1 1 2 rows_7399 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 1 1 1 2
    [(18,1,0),(18,1,1)] (fun row => row∈rows_7399) edges_7399
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_7399
    intro row hRow
    have hMember : row∈rows_7392 := cover_7392 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_7399
    intro row hRow
    have hMember : row∈rows_7398 := cover_7398 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7400 : List EndpointRow := (rows_7389.map (prependEndpoint 5)) ++ (rows_7399.map (prependEndpoint 5))

private theorem edges_7400 :
    prefixPortTransitions 7 [] 0 0 0 1 6=[(5,1,0),(5,1,1)] := by
  decide

private theorem cover_7400 :
    PlainNodeCoverage [7,10,12,3,12,3,11] [] 0 0 0 1 6 rows_7400 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,12,3,11] [] 0 0 0 1 6
    [(5,1,0),(5,1,1)] (fun row => row∈rows_7400) edges_7400
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 1 1 0 1 →
          prependEndpoint 5 row∈rows_7400
    intro row hRow
    have hMember : row∈rows_7389 := cover_7389 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 1 1 1 2 →
          prependEndpoint 5 row∈rows_7400
    intro row hRow
    have hMember : row∈rows_7399 := cover_7399 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7401 : List EndpointRow := (rows_7382.map (prependEndpoint 2)) ++ (rows_7400.map (prependEndpoint 2))

private theorem edges_7401 :
    prefixPortTransitions 14 [] 1 0 0 0 9=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_7401 :
    PlainNodeCoverage [14,7,10,12,3,12,3,11] [] 1 0 0 0 9 rows_7401 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,12,3,11] [] 1 0 0 0 9
    [(2,0,0),(2,0,1)] (fun row => row∈rows_7401) edges_7401
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,12,3,11] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_7401
    intro row hRow
    have hMember : row∈rows_7382 := cover_7382 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,12,3,11] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_7401
    intro row hRow
    have hMember : row∈rows_7400 := cover_7400 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7402 : List EndpointRow := (rows_7401.map (prependEndpoint 14))

private theorem edges_7402 :
    prefixPortTransitions 17 [] 1 0 1 0 8=[(14,0,0)] := by
  decide

private theorem cover_7402 :
    PlainNodeCoverage [17,14,7,10,12,3,12,3,11] [] 1 0 1 0 8 rows_7402 := by
  apply prefix_cons_cover_of_edges 17 [14,7,10,12,3,12,3,11] [] 1 0 1 0 8
    [(14,0,0)] (fun row => row∈rows_7402) edges_7402
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,12,3,11] [] 1 0 0 0 9 →
          prependEndpoint 14 row∈rows_7402
    intro row hRow
    have hMember : row∈rows_7401 := cover_7401 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_7403 : List EndpointRow := (rows_7385.map (prependEndpoint 14)) ++ (rows_7388.map (prependEndpoint 14))

private theorem edges_7403 :
    prefixPortTransitions 10 [] 0 0 1 0 2=[(14,0,0),(14,0,1)] := by
  decide

private theorem cover_7403 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 0 1 0 2 rows_7403 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 0 1 0 2
    [(14,0,0),(14,0,1)] (fun row => row∈rows_7403) edges_7403
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈rows_7403
    intro row hRow
    have hMember : row∈rows_7385 := cover_7385 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈rows_7403
    intro row hRow
    have hMember : row∈rows_7388 := cover_7388 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7404 : List EndpointRow := (rows_7392.map (prependEndpoint 18)) ++ (rows_7398.map (prependEndpoint 18))

private theorem edges_7404 :
    prefixPortTransitions 10 [] 0 0 1 1 3=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_7404 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 0 1 1 3 rows_7404 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 0 1 1 3
    [(18,1,0),(18,1,1)] (fun row => row∈rows_7404) edges_7404
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 1 1 0 7 →
          prependEndpoint 18 row∈rows_7404
    intro row hRow
    have hMember : row∈rows_7392 := cover_7392 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 1 1 1 8 →
          prependEndpoint 18 row∈rows_7404
    intro row hRow
    have hMember : row∈rows_7398 := cover_7398 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7405 : List EndpointRow := (rows_7403.map (prependEndpoint 0)) ++ (rows_7404.map (prependEndpoint 0))

private theorem edges_7405 :
    prefixPortTransitions 7 [] 1 0 0 0 5=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_7405 :
    PlainNodeCoverage [7,10,12,3,12,3,11] [] 1 0 0 0 5 rows_7405 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,12,3,11] [] 1 0 0 0 5
    [(0,1,0),(0,1,1)] (fun row => row∈rows_7405) edges_7405
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 0 1 0 2 →
          prependEndpoint 0 row∈rows_7405
    intro row hRow
    have hMember : row∈rows_7403 := cover_7403 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 0 1 1 3 →
          prependEndpoint 0 row∈rows_7405
    intro row hRow
    have hMember : row∈rows_7404 := cover_7404 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7406 : List EndpointRow := (rows_7361.map (prependEndpoint 4)) ++ (rows_7370.map (prependEndpoint 4))

private theorem edges_7406 :
    prefixPortTransitions 10 [] 0 1 0 0 1=[(4,0,0),(4,0,1)] := by
  decide

private theorem cover_7406 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 1 0 0 1 rows_7406 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 1 0 0 1
    [(4,0,0),(4,0,1)] (fun row => row∈rows_7406) edges_7406
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈rows_7406
    intro row hRow
    have hMember : row∈rows_7361 := cover_7361 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈rows_7406
    intro row hRow
    have hMember : row∈rows_7370 := cover_7370 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7407 : List EndpointRow := (rows_7374.map (prependEndpoint 8)) ++ (rows_7380.map (prependEndpoint 8))

private theorem edges_7407 :
    prefixPortTransitions 10 [] 0 1 0 1 2=[(8,1,0),(8,1,1)] := by
  decide

private theorem cover_7407 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 0 1 0 1 2 rows_7407 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 0 1 0 1 2
    [(8,1,0),(8,1,1)] (fun row => row∈rows_7407) edges_7407
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 1 1 0 7 →
          prependEndpoint 8 row∈rows_7407
    intro row hRow
    have hMember : row∈rows_7374 := cover_7374 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 1 1 1 8 →
          prependEndpoint 8 row∈rows_7407
    intro row hRow
    have hMember : row∈rows_7380 := cover_7380 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7408 : List EndpointRow := (rows_7406.map (prependEndpoint 5)) ++ (rows_7407.map (prependEndpoint 5))

private theorem edges_7408 :
    prefixPortTransitions 7 [] 1 0 0 1 6=[(5,0,0),(5,0,1)] := by
  decide

private theorem cover_7408 :
    PlainNodeCoverage [7,10,12,3,12,3,11] [] 1 0 0 1 6 rows_7408 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,12,3,11] [] 1 0 0 1 6
    [(5,0,0),(5,0,1)] (fun row => row∈rows_7408) edges_7408
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 1 0 0 1 →
          prependEndpoint 5 row∈rows_7408
    intro row hRow
    have hMember : row∈rows_7406 := cover_7406 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 0 1 0 1 2 →
          prependEndpoint 5 row∈rows_7408
    intro row hRow
    have hMember : row∈rows_7407 := cover_7407 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7409 : List EndpointRow := (rows_7405.map (prependEndpoint 12)) ++ (rows_7408.map (prependEndpoint 12))

private theorem edges_7409 :
    prefixPortTransitions 14 [] 1 1 1 0 8=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_7409 :
    PlainNodeCoverage [14,7,10,12,3,12,3,11] [] 1 1 1 0 8 rows_7409 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,12,3,11] [] 1 1 1 0 8
    [(12,0,0),(12,0,1)] (fun row => row∈rows_7409) edges_7409
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,12,3,11] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_7409
    intro row hRow
    have hMember : row∈rows_7405 := cover_7405 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,12,3,11] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_7409
    intro row hRow
    have hMember : row∈rows_7408 := cover_7408 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7410 : List EndpointRow := (rows_7390.map (prependEndpoint 11)) ++ (rows_7391.map (prependEndpoint 11))

private theorem edges_7410 :
    prefixPortTransitions 12 [] 1 0 1 0 8=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_7410 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 0 1 0 8 rows_7410 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 0 1 0 8
    [(11,1,0),(11,1,1)] (fun row => row∈rows_7410) edges_7410
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 1 0 4 →
          prependEndpoint 11 row∈rows_7410
    intro row hRow
    have hMember : row∈rows_7390 := cover_7390 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 1 1 5 →
          prependEndpoint 11 row∈rows_7410
    intro row hRow
    have hMember : row∈rows_7391 := cover_7391 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7411 : List EndpointRow := (rows_7396.map (prependEndpoint 16)) ++ (rows_7397.map (prependEndpoint 16))

private theorem edges_7411 :
    prefixPortTransitions 12 [] 1 0 1 1 9=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_7411 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 0 1 1 9 rows_7411 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 0 1 1 9
    [(16,0,0),(16,0,1)] (fun row => row∈rows_7411) edges_7411
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 0 0 3 →
          prependEndpoint 16 row∈rows_7411
    intro row hRow
    have hMember : row∈rows_7396 := cover_7396 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 0 1 4 →
          prependEndpoint 16 row∈rows_7411
    intro row hRow
    have hMember : row∈rows_7397 := cover_7397 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7412 : List EndpointRow := (rows_7410.map (prependEndpoint 13)) ++ (rows_7411.map (prependEndpoint 13))

private theorem edges_7412 :
    prefixPortTransitions 10 [] 1 0 1 0 2=[(13,1,0),(13,1,1)] := by
  decide

private theorem cover_7412 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 1 0 1 0 2 rows_7412 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 1 0 1 0 2
    [(13,1,0),(13,1,1)] (fun row => row∈rows_7412) edges_7412
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_7412
    intro row hRow
    have hMember : row∈rows_7410 := cover_7410 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_7412
    intro row hRow
    have hMember : row∈rows_7411 := cover_7411 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7413 : List EndpointRow := (rows_7383.map (prependEndpoint 1)) ++ (rows_7384.map (prependEndpoint 1))

private theorem edges_7413 :
    prefixPortTransitions 12 [] 1 1 0 0 7=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_7413 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 1 0 0 7 rows_7413 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 1 0 0 7
    [(1,1,0),(1,1,1)] (fun row => row∈rows_7413) edges_7413
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 1 0 4 →
          prependEndpoint 1 row∈rows_7413
    intro row hRow
    have hMember : row∈rows_7383 := cover_7383 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 1 1 5 →
          prependEndpoint 1 row∈rows_7413
    intro row hRow
    have hMember : row∈rows_7384 := cover_7384 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7414 : List EndpointRow := (rows_7386.map (prependEndpoint 6)) ++ (rows_7387.map (prependEndpoint 6))

private theorem edges_7414 :
    prefixPortTransitions 12 [] 1 1 0 1 8=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_7414 :
    PlainNodeCoverage [12,3,12,3,11] [] 1 1 0 1 8 rows_7414 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 1 1 0 1 8
    [(6,0,0),(6,0,1)] (fun row => row∈rows_7414) edges_7414
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 0 0 3 →
          prependEndpoint 6 row∈rows_7414
    intro row hRow
    have hMember : row∈rows_7386 := cover_7386 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 0 1 4 →
          prependEndpoint 6 row∈rows_7414
    intro row hRow
    have hMember : row∈rows_7387 := cover_7387 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7415 : List EndpointRow := (rows_7413.map (prependEndpoint 18)) ++ (rows_7414.map (prependEndpoint 18))

private theorem edges_7415 :
    prefixPortTransitions 10 [] 1 0 1 1 3=[(18,0,0),(18,0,1)] := by
  decide

private theorem cover_7415 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 1 0 1 1 3 rows_7415 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 1 0 1 1 3
    [(18,0,0),(18,0,1)] (fun row => row∈rows_7415) edges_7415
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 1 0 0 7 →
          prependEndpoint 18 row∈rows_7415
    intro row hRow
    have hMember : row∈rows_7413 := cover_7413 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 1 1 0 1 8 →
          prependEndpoint 18 row∈rows_7415
    intro row hRow
    have hMember : row∈rows_7414 := cover_7414 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7416 : List EndpointRow := (rows_7412.map (prependEndpoint 10)) ++ (rows_7415.map (prependEndpoint 10))

private theorem edges_7416 :
    prefixPortTransitions 7 [] 1 1 1 0 4=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_7416 :
    PlainNodeCoverage [7,10,12,3,12,3,11] [] 1 1 1 0 4 rows_7416 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,12,3,11] [] 1 1 1 0 4
    [(10,1,0),(10,1,1)] (fun row => row∈rows_7416) edges_7416
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_7416
    intro row hRow
    have hMember : row∈rows_7412 := cover_7412 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_7416
    intro row hRow
    have hMember : row∈rows_7415 := cover_7415 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7417 : List EndpointRow := (rows_7372.map (prependEndpoint 12)) ++ (rows_7373.map (prependEndpoint 12))

private theorem edges_7417 :
    prefixPortTransitions 12 [] 0 0 1 0 8=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_7417 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 0 1 0 8 rows_7417 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 0 1 0 8
    [(12,0,0),(12,0,1)] (fun row => row∈rows_7417) edges_7417
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 0 0 4 →
          prependEndpoint 12 row∈rows_7417
    intro row hRow
    have hMember : row∈rows_7372 := cover_7372 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 0 0 1 5 →
          prependEndpoint 12 row∈rows_7417
    intro row hRow
    have hMember : row∈rows_7373 := cover_7373 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7418 : List EndpointRow := (rows_7378.map (prependEndpoint 16)) ++ (rows_7379.map (prependEndpoint 16))

private theorem edges_7418 :
    prefixPortTransitions 12 [] 0 0 1 1 9=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_7418 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 0 1 1 9 rows_7418 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 0 1 1 9
    [(16,1,0),(16,1,1)] (fun row => row∈rows_7418) edges_7418
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 1 0 3 →
          prependEndpoint 16 row∈rows_7418
    intro row hRow
    have hMember : row∈rows_7378 := cover_7378 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 1 1 1 1 4 →
          prependEndpoint 16 row∈rows_7418
    intro row hRow
    have hMember : row∈rows_7379 := cover_7379 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7419 : List EndpointRow := (rows_7417.map (prependEndpoint 3)) ++ (rows_7418.map (prependEndpoint 3))

private theorem edges_7419 :
    prefixPortTransitions 10 [] 1 1 0 0 1=[(3,1,0),(3,1,1)] := by
  decide

private theorem cover_7419 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 1 1 0 0 1 rows_7419 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 1 1 0 0 1
    [(3,1,0),(3,1,1)] (fun row => row∈rows_7419) edges_7419
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈rows_7419
    intro row hRow
    have hMember : row∈rows_7417 := cover_7417 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈rows_7419
    intro row hRow
    have hMember : row∈rows_7418 := cover_7418 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7420 : List EndpointRow := (rows_7359.map (prependEndpoint 2)) ++ (rows_7360.map (prependEndpoint 2))

private theorem edges_7420 :
    prefixPortTransitions 12 [] 0 1 0 0 7=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_7420 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 1 0 0 7 rows_7420 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 1 0 0 7
    [(2,0,0),(2,0,1)] (fun row => row∈rows_7420) edges_7420
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 0 0 4 →
          prependEndpoint 2 row∈rows_7420
    intro row hRow
    have hMember : row∈rows_7359 := cover_7359 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 0 0 1 5 →
          prependEndpoint 2 row∈rows_7420
    intro row hRow
    have hMember : row∈rows_7360 := cover_7360 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7421 : List EndpointRow := (rows_7368.map (prependEndpoint 6)) ++ (rows_7369.map (prependEndpoint 6))

private theorem edges_7421 :
    prefixPortTransitions 12 [] 0 1 0 1 8=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_7421 :
    PlainNodeCoverage [12,3,12,3,11] [] 0 1 0 1 8 rows_7421 := by
  apply prefix_cons_cover_of_edges 12 [3,12,3,11] [] 0 1 0 1 8
    [(6,1,0),(6,1,1)] (fun row => row∈rows_7421) edges_7421
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 1 0 3 →
          prependEndpoint 6 row∈rows_7421
    intro row hRow
    have hMember : row∈rows_7368 := cover_7368 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,12,3,11] [] 0 1 1 1 4 →
          prependEndpoint 6 row∈rows_7421
    intro row hRow
    have hMember : row∈rows_7369 := cover_7369 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7422 : List EndpointRow := (rows_7420.map (prependEndpoint 8)) ++ (rows_7421.map (prependEndpoint 8))

private theorem edges_7422 :
    prefixPortTransitions 10 [] 1 1 0 1 2=[(8,0,0),(8,0,1)] := by
  decide

private theorem cover_7422 :
    PlainNodeCoverage [10,12,3,12,3,11] [] 1 1 0 1 2 rows_7422 := by
  apply prefix_cons_cover_of_edges 10 [12,3,12,3,11] [] 1 1 0 1 2
    [(8,0,0),(8,0,1)] (fun row => row∈rows_7422) edges_7422
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 1 0 0 7 →
          prependEndpoint 8 row∈rows_7422
    intro row hRow
    have hMember : row∈rows_7420 := cover_7420 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,3,12,3,11] [] 0 1 0 1 8 →
          prependEndpoint 8 row∈rows_7422
    intro row hRow
    have hMember : row∈rows_7421 := cover_7421 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7423 : List EndpointRow := (rows_7419.map (prependEndpoint 15)) ++ (rows_7422.map (prependEndpoint 15))

private theorem edges_7423 :
    prefixPortTransitions 7 [] 1 1 1 1 5=[(15,0,0),(15,0,1)] := by
  decide

private theorem cover_7423 :
    PlainNodeCoverage [7,10,12,3,12,3,11] [] 1 1 1 1 5 rows_7423 := by
  apply prefix_cons_cover_of_edges 7 [10,12,3,12,3,11] [] 1 1 1 1 5
    [(15,0,0),(15,0,1)] (fun row => row∈rows_7423) edges_7423
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈rows_7423
    intro row hRow
    have hMember : row∈rows_7419 := cover_7419 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,12,3,12,3,11] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈rows_7423
    intro row hRow
    have hMember : row∈rows_7422 := cover_7422 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7424 : List EndpointRow := (rows_7416.map (prependEndpoint 16)) ++ (rows_7423.map (prependEndpoint 16))

private theorem edges_7424 :
    prefixPortTransitions 14 [] 1 1 1 1 9=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_7424 :
    PlainNodeCoverage [14,7,10,12,3,12,3,11] [] 1 1 1 1 9 rows_7424 := by
  apply prefix_cons_cover_of_edges 14 [7,10,12,3,12,3,11] [] 1 1 1 1 9
    [(16,1,0),(16,1,1)] (fun row => row∈rows_7424) edges_7424
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,12,3,11] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_7424
    intro row hRow
    have hMember : row∈rows_7416 := cover_7416 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,10,12,3,12,3,11] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_7424
    intro row hRow
    have hMember : row∈rows_7423 := cover_7423 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7425 : List EndpointRow := (rows_7409.map (prependEndpoint 18)) ++ (rows_7424.map (prependEndpoint 18))

private theorem edges_7425 :
    prefixPortTransitions 17 [] 1 0 1 1 9=[(18,1,0),(18,1,1)] := by
  decide

private theorem cover_7425 :
    PlainNodeCoverage [17,14,7,10,12,3,12,3,11] [] 1 0 1 1 9 rows_7425 := by
  apply prefix_cons_cover_of_edges 17 [14,7,10,12,3,12,3,11] [] 1 0 1 1 9
    [(18,1,0),(18,1,1)] (fun row => row∈rows_7425) edges_7425
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,12,3,11] [] 1 1 1 0 8 →
          prependEndpoint 18 row∈rows_7425
    intro row hRow
    have hMember : row∈rows_7409 := cover_7409 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,7,10,12,3,12,3,11] [] 1 1 1 1 9 →
          prependEndpoint 18 row∈rows_7425
    intro row hRow
    have hMember : row∈rows_7424 := cover_7424 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_7426 : List EndpointRow := (rows_7402.map (prependEndpoint 13)) ++ (rows_7425.map (prependEndpoint 13))

private theorem edges_7426 :
    prefixPortTransitions 12 [] 1 0 1 0 4=[(13,1,0),(13,1,1)] := by
  decide

private theorem cover_7426 :
    PlainNodeCoverage [12,17,14,7,10,12,3,12,3,11] [] 1 0 1 0 4 rows_7426 := by
  apply prefix_cons_cover_of_edges 12 [17,14,7,10,12,3,12,3,11] [] 1 0 1 0 4
    [(13,1,0),(13,1,1)] (fun row => row∈rows_7426) edges_7426
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,14,7,10,12,3,12,3,11] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈rows_7426
    intro row hRow
    have hMember : row∈rows_7402 := cover_7402 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [17,14,7,10,12,3,12,3,11] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈rows_7426
    intro row hRow
    have hMember : row∈rows_7425 := cover_7425 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def query4858Rows : List EndpointRow := rows_7426

theorem query4858_plain_cover :
    PlainNodeCoverage query4858Target [] 1 0 1 0 4 query4858Rows :=
  cover_7426

theorem query4858_terminal_filter_exact :
    query4858Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=[query4858One] := by
  decide

theorem query4858_terminal_row_unique
    (row : EndpointRow)
    (hRow : row∈prefixPreimagesWithPorts query4858Target [] 1 0 1 0 4)
    (hCheck : terminal16ExactPrefixPossible row.1 4 row.2.1=true) :
    row=query4858One := by
  have hFinite : row∈query4858Rows := query4858_plain_cover row hRow
  have hFiltered : row∈query4858Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [query4858_terminal_filter_exact] at hFiltered
  exact List.mem_singleton.mp hFiltered

#print axioms cover_151
#print axioms cover_152
#print axioms cover_153
#print axioms cover_154
#print axioms edges_3936
#print axioms cover_3936
#print axioms edges_3937
#print axioms cover_3937
#print axioms edges_3939
#print axioms cover_3939
#print axioms edges_3940
#print axioms cover_3940
#print axioms edges_3943
#print axioms cover_3943
#print axioms edges_3944
#print axioms cover_3944
#print axioms edges_3959
#print axioms cover_3959
#print axioms edges_3960
#print axioms cover_3960
#print axioms edges_4309
#print axioms cover_4309
#print axioms edges_4310
#print axioms cover_4310
#print axioms edges_4322
#print axioms cover_4322
#print axioms edges_4323
#print axioms cover_4323
#print axioms edges_4546
#print axioms cover_4546
#print axioms edges_4547
#print axioms cover_4547
#print axioms edges_5828
#print axioms cover_5828
#print axioms edges_5829
#print axioms cover_5829
#print axioms edges_7359
#print axioms cover_7359
#print axioms edges_7360
#print axioms cover_7360
#print axioms edges_7361
#print axioms cover_7361
#print axioms edges_7362
#print axioms cover_7362
#print axioms edges_7363
#print axioms cover_7363
#print axioms edges_7364
#print axioms cover_7364
#print axioms edges_7365
#print axioms cover_7365
#print axioms edges_7366
#print axioms cover_7366
#print axioms edges_7367
#print axioms cover_7367
#print axioms edges_7368
#print axioms cover_7368
#print axioms edges_7369
#print axioms cover_7369
#print axioms edges_7370
#print axioms cover_7370
#print axioms edges_7371
#print axioms cover_7371
#print axioms edges_7372
#print axioms cover_7372
#print axioms edges_7373
#print axioms cover_7373
#print axioms edges_7374
#print axioms cover_7374
#print axioms edges_7375
#print axioms cover_7375
#print axioms edges_7376
#print axioms cover_7376
#print axioms edges_7377
#print axioms cover_7377
#print axioms edges_7378
#print axioms cover_7378
#print axioms edges_7379
#print axioms cover_7379
#print axioms edges_7380
#print axioms cover_7380
#print axioms edges_7381
#print axioms cover_7381
#print axioms edges_7382
#print axioms cover_7382
#print axioms edges_7383
#print axioms cover_7383
#print axioms edges_7384
#print axioms cover_7384
#print axioms edges_7385
#print axioms cover_7385
#print axioms edges_7386
#print axioms cover_7386
#print axioms edges_7387
#print axioms cover_7387
#print axioms edges_7388
#print axioms cover_7388
#print axioms edges_7389
#print axioms cover_7389
#print axioms edges_7390
#print axioms cover_7390
#print axioms edges_7391
#print axioms cover_7391
#print axioms edges_7392
#print axioms cover_7392
#print axioms edges_7393
#print axioms cover_7393
#print axioms edges_7394
#print axioms cover_7394
#print axioms edges_7395
#print axioms cover_7395
#print axioms edges_7396
#print axioms cover_7396
#print axioms edges_7397
#print axioms cover_7397
#print axioms edges_7398
#print axioms cover_7398
#print axioms edges_7399
#print axioms cover_7399
#print axioms edges_7400
#print axioms cover_7400
#print axioms edges_7401
#print axioms cover_7401
#print axioms edges_7402
#print axioms cover_7402
#print axioms edges_7403
#print axioms cover_7403
#print axioms edges_7404
#print axioms cover_7404
#print axioms edges_7405
#print axioms cover_7405
#print axioms edges_7406
#print axioms cover_7406
#print axioms edges_7407
#print axioms cover_7407
#print axioms edges_7408
#print axioms cover_7408
#print axioms edges_7409
#print axioms cover_7409
#print axioms edges_7410
#print axioms cover_7410
#print axioms edges_7411
#print axioms cover_7411
#print axioms edges_7412
#print axioms cover_7412
#print axioms edges_7413
#print axioms cover_7413
#print axioms edges_7414
#print axioms cover_7414
#print axioms edges_7415
#print axioms cover_7415
#print axioms edges_7416
#print axioms cover_7416
#print axioms edges_7417
#print axioms cover_7417
#print axioms edges_7418
#print axioms cover_7418
#print axioms edges_7419
#print axioms cover_7419
#print axioms edges_7420
#print axioms cover_7420
#print axioms edges_7421
#print axioms cover_7421
#print axioms edges_7422
#print axioms cover_7422
#print axioms edges_7423
#print axioms cover_7423
#print axioms edges_7424
#print axioms cover_7424
#print axioms edges_7425
#print axioms cover_7425
#print axioms edges_7426
#print axioms cover_7426
#print axioms query4858_plain_cover
#print axioms query4858_terminal_filter_exact
#print axioms query4858_terminal_row_unique

end PhaseOneThreeSaved4858PrefixCover
end UniformCapLeftTailDynamics
