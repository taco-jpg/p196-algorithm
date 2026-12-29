import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q1 query4579 coverage from recorded child identifiers.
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
namespace PhaseOneThreeSaved4579PrefixCover

def query4579Target : List Nat := [10,12,8,5,8,8,4,0,10,10]
def query4579Alternatives : List EndpointRow :=
  [([12,12,10,15,16,11,4,9,10,4],0,1),([12,12,10,15,16,11,4,9,10,9],0,1)]

private def rows_302 : List EndpointRow := [([],1,1)]

private theorem cover_302 :
    PlainNodeCoverage [] [] 0 0 1 1 0 rows_302 :=
  plain_node_nil [] 0 0 1 1 0 rows_302 List.mem_cons_self

private def rows_305 : List EndpointRow := [([],0,1)]

private theorem cover_305 :
    PlainNodeCoverage [] [] 1 0 0 1 0 rows_305 :=
  plain_node_nil [] 1 0 0 1 0 rows_305 List.mem_cons_self

private def rows_307 : List EndpointRow := [([],0,1)]

private theorem cover_307 :
    PlainNodeCoverage [] [] 0 0 0 1 0 rows_307 :=
  plain_node_nil [] 0 0 0 1 0 rows_307 List.mem_cons_self

private def rows_3900 : List EndpointRow := []

private theorem edges_3900 :
    prefixPortTransitions 10 [] 1 0 1 0 0=[] := by
  decide

private theorem cover_3900 :
    PlainNodeCoverage [10] [] 1 0 1 0 0 rows_3900 := by
  apply prefix_cons_cover_of_edges 10 [] [] 1 0 1 0 0
    [] (fun row => row∈rows_3900) edges_3900
  intro edge hEdge
  cases hEdge

private def rows_3901 : List EndpointRow := (rows_305.map (prependEndpoint 14))

private theorem edges_3901 :
    prefixPortTransitions 10 [] 1 0 1 1 1=[(14,0,1)] := by
  decide

private theorem cover_3901 :
    PlainNodeCoverage [10] [] 1 0 1 1 1 rows_3901 := by
  apply prefix_cons_cover_of_edges 10 [] [] 1 0 1 1 1
    [(14,0,1)] (fun row => row∈rows_3901) edges_3901
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 14 row∈rows_3901
    intro row hRow
    have hMember : row∈rows_305 := cover_305 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_3915 : List EndpointRow := []

private theorem edges_3915 :
    prefixPortTransitions 10 [] 0 0 0 0 0=[] := by
  decide

private theorem cover_3915 :
    PlainNodeCoverage [10] [] 0 0 0 0 0 rows_3915 := by
  apply prefix_cons_cover_of_edges 10 [] [] 0 0 0 0 0
    [] (fun row => row∈rows_3915) edges_3915
  intro edge hEdge
  cases hEdge

private def rows_3916 : List EndpointRow := (rows_302.map (prependEndpoint 4))

private theorem edges_3916 :
    prefixPortTransitions 10 [] 0 0 0 1 1=[(4,1,1)] := by
  decide

private theorem cover_3916 :
    PlainNodeCoverage [10] [] 0 0 0 1 1 rows_3916 := by
  apply prefix_cons_cover_of_edges 10 [] [] 0 0 0 1 1
    [(4,1,1)] (fun row => row∈rows_3916) edges_3916
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 1 1 0 →
          prependEndpoint 4 row∈rows_3916
    intro row hRow
    have hMember : row∈rows_302 := cover_302 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_4870 : List EndpointRow := []

private theorem edges_4870 :
    prefixPortTransitions 10 [] 1 0 0 0 0=[] := by
  decide

private theorem cover_4870 :
    PlainNodeCoverage [10] [] 1 0 0 0 0 rows_4870 := by
  apply prefix_cons_cover_of_edges 10 [] [] 1 0 0 0 0
    [] (fun row => row∈rows_4870) edges_4870
  intro edge hEdge
  cases hEdge

private def rows_4871 : List EndpointRow := (rows_307.map (prependEndpoint 4)) ++ (rows_305.map (prependEndpoint 9))

private theorem edges_4871 :
    prefixPortTransitions 10 [] 1 0 0 1 1=[(4,0,1),(9,0,1)] := by
  decide

private theorem cover_4871 :
    PlainNodeCoverage [10] [] 1 0 0 1 1 rows_4871 := by
  apply prefix_cons_cover_of_edges 10 [] [] 1 0 0 1 1
    [(4,0,1),(9,0,1)] (fun row => row∈rows_4871) edges_4871
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 0 0 0 1 0 →
          prependEndpoint 4 row∈rows_4871
    intro row hRow
    have hMember : row∈rows_307 := cover_307 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [] [] 1 0 0 1 0 →
          prependEndpoint 9 row∈rows_4871
    intro row hRow
    have hMember : row∈rows_305 := cover_305 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21049 : List EndpointRow := []

private theorem edges_21049 :
    prefixPortTransitions 0 [] 1 0 1 0 1=[] := by
  decide

private theorem cover_21049 :
    PlainNodeCoverage [0,10,10] [] 1 0 1 0 1 rows_21049 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 0 1 0 1
    [] (fun row => row∈rows_21049) edges_21049
  intro edge hEdge
  cases hEdge

private def rows_21050 : List EndpointRow := []

private theorem edges_21050 :
    prefixPortTransitions 0 [] 1 0 1 1 2=[] := by
  decide

private theorem cover_21050 :
    PlainNodeCoverage [0,10,10] [] 1 0 1 1 2 rows_21050 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 0 1 1 2
    [] (fun row => row∈rows_21050) edges_21050
  intro edge hEdge
  cases hEdge

private def rows_21051 : List EndpointRow := (rows_21049.map (prependEndpoint 10)) ++ (rows_21050.map (prependEndpoint 10))

private theorem edges_21051 :
    prefixPortTransitions 4 [] 0 0 1 0 3=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_21051 :
    PlainNodeCoverage [4,0,10,10] [] 0 0 1 0 3 rows_21051 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 0 1 0 3
    [(10,1,0),(10,1,1)] (fun row => row∈rows_21051) edges_21051
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 1 0 1 →
          prependEndpoint 10 row∈rows_21051
    intro row hRow
    have hMember : row∈rows_21049 := cover_21049 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 1 1 2 →
          prependEndpoint 10 row∈rows_21051
    intro row hRow
    have hMember : row∈rows_21050 := cover_21050 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21052 : List EndpointRow := (rows_3915.map (prependEndpoint 0)) ++ (rows_3916.map (prependEndpoint 0))

private theorem edges_21052 :
    prefixPortTransitions 10 [] 0 1 0 0 9=[(0,0,0),(0,0,1)] := by
  decide

private theorem cover_21052 :
    PlainNodeCoverage [10,10] [] 0 1 0 0 9 rows_21052 := by
  apply prefix_cons_cover_of_edges 10 [10] [] 0 1 0 0 9
    [(0,0,0),(0,0,1)] (fun row => row∈rows_21052) edges_21052
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10] [] 0 0 0 0 0 →
          prependEndpoint 0 row∈rows_21052
    intro row hRow
    have hMember : row∈rows_3915 := cover_3915 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10] [] 0 0 0 1 1 →
          prependEndpoint 0 row∈rows_21052
    intro row hRow
    have hMember : row∈rows_3916 := cover_3916 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21053 : List EndpointRow := []

private theorem edges_21053 :
    prefixPortTransitions 10 [] 1 1 0 0 9=[] := by
  decide

private theorem cover_21053 :
    PlainNodeCoverage [10,10] [] 1 1 0 0 9 rows_21053 := by
  apply prefix_cons_cover_of_edges 10 [10] [] 1 1 0 0 9
    [] (fun row => row∈rows_21053) edges_21053
  intro edge hEdge
  cases hEdge

private def rows_21054 : List EndpointRow := (rows_21052.map (prependEndpoint 4)) ++ (rows_21053.map (prependEndpoint 9))

private theorem edges_21054 :
    prefixPortTransitions 0 [] 1 1 0 0 0=[(4,0,0),(9,0,0)] := by
  decide

private theorem cover_21054 :
    PlainNodeCoverage [0,10,10] [] 1 1 0 0 0 rows_21054 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 1 0 0 0
    [(4,0,0),(9,0,0)] (fun row => row∈rows_21054) edges_21054
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈rows_21054
    intro row hRow
    have hMember : row∈rows_21052 := cover_21052 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈rows_21054
    intro row hRow
    have hMember : row∈rows_21053 := cover_21053 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21055 : List EndpointRow := []

private theorem edges_21055 :
    prefixPortTransitions 0 [] 1 1 0 1 1=[] := by
  decide

private theorem cover_21055 :
    PlainNodeCoverage [0,10,10] [] 1 1 0 1 1 rows_21055 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 1 0 1 1
    [] (fun row => row∈rows_21055) edges_21055
  intro edge hEdge
  cases hEdge

private def rows_21056 : List EndpointRow := (rows_21054.map (prependEndpoint 15)) ++ (rows_21055.map (prependEndpoint 15))

private theorem edges_21056 :
    prefixPortTransitions 4 [] 0 0 1 1 4=[(15,0,0),(15,0,1)] := by
  decide

private theorem cover_21056 :
    PlainNodeCoverage [4,0,10,10] [] 0 0 1 1 4 rows_21056 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 0 1 1 4
    [(15,0,0),(15,0,1)] (fun row => row∈rows_21056) edges_21056
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 0 0 0 →
          prependEndpoint 15 row∈rows_21056
    intro row hRow
    have hMember : row∈rows_21054 := cover_21054 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 0 1 1 →
          prependEndpoint 15 row∈rows_21056
    intro row hRow
    have hMember : row∈rows_21055 := cover_21055 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21057 : List EndpointRow := (rows_21051.map (prependEndpoint 1)) ++ (rows_21056.map (prependEndpoint 1))

private theorem edges_21057 :
    prefixPortTransitions 8 [] 0 0 0 0 5=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_21057 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 0 0 0 5 rows_21057 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 0 0 0 5
    [(1,1,0),(1,1,1)] (fun row => row∈rows_21057) edges_21057
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_21057
    intro row hRow
    have hMember : row∈rows_21051 := cover_21051 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_21057
    intro row hRow
    have hMember : row∈rows_21056 := cover_21056 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21058 : List EndpointRow := []

private theorem edges_21058 :
    prefixPortTransitions 0 [] 0 0 1 0 1=[] := by
  decide

private theorem cover_21058 :
    PlainNodeCoverage [0,10,10] [] 0 0 1 0 1 rows_21058 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 0 1 0 1
    [] (fun row => row∈rows_21058) edges_21058
  intro edge hEdge
  cases hEdge

private def rows_21059 : List EndpointRow := []

private theorem edges_21059 :
    prefixPortTransitions 0 [] 0 0 1 1 2=[] := by
  decide

private theorem cover_21059 :
    PlainNodeCoverage [0,10,10] [] 0 0 1 1 2 rows_21059 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 0 1 1 2
    [] (fun row => row∈rows_21059) edges_21059
  intro edge hEdge
  cases hEdge

private def rows_21060 : List EndpointRow := (rows_21058.map (prependEndpoint 0)) ++ (rows_21059.map (prependEndpoint 0))

private theorem edges_21060 :
    prefixPortTransitions 4 [] 0 1 0 0 2=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_21060 :
    PlainNodeCoverage [4,0,10,10] [] 0 1 0 0 2 rows_21060 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 1 0 0 2
    [(0,1,0),(0,1,1)] (fun row => row∈rows_21060) edges_21060
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 1 0 1 →
          prependEndpoint 0 row∈rows_21060
    intro row hRow
    have hMember : row∈rows_21058 := cover_21058 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 1 1 2 →
          prependEndpoint 0 row∈rows_21060
    intro row hRow
    have hMember : row∈rows_21059 := cover_21059 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21061 : List EndpointRow := (rows_4870.map (prependEndpoint 10)) ++ (rows_4871.map (prependEndpoint 10))

private theorem edges_21061 :
    prefixPortTransitions 10 [] 0 1 1 0 9=[(10,0,0),(10,0,1)] := by
  decide

private theorem cover_21061 :
    PlainNodeCoverage [10,10] [] 0 1 1 0 9 rows_21061 := by
  apply prefix_cons_cover_of_edges 10 [10] [] 0 1 1 0 9
    [(10,0,0),(10,0,1)] (fun row => row∈rows_21061) edges_21061
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10] [] 1 0 0 0 0 →
          prependEndpoint 10 row∈rows_21061
    intro row hRow
    have hMember : row∈rows_4870 := cover_4870 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10] [] 1 0 0 1 1 →
          prependEndpoint 10 row∈rows_21061
    intro row hRow
    have hMember : row∈rows_4871 := cover_4871 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21062 : List EndpointRow := (rows_21061.map (prependEndpoint 4))

private theorem edges_21062 :
    prefixPortTransitions 0 [] 0 1 0 0 0=[(4,1,0)] := by
  decide

private theorem cover_21062 :
    PlainNodeCoverage [0,10,10] [] 0 1 0 0 0 rows_21062 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 1 0 0 0
    [(4,1,0)] (fun row => row∈rows_21062) edges_21062
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈rows_21062
    intro row hRow
    have hMember : row∈rows_21061 := cover_21061 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21063 : List EndpointRow := []

private theorem edges_21063 :
    prefixPortTransitions 0 [] 0 1 0 1 1=[] := by
  decide

private theorem cover_21063 :
    PlainNodeCoverage [0,10,10] [] 0 1 0 1 1 rows_21063 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 1 0 1 1
    [] (fun row => row∈rows_21063) edges_21063
  intro edge hEdge
  cases hEdge

private def rows_21064 : List EndpointRow := (rows_21062.map (prependEndpoint 5)) ++ (rows_21063.map (prependEndpoint 5))

private theorem edges_21064 :
    prefixPortTransitions 4 [] 0 1 0 1 3=[(5,0,0),(5,0,1)] := by
  decide

private theorem cover_21064 :
    PlainNodeCoverage [4,0,10,10] [] 0 1 0 1 3 rows_21064 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 1 0 1 3
    [(5,0,0),(5,0,1)] (fun row => row∈rows_21064) edges_21064
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 0 0 0 →
          prependEndpoint 5 row∈rows_21064
    intro row hRow
    have hMember : row∈rows_21062 := cover_21062 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 0 1 1 →
          prependEndpoint 5 row∈rows_21064
    intro row hRow
    have hMember : row∈rows_21063 := cover_21063 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21065 : List EndpointRow := (rows_21060.map (prependEndpoint 6)) ++ (rows_21064.map (prependEndpoint 6))

private theorem edges_21065 :
    prefixPortTransitions 8 [] 0 0 0 1 6=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_21065 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 0 0 1 6 rows_21065 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 0 0 1 6
    [(6,0,0),(6,0,1)] (fun row => row∈rows_21065) edges_21065
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_21065
    intro row hRow
    have hMember : row∈rows_21060 := cover_21060 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_21065
    intro row hRow
    have hMember : row∈rows_21064 := cover_21064 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21066 : List EndpointRow := (rows_21057.map (prependEndpoint 2)) ++ (rows_21065.map (prependEndpoint 2))

private theorem edges_21066 :
    prefixPortTransitions 8 [] 1 0 0 0 3=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_21066 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 0 0 0 3 rows_21066 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 0 0 0 3
    [(2,0,0),(2,0,1)] (fun row => row∈rows_21066) edges_21066
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_21066
    intro row hRow
    have hMember : row∈rows_21057 := cover_21057 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_21066
    intro row hRow
    have hMember : row∈rows_21065 := cover_21065 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21067 : List EndpointRow := []

private theorem edges_21067 :
    prefixPortTransitions 0 [] 1 0 0 0 1=[] := by
  decide

private theorem cover_21067 :
    PlainNodeCoverage [0,10,10] [] 1 0 0 0 1 rows_21067 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 0 0 0 1
    [] (fun row => row∈rows_21067) edges_21067
  intro edge hEdge
  cases hEdge

private def rows_21068 : List EndpointRow := []

private theorem edges_21068 :
    prefixPortTransitions 0 [] 1 0 0 1 2=[] := by
  decide

private theorem cover_21068 :
    PlainNodeCoverage [0,10,10] [] 1 0 0 1 2 rows_21068 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 0 0 1 2
    [] (fun row => row∈rows_21068) edges_21068
  intro edge hEdge
  cases hEdge

private def rows_21069 : List EndpointRow := (rows_21067.map (prependEndpoint 10)) ++ (rows_21068.map (prependEndpoint 10))

private theorem edges_21069 :
    prefixPortTransitions 4 [] 1 0 1 0 3=[(10,0,0),(10,0,1)] := by
  decide

private theorem cover_21069 :
    PlainNodeCoverage [4,0,10,10] [] 1 0 1 0 3 rows_21069 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 0 1 0 3
    [(10,0,0),(10,0,1)] (fun row => row∈rows_21069) edges_21069
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈rows_21069
    intro row hRow
    have hMember : row∈rows_21067 := cover_21067 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈rows_21069
    intro row hRow
    have hMember : row∈rows_21068 := cover_21068 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21070 : List EndpointRow := (rows_21053.map (prependEndpoint 14))

private theorem edges_21070 :
    prefixPortTransitions 0 [] 1 1 1 0 0=[(14,0,0)] := by
  decide

private theorem cover_21070 :
    PlainNodeCoverage [0,10,10] [] 1 1 1 0 0 rows_21070 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 1 1 0 0
    [(14,0,0)] (fun row => row∈rows_21070) edges_21070
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈rows_21070
    intro row hRow
    have hMember : row∈rows_21053 := cover_21053 row hRow
    exact List.mem_map.mpr ⟨row,hMember,rfl⟩

private def rows_21071 : List EndpointRow := []

private theorem edges_21071 :
    prefixPortTransitions 0 [] 1 1 1 1 1=[] := by
  decide

private theorem cover_21071 :
    PlainNodeCoverage [0,10,10] [] 1 1 1 1 1 rows_21071 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 1 1 1 1 1
    [] (fun row => row∈rows_21071) edges_21071
  intro edge hEdge
  cases hEdge

private def rows_21072 : List EndpointRow := (rows_21070.map (prependEndpoint 14)) ++ (rows_21071.map (prependEndpoint 14))

private theorem edges_21072 :
    prefixPortTransitions 4 [] 1 0 1 1 4=[(14,1,0),(14,1,1)] := by
  decide

private theorem cover_21072 :
    PlainNodeCoverage [4,0,10,10] [] 1 0 1 1 4 rows_21072 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 0 1 1 4
    [(14,1,0),(14,1,1)] (fun row => row∈rows_21072) edges_21072
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈rows_21072
    intro row hRow
    have hMember : row∈rows_21070 := cover_21070 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈rows_21072
    intro row hRow
    have hMember : row∈rows_21071 := cover_21071 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21073 : List EndpointRow := (rows_21069.map (prependEndpoint 11)) ++ (rows_21072.map (prependEndpoint 11))

private theorem edges_21073 :
    prefixPortTransitions 8 [] 0 1 1 0 4=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_21073 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 1 1 0 4 rows_21073 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 1 1 0 4
    [(11,1,0),(11,1,1)] (fun row => row∈rows_21073) edges_21073
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_21073
    intro row hRow
    have hMember : row∈rows_21069 := cover_21069 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_21073
    intro row hRow
    have hMember : row∈rows_21072 := cover_21072 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21074 : List EndpointRow := []

private theorem edges_21074 :
    prefixPortTransitions 0 [] 0 0 0 0 1=[] := by
  decide

private theorem cover_21074 :
    PlainNodeCoverage [0,10,10] [] 0 0 0 0 1 rows_21074 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 0 0 0 1
    [] (fun row => row∈rows_21074) edges_21074
  intro edge hEdge
  cases hEdge

private def rows_21075 : List EndpointRow := []

private theorem edges_21075 :
    prefixPortTransitions 0 [] 0 0 0 1 2=[] := by
  decide

private theorem cover_21075 :
    PlainNodeCoverage [0,10,10] [] 0 0 0 1 2 rows_21075 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 0 0 1 2
    [] (fun row => row∈rows_21075) edges_21075
  intro edge hEdge
  cases hEdge

private def rows_21076 : List EndpointRow := (rows_21074.map (prependEndpoint 0)) ++ (rows_21075.map (prependEndpoint 0))

private theorem edges_21076 :
    prefixPortTransitions 4 [] 1 1 0 0 2=[(0,0,0),(0,0,1)] := by
  decide

private theorem cover_21076 :
    PlainNodeCoverage [4,0,10,10] [] 1 1 0 0 2 rows_21076 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 1 0 0 2
    [(0,0,0),(0,0,1)] (fun row => row∈rows_21076) edges_21076
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈rows_21076
    intro row hRow
    have hMember : row∈rows_21074 := cover_21074 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈rows_21076
    intro row hRow
    have hMember : row∈rows_21075 := cover_21075 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21077 : List EndpointRow := (rows_3900.map (prependEndpoint 9)) ++ (rows_3901.map (prependEndpoint 9))

private theorem edges_21077 :
    prefixPortTransitions 10 [] 1 1 1 0 9=[(9,1,0),(9,1,1)] := by
  decide

private theorem cover_21077 :
    PlainNodeCoverage [10,10] [] 1 1 1 0 9 rows_21077 := by
  apply prefix_cons_cover_of_edges 10 [10] [] 1 1 1 0 9
    [(9,1,0),(9,1,1)] (fun row => row∈rows_21077) edges_21077
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10] [] 1 0 1 0 0 →
          prependEndpoint 9 row∈rows_21077
    intro row hRow
    have hMember : row∈rows_3900 := cover_3900 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10] [] 1 0 1 1 1 →
          prependEndpoint 9 row∈rows_21077
    intro row hRow
    have hMember : row∈rows_3901 := cover_3901 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21078 : List EndpointRow := (rows_21061.map (prependEndpoint 9)) ++ (rows_21077.map (prependEndpoint 14))

private theorem edges_21078 :
    prefixPortTransitions 0 [] 0 1 1 0 0=[(9,1,0),(14,1,0)] := by
  decide

private theorem cover_21078 :
    PlainNodeCoverage [0,10,10] [] 0 1 1 0 0 rows_21078 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 1 1 0 0
    [(9,1,0),(14,1,0)] (fun row => row∈rows_21078) edges_21078
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈rows_21078
    intro row hRow
    have hMember : row∈rows_21061 := cover_21061 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [10,10] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈rows_21078
    intro row hRow
    have hMember : row∈rows_21077 := cover_21077 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21079 : List EndpointRow := []

private theorem edges_21079 :
    prefixPortTransitions 0 [] 0 1 1 1 1=[] := by
  decide

private theorem cover_21079 :
    PlainNodeCoverage [0,10,10] [] 0 1 1 1 1 rows_21079 := by
  apply prefix_cons_cover_of_edges 0 [10,10] [] 0 1 1 1 1
    [] (fun row => row∈rows_21079) edges_21079
  intro edge hEdge
  cases hEdge

private def rows_21080 : List EndpointRow := (rows_21078.map (prependEndpoint 4)) ++ (rows_21079.map (prependEndpoint 4))

private theorem edges_21080 :
    prefixPortTransitions 4 [] 1 1 0 1 3=[(4,1,0),(4,1,1)] := by
  decide

private theorem cover_21080 :
    PlainNodeCoverage [4,0,10,10] [] 1 1 0 1 3 rows_21080 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 1 0 1 3
    [(4,1,0),(4,1,1)] (fun row => row∈rows_21080) edges_21080
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈rows_21080
    intro row hRow
    have hMember : row∈rows_21078 := cover_21078 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈rows_21080
    intro row hRow
    have hMember : row∈rows_21079 := cover_21079 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21081 : List EndpointRow := (rows_21076.map (prependEndpoint 16)) ++ (rows_21080.map (prependEndpoint 16))

private theorem edges_21081 :
    prefixPortTransitions 8 [] 0 1 1 1 5=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_21081 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 1 1 1 5 rows_21081 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 1 1 1 5
    [(16,0,0),(16,0,1)] (fun row => row∈rows_21081) edges_21081
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_21081
    intro row hRow
    have hMember : row∈rows_21076 := cover_21076 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_21081
    intro row hRow
    have hMember : row∈rows_21080 := cover_21080 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21082 : List EndpointRow := (rows_21073.map (prependEndpoint 6)) ++ (rows_21081.map (prependEndpoint 6))

private theorem edges_21082 :
    prefixPortTransitions 8 [] 1 0 0 1 4=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_21082 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 0 0 1 4 rows_21082 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 0 0 1 4
    [(6,1,0),(6,1,1)] (fun row => row∈rows_21082) edges_21082
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_21082
    intro row hRow
    have hMember : row∈rows_21073 := cover_21073 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_21082
    intro row hRow
    have hMember : row∈rows_21081 := cover_21081 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21083 : List EndpointRow := (rows_21066.map (prependEndpoint 11)) ++ (rows_21082.map (prependEndpoint 11))

private theorem edges_21083 :
    prefixPortTransitions 5 [] 1 0 1 0 2=[(11,0,0),(11,0,1)] := by
  decide

private theorem cover_21083 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 1 0 1 0 2 rows_21083 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 1 0 1 0 2
    [(11,0,0),(11,0,1)] (fun row => row∈rows_21083) edges_21083
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_21083
    intro row hRow
    have hMember : row∈rows_21066 := cover_21066 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_21083
    intro row hRow
    have hMember : row∈rows_21082 := cover_21082 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21084 : List EndpointRow := (rows_21058.map (prependEndpoint 0)) ++ (rows_21059.map (prependEndpoint 0))

private theorem edges_21084 :
    prefixPortTransitions 4 [] 0 0 0 0 3=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_21084 :
    PlainNodeCoverage [4,0,10,10] [] 0 0 0 0 3 rows_21084 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 0 0 0 3
    [(0,1,0),(0,1,1)] (fun row => row∈rows_21084) edges_21084
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 1 0 1 →
          prependEndpoint 0 row∈rows_21084
    intro row hRow
    have hMember : row∈rows_21058 := cover_21058 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 1 1 2 →
          prependEndpoint 0 row∈rows_21084
    intro row hRow
    have hMember : row∈rows_21059 := cover_21059 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21085 : List EndpointRow := (rows_21062.map (prependEndpoint 5)) ++ (rows_21063.map (prependEndpoint 5))

private theorem edges_21085 :
    prefixPortTransitions 4 [] 0 0 0 1 4=[(5,0,0),(5,0,1)] := by
  decide

private theorem cover_21085 :
    PlainNodeCoverage [4,0,10,10] [] 0 0 0 1 4 rows_21085 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 0 0 1 4
    [(5,0,0),(5,0,1)] (fun row => row∈rows_21085) edges_21085
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 0 0 0 →
          prependEndpoint 5 row∈rows_21085
    intro row hRow
    have hMember : row∈rows_21062 := cover_21062 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 0 1 1 →
          prependEndpoint 5 row∈rows_21085
    intro row hRow
    have hMember : row∈rows_21063 := cover_21063 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21086 : List EndpointRow := (rows_21084.map (prependEndpoint 1)) ++ (rows_21085.map (prependEndpoint 1))

private theorem edges_21086 :
    prefixPortTransitions 8 [] 1 0 0 0 5=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_21086 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 0 0 0 5 rows_21086 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 0 0 0 5
    [(1,0,0),(1,0,1)] (fun row => row∈rows_21086) edges_21086
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_21086
    intro row hRow
    have hMember : row∈rows_21084 := cover_21084 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_21086
    intro row hRow
    have hMember : row∈rows_21085 := cover_21085 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21087 : List EndpointRow := (rows_21049.map (prependEndpoint 10)) ++ (rows_21050.map (prependEndpoint 10))

private theorem edges_21087 :
    prefixPortTransitions 4 [] 0 1 1 0 2=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_21087 :
    PlainNodeCoverage [4,0,10,10] [] 0 1 1 0 2 rows_21087 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 1 1 0 2
    [(10,1,0),(10,1,1)] (fun row => row∈rows_21087) edges_21087
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 1 0 1 →
          prependEndpoint 10 row∈rows_21087
    intro row hRow
    have hMember : row∈rows_21049 := cover_21049 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 1 1 2 →
          prependEndpoint 10 row∈rows_21087
    intro row hRow
    have hMember : row∈rows_21050 := cover_21050 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21088 : List EndpointRow := (rows_21054.map (prependEndpoint 15)) ++ (rows_21055.map (prependEndpoint 15))

private theorem edges_21088 :
    prefixPortTransitions 4 [] 0 1 1 1 3=[(15,0,0),(15,0,1)] := by
  decide

private theorem cover_21088 :
    PlainNodeCoverage [4,0,10,10] [] 0 1 1 1 3 rows_21088 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 0 1 1 1 3
    [(15,0,0),(15,0,1)] (fun row => row∈rows_21088) edges_21088
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 0 0 0 →
          prependEndpoint 15 row∈rows_21088
    intro row hRow
    have hMember : row∈rows_21054 := cover_21054 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 0 1 1 →
          prependEndpoint 15 row∈rows_21088
    intro row hRow
    have hMember : row∈rows_21055 := cover_21055 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21089 : List EndpointRow := (rows_21087.map (prependEndpoint 5)) ++ (rows_21088.map (prependEndpoint 5))

private theorem edges_21089 :
    prefixPortTransitions 8 [] 1 0 0 1 6=[(5,1,0),(5,1,1)] := by
  decide

private theorem cover_21089 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 0 0 1 6 rows_21089 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 0 0 1 6
    [(5,1,0),(5,1,1)] (fun row => row∈rows_21089) edges_21089
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_21089
    intro row hRow
    have hMember : row∈rows_21087 := cover_21087 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_21089
    intro row hRow
    have hMember : row∈rows_21088 := cover_21088 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21090 : List EndpointRow := (rows_21086.map (prependEndpoint 12)) ++ (rows_21089.map (prependEndpoint 12))

private theorem edges_21090 :
    prefixPortTransitions 8 [] 1 1 1 0 2=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_21090 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 1 1 0 2 rows_21090 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 1 1 0 2
    [(12,0,0),(12,0,1)] (fun row => row∈rows_21090) edges_21090
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_21090
    intro row hRow
    have hMember : row∈rows_21086 := cover_21086 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_21090
    intro row hRow
    have hMember : row∈rows_21089 := cover_21089 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21091 : List EndpointRow := (rows_21074.map (prependEndpoint 0)) ++ (rows_21075.map (prependEndpoint 0))

private theorem edges_21091 :
    prefixPortTransitions 4 [] 1 0 0 0 3=[(0,0,0),(0,0,1)] := by
  decide

private theorem cover_21091 :
    PlainNodeCoverage [4,0,10,10] [] 1 0 0 0 3 rows_21091 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 0 0 0 3
    [(0,0,0),(0,0,1)] (fun row => row∈rows_21091) edges_21091
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈rows_21091
    intro row hRow
    have hMember : row∈rows_21074 := cover_21074 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈rows_21091
    intro row hRow
    have hMember : row∈rows_21075 := cover_21075 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21092 : List EndpointRow := (rows_21078.map (prependEndpoint 4)) ++ (rows_21079.map (prependEndpoint 4))

private theorem edges_21092 :
    prefixPortTransitions 4 [] 1 0 0 1 4=[(4,1,0),(4,1,1)] := by
  decide

private theorem cover_21092 :
    PlainNodeCoverage [4,0,10,10] [] 1 0 0 1 4 rows_21092 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 0 0 1 4
    [(4,1,0),(4,1,1)] (fun row => row∈rows_21092) edges_21092
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈rows_21092
    intro row hRow
    have hMember : row∈rows_21078 := cover_21078 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈rows_21092
    intro row hRow
    have hMember : row∈rows_21079 := cover_21079 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21093 : List EndpointRow := (rows_21091.map (prependEndpoint 11)) ++ (rows_21092.map (prependEndpoint 11))

private theorem edges_21093 :
    prefixPortTransitions 8 [] 1 1 1 0 4=[(11,0,0),(11,0,1)] := by
  decide

private theorem cover_21093 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 1 1 0 4 rows_21093 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 1 1 0 4
    [(11,0,0),(11,0,1)] (fun row => row∈rows_21093) edges_21093
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_21093
    intro row hRow
    have hMember : row∈rows_21091 := cover_21091 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_21093
    intro row hRow
    have hMember : row∈rows_21092 := cover_21092 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21094 : List EndpointRow := (rows_21067.map (prependEndpoint 10)) ++ (rows_21068.map (prependEndpoint 10))

private theorem edges_21094 :
    prefixPortTransitions 4 [] 1 1 1 0 2=[(10,0,0),(10,0,1)] := by
  decide

private theorem cover_21094 :
    PlainNodeCoverage [4,0,10,10] [] 1 1 1 0 2 rows_21094 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 1 1 0 2
    [(10,0,0),(10,0,1)] (fun row => row∈rows_21094) edges_21094
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈rows_21094
    intro row hRow
    have hMember : row∈rows_21067 := cover_21067 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈rows_21094
    intro row hRow
    have hMember : row∈rows_21068 := cover_21068 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21095 : List EndpointRow := (rows_21070.map (prependEndpoint 14)) ++ (rows_21071.map (prependEndpoint 14))

private theorem edges_21095 :
    prefixPortTransitions 4 [] 1 1 1 1 3=[(14,1,0),(14,1,1)] := by
  decide

private theorem cover_21095 :
    PlainNodeCoverage [4,0,10,10] [] 1 1 1 1 3 rows_21095 := by
  apply prefix_cons_cover_of_edges 4 [0,10,10] [] 1 1 1 1 3
    [(14,1,0),(14,1,1)] (fun row => row∈rows_21095) edges_21095
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈rows_21095
    intro row hRow
    have hMember : row∈rows_21070 := cover_21070 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [0,10,10] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈rows_21095
    intro row hRow
    have hMember : row∈rows_21071 := cover_21071 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21096 : List EndpointRow := (rows_21094.map (prependEndpoint 15)) ++ (rows_21095.map (prependEndpoint 15))

private theorem edges_21096 :
    prefixPortTransitions 8 [] 1 1 1 1 5=[(15,1,0),(15,1,1)] := by
  decide

private theorem cover_21096 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 1 1 1 5 rows_21096 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 1 1 1 5
    [(15,1,0),(15,1,1)] (fun row => row∈rows_21096) edges_21096
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_21096
    intro row hRow
    have hMember : row∈rows_21094 := cover_21094 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_21096
    intro row hRow
    have hMember : row∈rows_21095 := cover_21095 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21097 : List EndpointRow := (rows_21093.map (prependEndpoint 16)) ++ (rows_21096.map (prependEndpoint 16))

private theorem edges_21097 :
    prefixPortTransitions 8 [] 1 1 1 1 3=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_21097 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 1 1 1 3 rows_21097 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 1 1 1 3
    [(16,1,0),(16,1,1)] (fun row => row∈rows_21097) edges_21097
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_21097
    intro row hRow
    have hMember : row∈rows_21093 := cover_21093 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_21097
    intro row hRow
    have hMember : row∈rows_21096 := cover_21096 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21098 : List EndpointRow := (rows_21090.map (prependEndpoint 15)) ++ (rows_21097.map (prependEndpoint 15))

private theorem edges_21098 :
    prefixPortTransitions 5 [] 1 0 1 1 3=[(15,1,0),(15,1,1)] := by
  decide

private theorem cover_21098 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 1 0 1 1 3 rows_21098 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 1 0 1 1 3
    [(15,1,0),(15,1,1)] (fun row => row∈rows_21098) edges_21098
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_21098
    intro row hRow
    have hMember : row∈rows_21090 := cover_21090 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_21098
    intro row hRow
    have hMember : row∈rows_21097 := cover_21097 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21099 : List EndpointRow := (rows_21083.map (prependEndpoint 10)) ++ (rows_21098.map (prependEndpoint 10))

private theorem edges_21099 :
    prefixPortTransitions 8 [] 1 0 1 0 6=[(10,1,0),(10,1,1)] := by
  decide

private theorem cover_21099 :
    PlainNodeCoverage [8,5,8,8,4,0,10,10] [] 1 0 1 0 6 rows_21099 := by
  apply prefix_cons_cover_of_edges 8 [5,8,8,4,0,10,10] [] 1 0 1 0 6
    [(10,1,0),(10,1,1)] (fun row => row∈rows_21099) edges_21099
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈rows_21099
    intro row hRow
    have hMember : row∈rows_21083 := cover_21083 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈rows_21099
    intro row hRow
    have hMember : row∈rows_21098 := cover_21098 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21100 : List EndpointRow := (rows_21069.map (prependEndpoint 11)) ++ (rows_21072.map (prependEndpoint 11))

private theorem edges_21100 :
    prefixPortTransitions 8 [] 0 0 1 0 5=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_21100 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 0 1 0 5 rows_21100 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 0 1 0 5
    [(11,1,0),(11,1,1)] (fun row => row∈rows_21100) edges_21100
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_21100
    intro row hRow
    have hMember : row∈rows_21069 := cover_21069 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_21100
    intro row hRow
    have hMember : row∈rows_21072 := cover_21072 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21101 : List EndpointRow := (rows_21076.map (prependEndpoint 16)) ++ (rows_21080.map (prependEndpoint 16))

private theorem edges_21101 :
    prefixPortTransitions 8 [] 0 0 1 1 6=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_21101 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 0 1 1 6 rows_21101 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 0 1 1 6
    [(16,0,0),(16,0,1)] (fun row => row∈rows_21101) edges_21101
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_21101
    intro row hRow
    have hMember : row∈rows_21076 := cover_21076 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_21101
    intro row hRow
    have hMember : row∈rows_21080 := cover_21080 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21102 : List EndpointRow := (rows_21100.map (prependEndpoint 2)) ++ (rows_21101.map (prependEndpoint 2))

private theorem edges_21102 :
    prefixPortTransitions 8 [] 0 0 0 0 3=[(2,1,0),(2,1,1)] := by
  decide

private theorem cover_21102 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 0 0 0 3 rows_21102 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 0 0 0 3
    [(2,1,0),(2,1,1)] (fun row => row∈rows_21102) edges_21102
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_21102
    intro row hRow
    have hMember : row∈rows_21100 := cover_21100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_21102
    intro row hRow
    have hMember : row∈rows_21101 := cover_21101 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21103 : List EndpointRow := (rows_21051.map (prependEndpoint 1)) ++ (rows_21056.map (prependEndpoint 1))

private theorem edges_21103 :
    prefixPortTransitions 8 [] 0 1 0 0 4=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_21103 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 1 0 0 4 rows_21103 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 1 0 0 4
    [(1,1,0),(1,1,1)] (fun row => row∈rows_21103) edges_21103
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_21103
    intro row hRow
    have hMember : row∈rows_21051 := cover_21051 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_21103
    intro row hRow
    have hMember : row∈rows_21056 := cover_21056 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21104 : List EndpointRow := (rows_21060.map (prependEndpoint 6)) ++ (rows_21064.map (prependEndpoint 6))

private theorem edges_21104 :
    prefixPortTransitions 8 [] 0 1 0 1 5=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_21104 :
    PlainNodeCoverage [8,4,0,10,10] [] 0 1 0 1 5 rows_21104 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 0 1 0 1 5
    [(6,0,0),(6,0,1)] (fun row => row∈rows_21104) edges_21104
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_21104
    intro row hRow
    have hMember : row∈rows_21060 := cover_21060 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_21104
    intro row hRow
    have hMember : row∈rows_21064 := cover_21064 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21105 : List EndpointRow := (rows_21103.map (prependEndpoint 7)) ++ (rows_21104.map (prependEndpoint 7))

private theorem edges_21105 :
    prefixPortTransitions 8 [] 0 0 0 1 4=[(7,0,0),(7,0,1)] := by
  decide

private theorem cover_21105 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 0 0 1 4 rows_21105 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 0 0 1 4
    [(7,0,0),(7,0,1)] (fun row => row∈rows_21105) edges_21105
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_21105
    intro row hRow
    have hMember : row∈rows_21103 := cover_21103 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_21105
    intro row hRow
    have hMember : row∈rows_21104 := cover_21104 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21106 : List EndpointRow := (rows_21102.map (prependEndpoint 1)) ++ (rows_21105.map (prependEndpoint 1))

private theorem edges_21106 :
    prefixPortTransitions 5 [] 1 1 0 0 1=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_21106 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 1 1 0 0 1 rows_21106 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 1 1 0 0 1
    [(1,0,0),(1,0,1)] (fun row => row∈rows_21106) edges_21106
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_21106
    intro row hRow
    have hMember : row∈rows_21102 := cover_21102 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_21106
    intro row hRow
    have hMember : row∈rows_21105 := cover_21105 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21107 : List EndpointRow := (rows_21091.map (prependEndpoint 11)) ++ (rows_21092.map (prependEndpoint 11))

private theorem edges_21107 :
    prefixPortTransitions 8 [] 1 0 1 0 5=[(11,0,0),(11,0,1)] := by
  decide

private theorem cover_21107 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 0 1 0 5 rows_21107 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 0 1 0 5
    [(11,0,0),(11,0,1)] (fun row => row∈rows_21107) edges_21107
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 0 0 3 →
          prependEndpoint 11 row∈rows_21107
    intro row hRow
    have hMember : row∈rows_21091 := cover_21091 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 0 0 1 4 →
          prependEndpoint 11 row∈rows_21107
    intro row hRow
    have hMember : row∈rows_21092 := cover_21092 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21108 : List EndpointRow := (rows_21094.map (prependEndpoint 15)) ++ (rows_21095.map (prependEndpoint 15))

private theorem edges_21108 :
    prefixPortTransitions 8 [] 1 0 1 1 6=[(15,1,0),(15,1,1)] := by
  decide

private theorem cover_21108 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 0 1 1 6 rows_21108 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 0 1 1 6
    [(15,1,0),(15,1,1)] (fun row => row∈rows_21108) edges_21108
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 1 0 2 →
          prependEndpoint 15 row∈rows_21108
    intro row hRow
    have hMember : row∈rows_21094 := cover_21094 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 1 1 1 1 3 →
          prependEndpoint 15 row∈rows_21108
    intro row hRow
    have hMember : row∈rows_21095 := cover_21095 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21109 : List EndpointRow := (rows_21107.map (prependEndpoint 12)) ++ (rows_21108.map (prependEndpoint 12))

private theorem edges_21109 :
    prefixPortTransitions 8 [] 0 1 1 0 2=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21109 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 1 1 0 2 rows_21109 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 1 1 0 2
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21109) edges_21109
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_21109
    intro row hRow
    have hMember : row∈rows_21107 := cover_21107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_21109
    intro row hRow
    have hMember : row∈rows_21108 := cover_21108 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21110 : List EndpointRow := (rows_21084.map (prependEndpoint 1)) ++ (rows_21085.map (prependEndpoint 1))

private theorem edges_21110 :
    prefixPortTransitions 8 [] 1 1 0 0 4=[(1,0,0),(1,0,1)] := by
  decide

private theorem cover_21110 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 1 0 0 4 rows_21110 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 1 0 0 4
    [(1,0,0),(1,0,1)] (fun row => row∈rows_21110) edges_21110
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 0 0 3 →
          prependEndpoint 1 row∈rows_21110
    intro row hRow
    have hMember : row∈rows_21084 := cover_21084 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 0 0 1 4 →
          prependEndpoint 1 row∈rows_21110
    intro row hRow
    have hMember : row∈rows_21085 := cover_21085 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21111 : List EndpointRow := (rows_21087.map (prependEndpoint 5)) ++ (rows_21088.map (prependEndpoint 5))

private theorem edges_21111 :
    prefixPortTransitions 8 [] 1 1 0 1 5=[(5,1,0),(5,1,1)] := by
  decide

private theorem cover_21111 :
    PlainNodeCoverage [8,4,0,10,10] [] 1 1 0 1 5 rows_21111 := by
  apply prefix_cons_cover_of_edges 8 [4,0,10,10] [] 1 1 0 1 5
    [(5,1,0),(5,1,1)] (fun row => row∈rows_21111) edges_21111
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_21111
    intro row hRow
    have hMember : row∈rows_21087 := cover_21087 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [4,0,10,10] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_21111
    intro row hRow
    have hMember : row∈rows_21088 := cover_21088 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21112 : List EndpointRow := (rows_21110.map (prependEndpoint 17)) ++ (rows_21111.map (prependEndpoint 17))

private theorem edges_21112 :
    prefixPortTransitions 8 [] 0 1 1 1 3=[(17,0,0),(17,0,1)] := by
  decide

private theorem cover_21112 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 1 1 1 3 rows_21112 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 1 1 1 3
    [(17,0,0),(17,0,1)] (fun row => row∈rows_21112) edges_21112
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_21112
    intro row hRow
    have hMember : row∈rows_21110 := cover_21110 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_21112
    intro row hRow
    have hMember : row∈rows_21111 := cover_21111 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21113 : List EndpointRow := (rows_21109.map (prependEndpoint 5)) ++ (rows_21112.map (prependEndpoint 5))

private theorem edges_21113 :
    prefixPortTransitions 5 [] 1 1 0 1 2=[(5,1,0),(5,1,1)] := by
  decide

private theorem cover_21113 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 1 1 0 1 2 rows_21113 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 1 1 0 1 2
    [(5,1,0),(5,1,1)] (fun row => row∈rows_21113) edges_21113
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 1 1 0 2 →
          prependEndpoint 5 row∈rows_21113
    intro row hRow
    have hMember : row∈rows_21109 := cover_21109 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 1 1 1 3 →
          prependEndpoint 5 row∈rows_21113
    intro row hRow
    have hMember : row∈rows_21112 := cover_21112 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21114 : List EndpointRow := (rows_21106.map (prependEndpoint 15)) ++ (rows_21113.map (prependEndpoint 15))

private theorem edges_21114 :
    prefixPortTransitions 8 [] 1 0 1 1 7=[(15,0,0),(15,0,1)] := by
  decide

private theorem cover_21114 :
    PlainNodeCoverage [8,5,8,8,4,0,10,10] [] 1 0 1 1 7 rows_21114 := by
  apply prefix_cons_cover_of_edges 8 [5,8,8,4,0,10,10] [] 1 0 1 1 7
    [(15,0,0),(15,0,1)] (fun row => row∈rows_21114) edges_21114
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈rows_21114
    intro row hRow
    have hMember : row∈rows_21106 := cover_21106 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈rows_21114
    intro row hRow
    have hMember : row∈rows_21113 := cover_21113 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21115 : List EndpointRow := (rows_21099.map (prependEndpoint 12)) ++ (rows_21114.map (prependEndpoint 12))

private theorem edges_21115 :
    prefixPortTransitions 12 [] 1 0 1 0 6=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21115 :
    PlainNodeCoverage [12,8,5,8,8,4,0,10,10] [] 1 0 1 0 6 rows_21115 := by
  apply prefix_cons_cover_of_edges 12 [8,5,8,8,4,0,10,10] [] 1 0 1 0 6
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21115) edges_21115
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,5,8,8,4,0,10,10] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_21115
    intro row hRow
    have hMember : row∈rows_21099 := cover_21099 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,5,8,8,4,0,10,10] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_21115
    intro row hRow
    have hMember : row∈rows_21114 := cover_21114 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21116 : List EndpointRow := (rows_21086.map (prependEndpoint 12)) ++ (rows_21089.map (prependEndpoint 12))

private theorem edges_21116 :
    prefixPortTransitions 8 [] 1 0 1 0 3=[(12,0,0),(12,0,1)] := by
  decide

private theorem cover_21116 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 0 1 0 3 rows_21116 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 0 1 0 3
    [(12,0,0),(12,0,1)] (fun row => row∈rows_21116) edges_21116
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 0 0 5 →
          prependEndpoint 12 row∈rows_21116
    intro row hRow
    have hMember : row∈rows_21086 := cover_21086 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 0 1 6 →
          prependEndpoint 12 row∈rows_21116
    intro row hRow
    have hMember : row∈rows_21089 := cover_21089 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21117 : List EndpointRow := (rows_21093.map (prependEndpoint 16)) ++ (rows_21096.map (prependEndpoint 16))

private theorem edges_21117 :
    prefixPortTransitions 8 [] 1 0 1 1 4=[(16,1,0),(16,1,1)] := by
  decide

private theorem cover_21117 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 0 1 1 4 rows_21117 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 0 1 1 4
    [(16,1,0),(16,1,1)] (fun row => row∈rows_21117) edges_21117
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 1 0 4 →
          prependEndpoint 16 row∈rows_21117
    intro row hRow
    have hMember : row∈rows_21093 := cover_21093 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 1 1 5 →
          prependEndpoint 16 row∈rows_21117
    intro row hRow
    have hMember : row∈rows_21096 := cover_21096 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21118 : List EndpointRow := (rows_21116.map (prependEndpoint 11)) ++ (rows_21117.map (prependEndpoint 11))

private theorem edges_21118 :
    prefixPortTransitions 5 [] 0 0 1 0 2=[(11,1,0),(11,1,1)] := by
  decide

private theorem cover_21118 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 0 0 1 0 2 rows_21118 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 0 0 1 0 2
    [(11,1,0),(11,1,1)] (fun row => row∈rows_21118) edges_21118
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 0 1 0 3 →
          prependEndpoint 11 row∈rows_21118
    intro row hRow
    have hMember : row∈rows_21116 := cover_21116 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 0 1 1 4 →
          prependEndpoint 11 row∈rows_21118
    intro row hRow
    have hMember : row∈rows_21117 := cover_21117 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21119 : List EndpointRow := (rows_21057.map (prependEndpoint 2)) ++ (rows_21065.map (prependEndpoint 2))

private theorem edges_21119 :
    prefixPortTransitions 8 [] 1 1 0 0 2=[(2,0,0),(2,0,1)] := by
  decide

private theorem cover_21119 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 1 0 0 2 rows_21119 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 1 0 0 2
    [(2,0,0),(2,0,1)] (fun row => row∈rows_21119) edges_21119
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 0 0 5 →
          prependEndpoint 2 row∈rows_21119
    intro row hRow
    have hMember : row∈rows_21057 := cover_21057 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 0 1 6 →
          prependEndpoint 2 row∈rows_21119
    intro row hRow
    have hMember : row∈rows_21065 := cover_21065 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21120 : List EndpointRow := (rows_21073.map (prependEndpoint 6)) ++ (rows_21081.map (prependEndpoint 6))

private theorem edges_21120 :
    prefixPortTransitions 8 [] 1 1 0 1 3=[(6,1,0),(6,1,1)] := by
  decide

private theorem cover_21120 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 1 1 0 1 3 rows_21120 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 1 1 0 1 3
    [(6,1,0),(6,1,1)] (fun row => row∈rows_21120) edges_21120
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 1 0 4 →
          prependEndpoint 6 row∈rows_21120
    intro row hRow
    have hMember : row∈rows_21073 := cover_21073 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 1 1 5 →
          prependEndpoint 6 row∈rows_21120
    intro row hRow
    have hMember : row∈rows_21081 := cover_21081 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21121 : List EndpointRow := (rows_21119.map (prependEndpoint 16)) ++ (rows_21120.map (prependEndpoint 16))

private theorem edges_21121 :
    prefixPortTransitions 5 [] 0 0 1 1 3=[(16,0,0),(16,0,1)] := by
  decide

private theorem cover_21121 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 0 0 1 1 3 rows_21121 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 0 0 1 1 3
    [(16,0,0),(16,0,1)] (fun row => row∈rows_21121) edges_21121
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 1 0 0 2 →
          prependEndpoint 16 row∈rows_21121
    intro row hRow
    have hMember : row∈rows_21119 := cover_21119 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 1 1 0 1 3 →
          prependEndpoint 16 row∈rows_21121
    intro row hRow
    have hMember : row∈rows_21120 := cover_21120 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21122 : List EndpointRow := (rows_21118.map (prependEndpoint 0)) ++ (rows_21121.map (prependEndpoint 0))

private theorem edges_21122 :
    prefixPortTransitions 8 [] 1 1 0 0 5=[(0,1,0),(0,1,1)] := by
  decide

private theorem cover_21122 :
    PlainNodeCoverage [8,5,8,8,4,0,10,10] [] 1 1 0 0 5 rows_21122 := by
  apply prefix_cons_cover_of_edges 8 [5,8,8,4,0,10,10] [] 1 1 0 0 5
    [(0,1,0),(0,1,1)] (fun row => row∈rows_21122) edges_21122
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 0 0 1 0 2 →
          prependEndpoint 0 row∈rows_21122
    intro row hRow
    have hMember : row∈rows_21118 := cover_21118 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 0 0 1 1 3 →
          prependEndpoint 0 row∈rows_21122
    intro row hRow
    have hMember : row∈rows_21121 := cover_21121 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21123 : List EndpointRow := (rows_21107.map (prependEndpoint 12)) ++ (rows_21108.map (prependEndpoint 12))

private theorem edges_21123 :
    prefixPortTransitions 8 [] 0 0 1 0 3=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21123 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 0 1 0 3 rows_21123 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 0 1 0 3
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21123) edges_21123
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 1 0 5 →
          prependEndpoint 12 row∈rows_21123
    intro row hRow
    have hMember : row∈rows_21107 := cover_21107 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 0 1 1 6 →
          prependEndpoint 12 row∈rows_21123
    intro row hRow
    have hMember : row∈rows_21108 := cover_21108 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21124 : List EndpointRow := (rows_21110.map (prependEndpoint 17)) ++ (rows_21111.map (prependEndpoint 17))

private theorem edges_21124 :
    prefixPortTransitions 8 [] 0 0 1 1 4=[(17,0,0),(17,0,1)] := by
  decide

private theorem cover_21124 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 0 1 1 4 rows_21124 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 0 1 1 4
    [(17,0,0),(17,0,1)] (fun row => row∈rows_21124) edges_21124
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 0 0 4 →
          prependEndpoint 17 row∈rows_21124
    intro row hRow
    have hMember : row∈rows_21110 := cover_21110 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 1 1 0 1 5 →
          prependEndpoint 17 row∈rows_21124
    intro row hRow
    have hMember : row∈rows_21111 := cover_21111 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21125 : List EndpointRow := (rows_21123.map (prependEndpoint 1)) ++ (rows_21124.map (prependEndpoint 1))

private theorem edges_21125 :
    prefixPortTransitions 5 [] 0 1 0 0 1=[(1,1,0),(1,1,1)] := by
  decide

private theorem cover_21125 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 0 1 0 0 1 rows_21125 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 0 1 0 0 1
    [(1,1,0),(1,1,1)] (fun row => row∈rows_21125) edges_21125
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 0 1 0 3 →
          prependEndpoint 1 row∈rows_21125
    intro row hRow
    have hMember : row∈rows_21123 := cover_21123 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 0 1 1 4 →
          prependEndpoint 1 row∈rows_21125
    intro row hRow
    have hMember : row∈rows_21124 := cover_21124 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21126 : List EndpointRow := (rows_21100.map (prependEndpoint 2)) ++ (rows_21101.map (prependEndpoint 2))

private theorem edges_21126 :
    prefixPortTransitions 8 [] 0 1 0 0 2=[(2,1,0),(2,1,1)] := by
  decide

private theorem cover_21126 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 1 0 0 2 rows_21126 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 1 0 0 2
    [(2,1,0),(2,1,1)] (fun row => row∈rows_21126) edges_21126
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 1 0 5 →
          prependEndpoint 2 row∈rows_21126
    intro row hRow
    have hMember : row∈rows_21100 := cover_21100 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 0 1 1 6 →
          prependEndpoint 2 row∈rows_21126
    intro row hRow
    have hMember : row∈rows_21101 := cover_21101 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21127 : List EndpointRow := (rows_21103.map (prependEndpoint 7)) ++ (rows_21104.map (prependEndpoint 7))

private theorem edges_21127 :
    prefixPortTransitions 8 [] 0 1 0 1 3=[(7,0,0),(7,0,1)] := by
  decide

private theorem cover_21127 :
    PlainNodeCoverage [8,8,4,0,10,10] [] 0 1 0 1 3 rows_21127 := by
  apply prefix_cons_cover_of_edges 8 [8,4,0,10,10] [] 0 1 0 1 3
    [(7,0,0),(7,0,1)] (fun row => row∈rows_21127) edges_21127
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 0 0 4 →
          prependEndpoint 7 row∈rows_21127
    intro row hRow
    have hMember : row∈rows_21103 := cover_21103 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,4,0,10,10] [] 0 1 0 1 5 →
          prependEndpoint 7 row∈rows_21127
    intro row hRow
    have hMember : row∈rows_21104 := cover_21104 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21128 : List EndpointRow := (rows_21126.map (prependEndpoint 6)) ++ (rows_21127.map (prependEndpoint 6))

private theorem edges_21128 :
    prefixPortTransitions 5 [] 0 1 0 1 2=[(6,0,0),(6,0,1)] := by
  decide

private theorem cover_21128 :
    PlainNodeCoverage [5,8,8,4,0,10,10] [] 0 1 0 1 2 rows_21128 := by
  apply prefix_cons_cover_of_edges 5 [8,8,4,0,10,10] [] 0 1 0 1 2
    [(6,0,0),(6,0,1)] (fun row => row∈rows_21128) edges_21128
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 1 0 0 2 →
          prependEndpoint 6 row∈rows_21128
    intro row hRow
    have hMember : row∈rows_21126 := cover_21126 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,8,4,0,10,10] [] 0 1 0 1 3 →
          prependEndpoint 6 row∈rows_21128
    intro row hRow
    have hMember : row∈rows_21127 := cover_21127 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21129 : List EndpointRow := (rows_21125.map (prependEndpoint 5)) ++ (rows_21128.map (prependEndpoint 5))

private theorem edges_21129 :
    prefixPortTransitions 8 [] 1 1 0 1 6=[(5,0,0),(5,0,1)] := by
  decide

private theorem cover_21129 :
    PlainNodeCoverage [8,5,8,8,4,0,10,10] [] 1 1 0 1 6 rows_21129 := by
  apply prefix_cons_cover_of_edges 8 [5,8,8,4,0,10,10] [] 1 1 0 1 6
    [(5,0,0),(5,0,1)] (fun row => row∈rows_21129) edges_21129
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 0 1 0 0 1 →
          prependEndpoint 5 row∈rows_21129
    intro row hRow
    have hMember : row∈rows_21125 := cover_21125 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [5,8,8,4,0,10,10] [] 0 1 0 1 2 →
          prependEndpoint 5 row∈rows_21129
    intro row hRow
    have hMember : row∈rows_21128 := cover_21128 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21130 : List EndpointRow := (rows_21122.map (prependEndpoint 17)) ++ (rows_21129.map (prependEndpoint 17))

private theorem edges_21130 :
    prefixPortTransitions 12 [] 1 0 1 1 7=[(17,0,0),(17,0,1)] := by
  decide

private theorem cover_21130 :
    PlainNodeCoverage [12,8,5,8,8,4,0,10,10] [] 1 0 1 1 7 rows_21130 := by
  apply prefix_cons_cover_of_edges 12 [8,5,8,8,4,0,10,10] [] 1 0 1 1 7
    [(17,0,0),(17,0,1)] (fun row => row∈rows_21130) edges_21130
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,5,8,8,4,0,10,10] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈rows_21130
    intro row hRow
    have hMember : row∈rows_21122 := cover_21122 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [8,5,8,8,4,0,10,10] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈rows_21130
    intro row hRow
    have hMember : row∈rows_21129 := cover_21129 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

private def rows_21131 : List EndpointRow := (rows_21115.map (prependEndpoint 12)) ++ (rows_21130.map (prependEndpoint 12))

private theorem edges_21131 :
    prefixPortTransitions 10 [] 1 0 1 0 4=[(12,1,0),(12,1,1)] := by
  decide

private theorem cover_21131 :
    PlainNodeCoverage [10,12,8,5,8,8,4,0,10,10] [] 1 0 1 0 4 rows_21131 := by
  apply prefix_cons_cover_of_edges 10 [12,8,5,8,8,4,0,10,10] [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun row => row∈rows_21131) edges_21131
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,8,5,8,8,4,0,10,10] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈rows_21131
    intro row hRow
    have hMember : row∈rows_21115 := cover_21115 row hRow
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨row,hMember,rfl⟩))
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,8,5,8,8,4,0,10,10] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈rows_21131
    intro row hRow
    have hMember : row∈rows_21130 := cover_21130 row hRow
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨row,hMember,rfl⟩))

def query4579Rows : List EndpointRow := rows_21131

theorem query4579_plain_cover :
    PlainNodeCoverage query4579Target [] 1 0 1 0 4 query4579Rows :=
  cover_21131

theorem query4579_terminal_filter_exact :
    query4579Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)=
      query4579Alternatives := by
  decide

theorem query4579_terminal_row_mem
    (row : EndpointRow)
    (hRow : row∈prefixPreimagesWithPorts query4579Target [] 1 0 1 0 4)
    (hCheck : terminal16ExactPrefixPossible row.1 4 row.2.1=true) :
    row∈query4579Alternatives := by
  have hFinite : row∈query4579Rows := query4579_plain_cover row hRow
  have hFiltered : row∈query4579Rows.filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hFinite,hCheck⟩
  rw [query4579_terminal_filter_exact] at hFiltered
  exact hFiltered

#print axioms cover_302
#print axioms cover_305
#print axioms cover_307
#print axioms edges_3900
#print axioms cover_3900
#print axioms edges_3901
#print axioms cover_3901
#print axioms edges_3915
#print axioms cover_3915
#print axioms edges_3916
#print axioms cover_3916
#print axioms edges_4870
#print axioms cover_4870
#print axioms edges_4871
#print axioms cover_4871
#print axioms edges_21049
#print axioms cover_21049
#print axioms edges_21050
#print axioms cover_21050
#print axioms edges_21051
#print axioms cover_21051
#print axioms edges_21052
#print axioms cover_21052
#print axioms edges_21053
#print axioms cover_21053
#print axioms edges_21054
#print axioms cover_21054
#print axioms edges_21055
#print axioms cover_21055
#print axioms edges_21056
#print axioms cover_21056
#print axioms edges_21057
#print axioms cover_21057
#print axioms edges_21058
#print axioms cover_21058
#print axioms edges_21059
#print axioms cover_21059
#print axioms edges_21060
#print axioms cover_21060
#print axioms edges_21061
#print axioms cover_21061
#print axioms edges_21062
#print axioms cover_21062
#print axioms edges_21063
#print axioms cover_21063
#print axioms edges_21064
#print axioms cover_21064
#print axioms edges_21065
#print axioms cover_21065
#print axioms edges_21066
#print axioms cover_21066
#print axioms edges_21067
#print axioms cover_21067
#print axioms edges_21068
#print axioms cover_21068
#print axioms edges_21069
#print axioms cover_21069
#print axioms edges_21070
#print axioms cover_21070
#print axioms edges_21071
#print axioms cover_21071
#print axioms edges_21072
#print axioms cover_21072
#print axioms edges_21073
#print axioms cover_21073
#print axioms edges_21074
#print axioms cover_21074
#print axioms edges_21075
#print axioms cover_21075
#print axioms edges_21076
#print axioms cover_21076
#print axioms edges_21077
#print axioms cover_21077
#print axioms edges_21078
#print axioms cover_21078
#print axioms edges_21079
#print axioms cover_21079
#print axioms edges_21080
#print axioms cover_21080
#print axioms edges_21081
#print axioms cover_21081
#print axioms edges_21082
#print axioms cover_21082
#print axioms edges_21083
#print axioms cover_21083
#print axioms edges_21084
#print axioms cover_21084
#print axioms edges_21085
#print axioms cover_21085
#print axioms edges_21086
#print axioms cover_21086
#print axioms edges_21087
#print axioms cover_21087
#print axioms edges_21088
#print axioms cover_21088
#print axioms edges_21089
#print axioms cover_21089
#print axioms edges_21090
#print axioms cover_21090
#print axioms edges_21091
#print axioms cover_21091
#print axioms edges_21092
#print axioms cover_21092
#print axioms edges_21093
#print axioms cover_21093
#print axioms edges_21094
#print axioms cover_21094
#print axioms edges_21095
#print axioms cover_21095
#print axioms edges_21096
#print axioms cover_21096
#print axioms edges_21097
#print axioms cover_21097
#print axioms edges_21098
#print axioms cover_21098
#print axioms edges_21099
#print axioms cover_21099
#print axioms edges_21100
#print axioms cover_21100
#print axioms edges_21101
#print axioms cover_21101
#print axioms edges_21102
#print axioms cover_21102
#print axioms edges_21103
#print axioms cover_21103
#print axioms edges_21104
#print axioms cover_21104
#print axioms edges_21105
#print axioms cover_21105
#print axioms edges_21106
#print axioms cover_21106
#print axioms edges_21107
#print axioms cover_21107
#print axioms edges_21108
#print axioms cover_21108
#print axioms edges_21109
#print axioms cover_21109
#print axioms edges_21110
#print axioms cover_21110
#print axioms edges_21111
#print axioms cover_21111
#print axioms edges_21112
#print axioms cover_21112
#print axioms edges_21113
#print axioms cover_21113
#print axioms edges_21114
#print axioms cover_21114
#print axioms edges_21115
#print axioms cover_21115
#print axioms edges_21116
#print axioms cover_21116
#print axioms edges_21117
#print axioms cover_21117
#print axioms edges_21118
#print axioms cover_21118
#print axioms edges_21119
#print axioms cover_21119
#print axioms edges_21120
#print axioms cover_21120
#print axioms edges_21121
#print axioms cover_21121
#print axioms edges_21122
#print axioms cover_21122
#print axioms edges_21123
#print axioms cover_21123
#print axioms edges_21124
#print axioms cover_21124
#print axioms edges_21125
#print axioms cover_21125
#print axioms edges_21126
#print axioms cover_21126
#print axioms edges_21127
#print axioms cover_21127
#print axioms edges_21128
#print axioms cover_21128
#print axioms edges_21129
#print axioms cover_21129
#print axioms edges_21130
#print axioms cover_21130
#print axioms edges_21131
#print axioms cover_21131
#print axioms query4579_plain_cover
#print axioms query4579_terminal_filter_exact
#print axioms query4579_terminal_row_mem

end PhaseOneThreeSaved4579PrefixCover
end UniformCapLeftTailDynamics
