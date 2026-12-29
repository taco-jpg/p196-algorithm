import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFiltered1035Cells
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Complete original Q3 query2986 coverage from saved child records.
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
namespace Q3MemoizedFilteredQuery2986

def savedTarget : List Nat := [3,3,7,12,13,14,6,18,18,18]
def savedOutputs : List EndpointRow := []

private theorem cover_11174 :
    PlainNodeCoverage [18] [] 0 0 0 1 0 [] := by
  apply prefix_cons_cover_of_edges 18 [] [] 0 0 0 1 0
    [] (fun row => row∈[]) cell_136
  intro edge hEdge
  cases hEdge

private theorem cover_11175 :
    PlainNodeCoverage [18] [] 1 0 0 1 0 [] := by
  apply prefix_cons_cover_of_edges 18 [] [] 1 0 0 1 0
    [] (fun row => row∈[]) cell_137
  intro edge hEdge
  cases hEdge

private theorem cover_11189 :
    PlainNodeCoverage [18] [] 0 0 1 1 0 [] := by
  apply prefix_cons_cover_of_edges 18 [] [] 0 0 1 1 0
    [] (fun row => row∈[]) cell_138
  intro edge hEdge
  cases hEdge

private theorem cover_11190 :
    PlainNodeCoverage [18] [] 1 0 1 1 0 [] := by
  apply prefix_cons_cover_of_edges 18 [] [] 1 0 1 1 0
    [] (fun row => row∈[]) cell_139
  intro edge hEdge
  cases hEdge

private theorem cover_12982 :
    PlainNodeCoverage [6,18,18,18] [] 0 0 1 0 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 0 1 0 7
    [] (fun row => row∈[]) cell_14
  intro edge hEdge
  cases hEdge

private theorem cover_12983 :
    PlainNodeCoverage [6,18,18,18] [] 0 0 1 1 8 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 0 1 1 8
    [] (fun row => row∈[]) cell_15
  intro edge hEdge
  cases hEdge

private theorem cover_12984 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 0 0 0 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 0 0 0 7
    [(3,1,0),(3,1,1)] (fun row => row∈[]) cell_16
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12982 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12983 row hRow
    cases hEmpty

private theorem cover_12985 :
    PlainNodeCoverage [18,18] [] 1 0 0 0 8 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 1 0 0 0 8
    [] (fun row => row∈[]) cell_140
  intro edge hEdge
  cases hEdge

private theorem cover_12986 :
    PlainNodeCoverage [18,18] [] 1 0 0 1 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 1 0 0 1 9
    [(4,0,1),(9,0,1)] (fun row => row∈[]) cell_141
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18] [] 0 0 0 1 0 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_11174 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18] [] 1 0 0 1 0 →
          prependEndpoint 9 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_11175 row hRow
    cases hEmpty

private theorem cover_12987 :
    PlainNodeCoverage [18,18,18] [] 0 1 1 0 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18,18] [] 0 1 1 0 9
    [(14,0,0),(14,0,1)] (fun row => row∈[]) cell_142
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 1 0 0 0 8 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12985 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 1 0 0 1 9 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12986 row hRow
    cases hEmpty

private theorem cover_12988 :
    PlainNodeCoverage [6,18,18,18] [] 0 1 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 1 0 0 6
    [(4,1,0)] (fun row => row∈[]) cell_18
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18,18] [] 0 1 1 0 9 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12987 row hRow
    cases hEmpty

private theorem cover_12989 :
    PlainNodeCoverage [6,18,18,18] [] 0 1 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 1 0 1 7
    [] (fun row => row∈[]) cell_19
  intro edge hEdge
  cases hEdge

private theorem cover_12990 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 0 0 1 8 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 0 0 1 8
    [(8,0,0),(8,0,1)] (fun row => row∈[]) cell_20
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12988 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12989 row hRow
    cases hEmpty

private theorem cover_12991 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 0 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈[]) cell_21
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12984 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12990 row hRow
    cases hEmpty

private theorem cover_12992 :
    PlainNodeCoverage [6,18,18,18] [] 1 0 1 0 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 0 1 0 7
    [] (fun row => row∈[]) cell_22
  intro edge hEdge
  cases hEdge

private theorem cover_12993 :
    PlainNodeCoverage [6,18,18,18] [] 1 0 1 1 8 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 0 1 1 8
    [] (fun row => row∈[]) cell_23
  intro edge hEdge
  cases hEdge

private theorem cover_12994 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 1 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 1 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈[]) cell_24
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12992 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12993 row hRow
    cases hEmpty

private theorem cover_12995 :
    PlainNodeCoverage [18,18] [] 0 0 0 0 8 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 0 0 0 0 8
    [] (fun row => row∈[]) cell_143
  intro edge hEdge
  cases hEdge

private theorem cover_12996 :
    PlainNodeCoverage [18,18] [] 0 0 0 1 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 0 0 0 1 9
    [(4,1,1)] (fun row => row∈[]) cell_144
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18] [] 0 0 1 1 0 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_11189 row hRow
    cases hEmpty

private theorem cover_12997 :
    PlainNodeCoverage [18,18,18] [] 0 1 0 0 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18,18] [] 0 1 0 0 9
    [(4,0,0),(4,0,1)] (fun row => row∈[]) cell_145
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 0 0 0 0 8 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12995 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 0 0 0 1 9 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12996 row hRow
    cases hEmpty

private theorem cover_12998 :
    PlainNodeCoverage [18,18] [] 0 0 1 0 8 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 0 0 1 0 8
    [] (fun row => row∈[]) cell_146
  intro edge hEdge
  cases hEdge

private theorem cover_12999 :
    PlainNodeCoverage [18,18] [] 0 0 1 1 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 0 0 1 1 9
    [(9,1,1),(14,1,1)] (fun row => row∈[]) cell_147
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18] [] 0 0 1 1 0 →
          prependEndpoint 9 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_11189 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18] [] 1 0 1 1 0 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_11190 row hRow
    cases hEmpty

private theorem cover_13000 :
    PlainNodeCoverage [18,18,18] [] 1 1 0 0 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18,18] [] 1 1 0 0 9
    [(3,1,0),(3,1,1)] (fun row => row∈[]) cell_148
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 0 0 1 0 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12998 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 0 0 1 1 9 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12999 row hRow
    cases hEmpty

private theorem cover_13001 :
    PlainNodeCoverage [6,18,18,18] [] 1 1 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 1 0 0 6
    [(4,0,0),(9,0,0)] (fun row => row∈[]) cell_27
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18,18] [] 0 1 0 0 9 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12997 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18,18] [] 1 1 0 0 9 →
          prependEndpoint 9 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13000 row hRow
    cases hEmpty

private theorem cover_13002 :
    PlainNodeCoverage [6,18,18,18] [] 1 1 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 1 0 1 7
    [] (fun row => row∈[]) cell_28
  intro edge hEdge
  cases hEdge

private theorem cover_13003 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 1 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 1 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈[]) cell_29
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13001 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13002 row hRow
    cases hEmpty

private theorem cover_13004 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 0 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈[]) cell_30
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12994 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13003 row hRow
    cases hEmpty

private theorem cover_13005 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 0 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈[]) cell_31
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12991 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13004 row hRow
    cases hEmpty

private theorem cover_13006 :
    PlainNodeCoverage [6,18,18,18] [] 0 0 0 0 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 0 0 0 7
    [] (fun row => row∈[]) cell_32
  intro edge hEdge
  cases hEdge

private theorem cover_13007 :
    PlainNodeCoverage [6,18,18,18] [] 0 0 0 1 8 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 0 0 1 8
    [] (fun row => row∈[]) cell_33
  intro edge hEdge
  cases hEdge

private theorem cover_13008 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 0 0 0 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 0 0 0 7
    [(3,0,0),(3,0,1)] (fun row => row∈[]) cell_34
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13006 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13007 row hRow
    cases hEmpty

private theorem cover_13009 :
    PlainNodeCoverage [18,18] [] 1 0 1 0 8 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 1 0 1 0 8
    [] (fun row => row∈[]) cell_149
  intro edge hEdge
  cases hEdge

private theorem cover_13010 :
    PlainNodeCoverage [18,18] [] 1 0 1 1 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18] [] 1 0 1 1 9
    [(14,0,1)] (fun row => row∈[]) cell_150
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18] [] 1 0 0 1 0 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_11175 row hRow
    cases hEmpty

private theorem cover_13011 :
    PlainNodeCoverage [18,18,18] [] 1 1 1 0 9 [] := by
  apply prefix_cons_cover_of_edges 18 [18,18] [] 1 1 1 0 9
    [(13,1,0),(13,1,1)] (fun row => row∈[]) cell_151
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 1 0 1 0 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13009 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18] [] 1 0 1 1 9 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13010 row hRow
    cases hEmpty

private theorem cover_13012 :
    PlainNodeCoverage [6,18,18,18] [] 0 1 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 1 1 0 6
    [(9,1,0),(14,1,0)] (fun row => row∈[]) cell_36
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18,18] [] 0 1 1 0 9 →
          prependEndpoint 9 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12987 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18,18] [] 1 1 1 0 9 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13011 row hRow
    cases hEmpty

private theorem cover_13013 :
    PlainNodeCoverage [6,18,18,18] [] 0 1 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 0 1 1 1 7
    [] (fun row => row∈[]) cell_37
  intro edge hEdge
  cases hEdge

private theorem cover_13014 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 0 0 1 8 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 0 0 1 8
    [(7,1,0),(7,1,1)] (fun row => row∈[]) cell_38
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13012 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13013 row hRow
    cases hEmpty

private theorem cover_13015 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 1 1 0 5 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈[]) cell_39
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13008 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13014 row hRow
    cases hEmpty

private theorem cover_13016 :
    PlainNodeCoverage [6,18,18,18] [] 1 0 0 0 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 0 0 0 7
    [] (fun row => row∈[]) cell_40
  intro edge hEdge
  cases hEdge

private theorem cover_13017 :
    PlainNodeCoverage [6,18,18,18] [] 1 0 0 1 8 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 0 0 1 8
    [] (fun row => row∈[]) cell_41
  intro edge hEdge
  cases hEdge

private theorem cover_13018 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 1 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 1 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈[]) cell_42
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13016 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13017 row hRow
    cases hEmpty

private theorem cover_13019 :
    PlainNodeCoverage [6,18,18,18] [] 1 1 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 1 1 0 6
    [(14,0,0)] (fun row => row∈[]) cell_43
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [18,18,18] [] 1 1 0 0 9 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13000 row hRow
    cases hEmpty

private theorem cover_13020 :
    PlainNodeCoverage [6,18,18,18] [] 1 1 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 6 [18,18,18] [] 1 1 1 1 7
    [] (fun row => row∈[]) cell_44
  intro edge hEdge
  cases hEdge

private theorem cover_13021 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 1 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 1 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈[]) cell_45
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13019 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13020 row hRow
    cases hEmpty

private theorem cover_13022 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 1 1 1 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈[]) cell_46
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13018 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13021 row hRow
    cases hEmpty

private theorem cover_13023 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 0 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈[]) cell_47
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13015 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13022 row hRow
    cases hEmpty

private theorem cover_13024 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 1 0 0 0 1 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 1 0 0 0 1
    [(2,1,0),(2,1,1)] (fun row => row∈[]) cell_48
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13005 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13023 row hRow
    cases hEmpty

private theorem cover_13025 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 0 1 0 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 0 1 0 7
    [(13,1,0),(13,1,1)] (fun row => row∈[]) cell_49
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12992 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12993 row hRow
    cases hEmpty

private theorem cover_13026 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 0 1 1 8 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 0 1 1 8
    [(18,0,0),(18,0,1)] (fun row => row∈[]) cell_50
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13001 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13002 row hRow
    cases hEmpty

private theorem cover_13027 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 0 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 0 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈[]) cell_51
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13025 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13026 row hRow
    cases hEmpty

private theorem cover_13028 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 1 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 1 0 0 6
    [(3,1,0),(3,1,1)] (fun row => row∈[]) cell_52
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12982 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12983 row hRow
    cases hEmpty

private theorem cover_13029 :
    PlainNodeCoverage [14,6,18,18,18] [] 0 1 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 0 1 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈[]) cell_53
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12988 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12989 row hRow
    cases hEmpty

private theorem cover_13030 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 0 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 0 0 1 7
    [(8,0,0),(8,0,1)] (fun row => row∈[]) cell_54
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13028 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13029 row hRow
    cases hEmpty

private theorem cover_13031 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 1 0 0 5 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈[]) cell_55
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13027 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13030 row hRow
    cases hEmpty

private theorem cover_13032 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 0 1 0 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 0 1 0 7
    [(13,0,0),(13,0,1)] (fun row => row∈[]) cell_56
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13016 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13017 row hRow
    cases hEmpty

private theorem cover_13033 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 0 1 1 8 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 0 1 1 8
    [(17,1,0),(17,1,1)] (fun row => row∈[]) cell_57
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13019 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13020 row hRow
    cases hEmpty

private theorem cover_13034 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 1 1 0 5 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 1 1 0 5
    [(13,1,0),(13,1,1)] (fun row => row∈[]) cell_58
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13032 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13033 row hRow
    cases hEmpty

private theorem cover_13035 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 1 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 1 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈[]) cell_59
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13006 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13007 row hRow
    cases hEmpty

private theorem cover_13036 :
    PlainNodeCoverage [14,6,18,18,18] [] 1 1 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 14 [6,18,18,18] [] 1 1 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈[]) cell_60
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13012 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [6,18,18,18] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13013 row hRow
    cases hEmpty

private theorem cover_13037 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 1 1 1 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 1 1 1 6
    [(18,0,0),(18,0,1)] (fun row => row∈[]) cell_61
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13035 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13036 row hRow
    cases hEmpty

private theorem cover_13038 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 1 0 1 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈[]) cell_62
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13034 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13037 row hRow
    cases hEmpty

private theorem cover_13039 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 1 0 0 1 2 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 1 0 0 1 2
    [(7,0,0),(7,0,1)] (fun row => row∈[]) cell_63
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13031 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13038 row hRow
    cases hEmpty

private theorem cover_13040 :
    PlainNodeCoverage [3,7,12,13,14,6,18,18,18] [] 1 0 1 0 2 [] := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,18,18,18] [] 1 0 1 0 2
    [(10,0,0),(10,0,1)] (fun row => row∈[]) cell_64
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 1 0 0 0 1 →
          prependEndpoint 10 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13024 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 1 0 0 1 2 →
          prependEndpoint 10 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13039 row hRow
    cases hEmpty

private theorem cover_13041 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 0 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 0 1 0 6
    [(13,0,0),(13,0,1)] (fun row => row∈[]) cell_65
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 0 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13008 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 0 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13014 row hRow
    cases hEmpty

private theorem cover_13042 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 0 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 0 1 1 7
    [(17,1,0),(17,1,1)] (fun row => row∈[]) cell_66
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 1 0 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13018 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 1 1 7 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13021 row hRow
    cases hEmpty

private theorem cover_13043 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 0 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 0 1 0 6
    [(12,1,0),(12,1,1)] (fun row => row∈[]) cell_67
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13041 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13042 row hRow
    cases hEmpty

private theorem cover_13044 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 1 0 0 5 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 1 0 0 5
    [(3,0,0),(3,0,1)] (fun row => row∈[]) cell_68
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 0 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12984 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 0 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12990 row hRow
    cases hEmpty

private theorem cover_13045 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 1 1 0 1 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 1 1 0 1 6
    [(7,1,0),(7,1,1)] (fun row => row∈[]) cell_69
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 1 0 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12994 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 1 1 7 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13003 row hRow
    cases hEmpty

private theorem cover_13046 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 0 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 0 1 1 7
    [(17,0,0),(17,0,1)] (fun row => row∈[]) cell_70
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13044 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13045 row hRow
    cases hEmpty

private theorem cover_13047 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 1 1 1 0 0 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 1 1 1 0 0
    [(12,1,0),(12,1,1)] (fun row => row∈[]) cell_71
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13043 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13046 row hRow
    cases hEmpty

private theorem cover_13048 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 0 1 0 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 0 1 0 6
    [(13,1,0),(13,1,1)] (fun row => row∈[]) cell_72
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 1 0 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13032 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 0 1 1 8 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13033 row hRow
    cases hEmpty

private theorem cover_13049 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 0 1 1 7 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 0 1 1 7
    [(18,0,0),(18,0,1)] (fun row => row∈[]) cell_73
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 0 0 6 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13035 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 1 1 0 1 7 →
          prependEndpoint 18 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13036 row hRow
    cases hEmpty

private theorem cover_13050 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 1 0 0 5 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 1 0 0 5
    [(2,1,0),(2,1,1)] (fun row => row∈[]) cell_74
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13048 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13049 row hRow
    cases hEmpty

private theorem cover_13051 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 1 0 0 5 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 1 0 0 5
    [(3,1,0),(3,1,1)] (fun row => row∈[]) cell_75
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 1 0 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13025 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 0 1 1 8 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13026 row hRow
    cases hEmpty

private theorem cover_13052 :
    PlainNodeCoverage [13,14,6,18,18,18] [] 0 1 0 1 6 [] := by
  apply prefix_cons_cover_of_edges 13 [14,6,18,18,18] [] 0 1 0 1 6
    [(8,0,0),(8,0,1)] (fun row => row∈[]) cell_76
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 0 0 6 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13028 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [14,6,18,18,18] [] 0 1 0 1 7 →
          prependEndpoint 8 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13029 row hRow
    cases hEmpty

private theorem cover_13053 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 1 0 1 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 1 0 1 6
    [(7,0,0),(7,0,1)] (fun row => row∈[]) cell_77
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13051 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13052 row hRow
    cases hEmpty

private theorem cover_13054 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 1 1 1 1 1 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 1 1 1 1 1
    [(17,0,0),(17,0,1)] (fun row => row∈[]) cell_78
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13050 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13053 row hRow
    cases hEmpty

private theorem cover_13055 :
    PlainNodeCoverage [3,7,12,13,14,6,18,18,18] [] 1 0 1 1 3 [] := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,18,18,18] [] 1 0 1 1 3
    [(14,1,0),(14,1,1)] (fun row => row∈[]) cell_79
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 1 1 1 0 0 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13047 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 1 1 1 1 1 →
          prependEndpoint 14 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13054 row hRow
    cases hEmpty

private theorem cover_13056 :
    PlainNodeCoverage [3,3,7,12,13,14,6,18,18,18] [] 1 0 1 0 1 [] := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,18,18,18] [] 1 0 1 0 1
    [(10,1,0),(10,1,1)] (fun row => row∈[]) cell_80
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,18,18,18] [] 1 0 1 0 2 →
          prependEndpoint 10 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13040 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,18,18,18] [] 1 0 1 1 3 →
          prependEndpoint 10 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13055 row hRow
    cases hEmpty

private theorem cover_13057 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 0 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun row => row∈[]) cell_81
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13027 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13030 row hRow
    cases hEmpty

private theorem cover_13058 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 0 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun row => row∈[]) cell_82
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13034 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13037 row hRow
    cases hEmpty

private theorem cover_13059 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 0 0 0 0 1 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 0 0 0 0 1
    [(3,0,0),(3,0,1)] (fun row => row∈[]) cell_83
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 0 0 0 6 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13057 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 0 0 1 7 →
          prependEndpoint 3 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13058 row hRow
    cases hEmpty

private theorem cover_13060 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 1 1 0 5 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun row => row∈[]) cell_84
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_12991 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13004 row hRow
    cases hEmpty

private theorem cover_13061 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 0 1 1 1 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun row => row∈[]) cell_85
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13015 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13022 row hRow
    cases hEmpty

private theorem cover_13062 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 0 0 0 1 2 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 0 0 0 1 2
    [(7,1,0),(7,1,1)] (fun row => row∈[]) cell_86
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 1 1 0 5 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13060 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 0 1 1 1 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13061 row hRow
    cases hEmpty

private theorem cover_13063 :
    PlainNodeCoverage [3,7,12,13,14,6,18,18,18] [] 1 1 0 0 1 [] := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,18,18,18] [] 1 1 0 0 1
    [(0,0,0),(0,0,1)] (fun row => row∈[]) cell_87
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 0 0 0 0 1 →
          prependEndpoint 0 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13059 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 0 0 0 1 2 →
          prependEndpoint 0 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13062 row hRow
    cases hEmpty

private theorem cover_13064 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 0 0 0 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun row => row∈[]) cell_88
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 1 0 6 →
          prependEndpoint 2 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13048 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 0 1 1 7 →
          prependEndpoint 2 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13049 row hRow
    cases hEmpty

private theorem cover_13065 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 0 0 1 7 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun row => row∈[]) cell_89
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 0 0 5 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13051 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 0 1 0 1 6 →
          prependEndpoint 7 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13052 row hRow
    cases hEmpty

private theorem cover_13066 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 0 1 1 0 0 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 0 1 1 0 0
    [(13,0,0),(13,0,1)] (fun row => row∈[]) cell_90
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 0 0 0 6 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13064 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 0 0 1 7 →
          prependEndpoint 13 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13065 row hRow
    cases hEmpty

private theorem cover_13067 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 1 1 0 5 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun row => row∈[]) cell_91
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 1 0 6 →
          prependEndpoint 12 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13041 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 0 1 1 7 →
          prependEndpoint 12 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13042 row hRow
    cases hEmpty

private theorem cover_13068 :
    PlainNodeCoverage [12,13,14,6,18,18,18] [] 1 1 1 1 6 [] := by
  apply prefix_cons_cover_of_edges 12 [13,14,6,18,18,18] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun row => row∈[]) cell_92
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 0 0 5 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13044 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [13,14,6,18,18,18] [] 1 1 0 1 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13045 row hRow
    cases hEmpty

private theorem cover_13069 :
    PlainNodeCoverage [7,12,13,14,6,18,18,18] [] 0 1 1 1 1 [] := by
  apply prefix_cons_cover_of_edges 7 [12,13,14,6,18,18,18] [] 0 1 1 1 1
    [(17,1,0),(17,1,1)] (fun row => row∈[]) cell_93
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 1 1 0 5 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13067 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [12,13,14,6,18,18,18] [] 1 1 1 1 6 →
          prependEndpoint 17 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13068 row hRow
    cases hEmpty

private theorem cover_13070 :
    PlainNodeCoverage [3,7,12,13,14,6,18,18,18] [] 1 1 0 1 2 [] := by
  apply prefix_cons_cover_of_edges 3 [7,12,13,14,6,18,18,18] [] 1 1 0 1 2
    [(4,1,0),(4,1,1)] (fun row => row∈[]) cell_94
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 0 1 1 0 0 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13066 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [7,12,13,14,6,18,18,18] [] 0 1 1 1 1 →
          prependEndpoint 4 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13069 row hRow
    cases hEmpty

private theorem cover_13071 :
    PlainNodeCoverage [3,3,7,12,13,14,6,18,18,18] [] 1 0 1 1 2 [] := by
  apply prefix_cons_cover_of_edges 3 [3,7,12,13,14,6,18,18,18] [] 1 0 1 1 2
    [(15,0,0),(15,0,1)] (fun row => row∈[]) cell_95
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,18,18,18] [] 1 1 0 0 1 →
          prependEndpoint 15 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13063 row hRow
    cases hEmpty
  · change ∀ row : EndpointRow,
        row∈prefixPreimagesWithPorts [3,7,12,13,14,6,18,18,18] [] 1 1 0 1 2 →
          prependEndpoint 15 row∈[]
    intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13070 row hRow
    cases hEmpty

theorem saved_query2986_raw_empty :
    ∀ row : EndpointRow, row∈invWithPorts savedTarget [] 1 1 1 → False := by
  apply inv_with_ports_cover savedTarget [] 1 1 1 (fun _ => False)
  · intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13056 row hRow
    cases hEmpty
  · intro row hRow
    have hEmpty : row∈([] : List EndpointRow) := cover_13071 row hRow
    cases hEmpty

theorem saved_query2986_memoized_coverage :
    FilteredEndpointCoverage [3,3,7,12,13,14,6,18,18,18] [] 1 1 1 4 savedOutputs := by
  intro row hRow _
  exact False.elim (saved_query2986_raw_empty row hRow)

#print axioms cover_11174
#print axioms cover_11175
#print axioms cover_11189
#print axioms cover_11190
#print axioms cover_12982
#print axioms cover_12983
#print axioms cover_12984
#print axioms cover_12985
#print axioms cover_12986
#print axioms cover_12987
#print axioms cover_12988
#print axioms cover_12989
#print axioms cover_12990
#print axioms cover_12991
#print axioms cover_12992
#print axioms cover_12993
#print axioms cover_12994
#print axioms cover_12995
#print axioms cover_12996
#print axioms cover_12997
#print axioms cover_12998
#print axioms cover_12999
#print axioms cover_13000
#print axioms cover_13001
#print axioms cover_13002
#print axioms cover_13003
#print axioms cover_13004
#print axioms cover_13005
#print axioms cover_13006
#print axioms cover_13007
#print axioms cover_13008
#print axioms cover_13009
#print axioms cover_13010
#print axioms cover_13011
#print axioms cover_13012
#print axioms cover_13013
#print axioms cover_13014
#print axioms cover_13015
#print axioms cover_13016
#print axioms cover_13017
#print axioms cover_13018
#print axioms cover_13019
#print axioms cover_13020
#print axioms cover_13021
#print axioms cover_13022
#print axioms cover_13023
#print axioms cover_13024
#print axioms cover_13025
#print axioms cover_13026
#print axioms cover_13027
#print axioms cover_13028
#print axioms cover_13029
#print axioms cover_13030
#print axioms cover_13031
#print axioms cover_13032
#print axioms cover_13033
#print axioms cover_13034
#print axioms cover_13035
#print axioms cover_13036
#print axioms cover_13037
#print axioms cover_13038
#print axioms cover_13039
#print axioms cover_13040
#print axioms cover_13041
#print axioms cover_13042
#print axioms cover_13043
#print axioms cover_13044
#print axioms cover_13045
#print axioms cover_13046
#print axioms cover_13047
#print axioms cover_13048
#print axioms cover_13049
#print axioms cover_13050
#print axioms cover_13051
#print axioms cover_13052
#print axioms cover_13053
#print axioms cover_13054
#print axioms cover_13055
#print axioms cover_13056
#print axioms cover_13057
#print axioms cover_13058
#print axioms cover_13059
#print axioms cover_13060
#print axioms cover_13061
#print axioms cover_13062
#print axioms cover_13063
#print axioms cover_13064
#print axioms cover_13065
#print axioms cover_13066
#print axioms cover_13067
#print axioms cover_13068
#print axioms cover_13069
#print axioms cover_13070
#print axioms cover_13071
#print axioms saved_query2986_raw_empty
#print axioms saved_query2986_memoized_coverage

end Q3MemoizedFilteredQuery2986
end UniformCapLeftTailDynamics
