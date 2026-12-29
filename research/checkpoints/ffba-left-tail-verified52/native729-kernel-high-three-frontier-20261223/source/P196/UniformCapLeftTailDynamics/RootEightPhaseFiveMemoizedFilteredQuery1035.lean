import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveMemoizedFilteredQuery1

/-! Memoized terminal-state coverage over the immutable saved query1035 DAG.
Transitions reuse accepted local facts or new one-cell certificates. No inverse
or accumulated-word checker is reduced by these node coverage proofs.
The final finite goal contains only named list constructors and membership.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q5MemoizedFilteredQuery1035

def savedOutputs : List EndpointRow :=
  [([3,3,7,12,13,14,6,14,4,4],1,0),
   ([3,3,7,12,13,14,6,14,9,4],0,0),
   ([3,3,7,12,13,14,6,14,9,9],0,0),
   ([3,3,7,12,13,14,6,18,18,18],1,0),
   ([3,3,7,12,13,14,6,18,18,18],1,1)]

theorem local_query1035_edges_3 :
    prefixPortTransitions 18 [] 0 0 0 0 9=[(4,1,0)] := by
  decide +kernel

theorem local_query1035_edges_4 :
    prefixPortTransitions 18 [] 1 0 0 0 9=[(4,0,0),(9,0,0)] := by
  decide +kernel

theorem local_query1035_edges_5 :
    prefixPortTransitions 18 [] 0 1 1 0 8=[] := by
  decide +kernel

theorem local_query1035_edges_6 :
    prefixPortTransitions 18 [] 0 1 1 1 9=[] := by
  decide +kernel

theorem local_query1035_edges_7 :
    prefixPortTransitions 18 [] 1 1 1 0 8=[] := by
  decide +kernel

theorem local_query1035_edges_8 :
    prefixPortTransitions 18 [] 1 1 1 1 9=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem local_query1035_edges_13 :
    prefixPortTransitions 13 [] 0 1 0 0 4=[(4,0,0),(4,0,1)] := by
  decide +kernel

theorem local_query1035_edges_16 :
    prefixPortTransitions 13 [] 0 1 0 1 5=[(8,1,0),(8,1,1)] := by
  decide +kernel

theorem local_query1035_edges_18 :
    prefixPortTransitions 17 [] 1 0 0 0 8=[(4,0,0),(9,0,0)] := by
  decide +kernel

theorem local_query1035_edges_19 :
    prefixPortTransitions 17 [] 1 0 0 1 9=[(8,1,0),(8,1,1)] := by
  decide +kernel

theorem local_query1035_edges_20 :
    prefixPortTransitions 13 [] 0 1 1 0 4=[(14,0,0),(14,0,1)] := by
  decide +kernel

theorem local_query1035_edges_21 :
    prefixPortTransitions 17 [] 1 1 1 0 7=[] := by
  decide +kernel

theorem local_query1035_edges_22 :
    prefixPortTransitions 17 [] 1 1 1 1 8=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem local_query1035_edges_23 :
    prefixPortTransitions 13 [] 0 1 1 1 5=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem local_query1035_edges_24 :
    prefixPortTransitions 4 [] 1 0 0 1 0=[(6,1,0),(6,1,1)] := by
  decide +kernel

theorem local_query1035_edges_26 :
    prefixPortTransitions 13 [] 0 0 1 0 5=[(14,0,0),(14,0,1)] := by
  decide +kernel

theorem local_query1035_edges_29 :
    prefixPortTransitions 13 [] 0 0 1 1 6=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem local_query1035_edges_30 :
    prefixPortTransitions 11 [] 0 0 0 0 6=[(2,1,0),(2,1,1)] := by
  decide +kernel

theorem local_query1035_edges_40 :
    prefixPortTransitions 18 [] 0 1 1 0 7=[] := by
  decide +kernel

theorem local_query1035_edges_41 :
    prefixPortTransitions 18 [] 0 1 1 1 8=[] := by
  decide +kernel

theorem local_query1035_edges_42 :
    prefixPortTransitions 11 [] 0 0 0 1 7=[(7,0,0),(7,0,1)] := by
  decide +kernel

theorem local_query1035_edges_43 :
    prefixPortTransitions 18 [] 1 0 1 0 8=[] := by
  decide +kernel

theorem local_query1035_edges_44 :
    prefixPortTransitions 18 [] 1 0 1 1 9=[(14,0,1)] := by
  decide +kernel

theorem local_query1035_edges_45 :
    prefixPortTransitions 13 [] 1 0 1 0 5=[(13,1,0),(13,1,1)] := by
  decide +kernel

theorem local_query1035_edges_48 :
    prefixPortTransitions 13 [] 1 0 1 1 6=[(18,0,0),(18,0,1)] := by
  decide +kernel

theorem local_query1035_edges_49 :
    prefixPortTransitions 11 [] 0 1 1 0 5=[(12,1,0),(12,1,1)] := by
  decide +kernel

theorem local_query1035_edges_61 :
    prefixPortTransitions 11 [] 0 1 1 1 6=[(17,0,0),(17,0,1)] := by
  decide +kernel

theorem local_query1035_edges_64 :
    prefixPortTransitions 11 [] 1 0 0 0 6=[(2,0,0),(2,0,1)] := by
  decide +kernel

theorem local_query1035_edges_65 :
    prefixPortTransitions 11 [] 1 0 0 1 7=[(6,1,0),(6,1,1)] := by
  decide +kernel

theorem local_query1035_edges_72 :
    prefixPortTransitions 11 [] 0 1 0 0 5=[(2,1,0),(2,1,1)] := by
  decide +kernel

theorem local_query1035_edges_73 :
    prefixPortTransitions 11 [] 0 1 0 1 6=[(7,0,0),(7,0,1)] := by
  decide +kernel

def branches_f_16537_0 : PrefixTransition → List EndpointRow
  | (14,0,0) => []
  | (14,0,1) => []
  | _ => []

def output_f_16537_0 : List EndpointRow :=
  ([(14,0,0),(14,0,1)] : List PrefixTransition).flatMap branches_f_16537_0

theorem cover_f_16537_0 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 0 1 0 5 0 output_f_16537_0 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 0 1 0 5 0 [(14,0,0),(14,0,1)] branches_f_16537_0 local_query1035_edges_26
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 0 [18,4,13,17,18] [] 1 0 0 0 8 []
        exact filtered_prepend_outside 14 0 [18,4,13,17,18] [] 1 0 0 0 8 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 0 [18,4,13,17,18] [] 1 0 0 1 9 []
        exact filtered_prepend_outside 14 0 [18,4,13,17,18] [] 1 0 0 1 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16540_0 : PrefixTransition → List EndpointRow
  | (18,1,0) => []
  | (18,1,1) => []
  | _ => []

def output_f_16540_0 : List EndpointRow :=
  ([(18,1,0),(18,1,1)] : List PrefixTransition).flatMap branches_f_16540_0

theorem cover_f_16540_0 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 0 1 1 6 0 output_f_16540_0 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 0 1 1 6 0 [(18,1,0),(18,1,1)] branches_f_16540_0 local_query1035_edges_29
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 0 [18,4,13,17,18] [] 1 1 1 0 7 []
        exact filtered_prepend_outside 18 0 [18,4,13,17,18] [] 1 1 1 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 0 [18,4,13,17,18] [] 1 1 1 1 8 []
        exact filtered_prepend_outside 18 0 [18,4,13,17,18] [] 1 1 1 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16541_2 : PrefixTransition → List EndpointRow
  | (2,1,0) => (output_f_16537_0.map (prependEndpoint 2))
  | (2,1,1) => (output_f_16540_0.map (prependEndpoint 2))
  | _ => []

def output_f_16541_2 : List EndpointRow :=
  ([(2,1,0),(2,1,1)] : List PrefixTransition).flatMap branches_f_16541_2

theorem cover_f_16541_2 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 0 0 0 0 6 2 output_f_16541_2 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 0 0 0 0 6 2 [(2,1,0),(2,1,1)] branches_f_16541_2 local_query1035_edges_30
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 2 [13,18,4,13,17,18] [] 0 0 1 0 5 (output_f_16537_0.map (prependEndpoint 2))
        exact filtered_prepend_normal 2 2 [13,18,4,13,17,18] [] 0 0 1 0 5 output_f_16537_0 (by decide) cover_f_16537_0),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 2 [13,18,4,13,17,18] [] 0 0 1 1 6 (output_f_16540_0.map (prependEndpoint 2))
        exact filtered_prepend_normal 2 2 [13,18,4,13,17,18] [] 0 0 1 1 6 output_f_16540_0 (by decide) cover_f_16540_0),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16551_5 : PrefixTransition → List EndpointRow
  | (4,0,0) => []
  | (4,0,1) => []
  | _ => []

def output_f_16551_5 : List EndpointRow :=
  ([(4,0,0),(4,0,1)] : List PrefixTransition).flatMap branches_f_16551_5

theorem cover_f_16551_5 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 1 0 0 4 5 output_f_16551_5 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 1 0 0 4 5 [(4,0,0),(4,0,1)] branches_f_16551_5 local_query1035_edges_13
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 5 [18,4,13,17,18] [] 0 0 0 0 8 []
        exact filtered_prepend_deficit_zero 4 5 [18,4,13,17,18] [] 0 0 0 8 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 5 [18,4,13,17,18] [] 0 0 0 1 9 []
        exact filtered_prepend_deficit_zero 4 5 [18,4,13,17,18] [] 0 0 1 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16552_3 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_16552_3 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_16552_3

theorem cover_f_16552_3 : FilteredNodeCoverage [18,4,13,17,18] [] 0 1 1 0 7 3 output_f_16552_3 := by
  exact filtered_node_cons 18 [4,13,17,18] [] 0 1 1 0 7 3 [] branches_f_16552_3 local_query1035_edges_40
    (by intro edge hEdge; cases hEdge)

def branches_f_16553_3 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_16553_3 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_16553_3

theorem cover_f_16553_3 : FilteredNodeCoverage [18,4,13,17,18] [] 0 1 1 1 8 3 output_f_16553_3 := by
  exact filtered_node_cons 18 [4,13,17,18] [] 0 1 1 1 8 3 [] branches_f_16553_3 local_query1035_edges_41
    (by intro edge hEdge; cases hEdge)

def branches_f_16554_5 : PrefixTransition → List EndpointRow
  | (8,1,0) => (output_f_16552_3.map (prependEndpoint 8))
  | (8,1,1) => (output_f_16553_3.map (prependEndpoint 8))
  | _ => []

def output_f_16554_5 : List EndpointRow :=
  ([(8,1,0),(8,1,1)] : List PrefixTransition).flatMap branches_f_16554_5

theorem cover_f_16554_5 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 1 0 1 5 5 output_f_16554_5 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 1 0 1 5 5 [(8,1,0),(8,1,1)] branches_f_16554_5 local_query1035_edges_16
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 5 [18,4,13,17,18] [] 0 1 1 0 7 (output_f_16552_3.map (prependEndpoint 8))
        exact filtered_prepend_normal 8 5 [18,4,13,17,18] [] 0 1 1 0 7 output_f_16552_3 (by decide) cover_f_16552_3),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 5 [18,4,13,17,18] [] 0 1 1 1 8 (output_f_16553_3.map (prependEndpoint 8))
        exact filtered_prepend_normal 8 5 [18,4,13,17,18] [] 0 1 1 1 8 output_f_16553_3 (by decide) cover_f_16553_3),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16555_2 : PrefixTransition → List EndpointRow
  | (7,0,0) => (output_f_16551_5.map (prependEndpoint 7))
  | (7,0,1) => (output_f_16554_5.map (prependEndpoint 7))
  | _ => []

def output_f_16555_2 : List EndpointRow :=
  ([(7,0,0),(7,0,1)] : List PrefixTransition).flatMap branches_f_16555_2

theorem cover_f_16555_2 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 0 0 0 1 7 2 output_f_16555_2 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 0 0 0 1 7 2 [(7,0,0),(7,0,1)] branches_f_16555_2 local_query1035_edges_42
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 [13,18,4,13,17,18] [] 0 1 0 0 4 (output_f_16551_5.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 2 [13,18,4,13,17,18] [] 0 1 0 0 4 output_f_16551_5 (by decide) cover_f_16551_5),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 [13,18,4,13,17,18] [] 0 1 0 1 5 (output_f_16554_5.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 2 [13,18,4,13,17,18] [] 0 1 0 1 5 output_f_16554_5 (by decide) cover_f_16554_5),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16556_1 : PrefixTransition → List EndpointRow
  | (3,0,0) => (output_f_16541_2.map (prependEndpoint 3))
  | (3,0,1) => (output_f_16555_2.map (prependEndpoint 3))
  | _ => []

def output_f_16556_1 : List EndpointRow :=
  ([(3,0,0),(3,0,1)] : List PrefixTransition).flatMap branches_f_16556_1

theorem cover_f_16556_1 : FilteredNodeCoverage [12,11,13,18,4,13,17,18] [] 0 0 0 0 6 1 output_f_16556_1 := by
  exact filtered_node_cons 12 [11,13,18,4,13,17,18] [] 0 0 0 0 6 1 [(3,0,0),(3,0,1)] branches_f_16556_1 Q5SavedAnnotatedFilteredQuery0.local_edges_2
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [11,13,18,4,13,17,18] [] 0 0 0 0 6 (output_f_16541_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [11,13,18,4,13,17,18] [] 0 0 0 0 6 output_f_16541_2 (by decide) cover_f_16541_2),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [11,13,18,4,13,17,18] [] 0 0 0 1 7 (output_f_16555_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [11,13,18,4,13,17,18] [] 0 0 0 1 7 output_f_16555_2 (by decide) cover_f_16555_2),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16557_7 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_16557_7 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_16557_7

theorem cover_f_16557_7 : FilteredNodeCoverage [18,4,13,17,18] [] 1 0 1 0 8 7 output_f_16557_7 := by
  exact filtered_node_cons 18 [4,13,17,18] [] 1 0 1 0 8 7 [] branches_f_16557_7 local_query1035_edges_43
    (by intro edge hEdge; cases hEdge)

def output_o_146 : List EndpointRow := [([],1,0)]

theorem cover_o_146 : PlainNodeCoverage [] [] 0 0 1 0 9 output_o_146 := by
  exact plain_node_nil [] 0 0 1 0 9 output_o_146
    (by exact List.mem_cons_self)

def branches_o_15797 : PrefixTransition → List EndpointRow
  | (4,1,0) => (output_o_146.map (prependEndpoint 4))
  | _ => []

def output_o_15797 : List EndpointRow :=
  ([(4,1,0)] : List PrefixTransition).flatMap branches_o_15797

theorem cover_o_15797 : PlainNodeCoverage [18] [] 0 0 0 0 9 output_o_15797 := by
  exact plain_node_cons 18 [] [] 0 0 0 0 9 [(4,1,0)] branches_o_15797 local_query1035_edges_3
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [] [] 0 0 1 0 9 (fun row => prependEndpoint 4 row∈(output_o_146.map (prependEndpoint 4)))
        exact plain_prepend_child 4 [] [] 0 0 1 0 9 output_o_146 cover_o_146),(by intro edge hEdge; cases hEdge)⟩)

def output_o_150 : List EndpointRow := [([],0,0)]

theorem cover_o_150 : PlainNodeCoverage [] [] 0 0 0 0 9 output_o_150 := by
  exact plain_node_nil [] 0 0 0 0 9 output_o_150
    (by exact List.mem_cons_self)

def output_o_147 : List EndpointRow := [([],0,0)]

theorem cover_o_147 : PlainNodeCoverage [] [] 1 0 0 0 9 output_o_147 := by
  exact plain_node_nil [] 1 0 0 0 9 output_o_147
    (by exact List.mem_cons_self)

def branches_o_15798 : PrefixTransition → List EndpointRow
  | (4,0,0) => (output_o_150.map (prependEndpoint 4))
  | (9,0,0) => (output_o_147.map (prependEndpoint 9))
  | _ => []

def output_o_15798 : List EndpointRow :=
  ([(4,0,0),(9,0,0)] : List PrefixTransition).flatMap branches_o_15798

theorem cover_o_15798 : PlainNodeCoverage [18] [] 1 0 0 0 9 output_o_15798 := by
  exact plain_node_cons 18 [] [] 1 0 0 0 9 [(4,0,0),(9,0,0)] branches_o_15798 local_query1035_edges_4
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [] [] 0 0 0 0 9 (fun row => prependEndpoint 4 row∈(output_o_150.map (prependEndpoint 4)))
        exact plain_prepend_child 4 [] [] 0 0 0 0 9 output_o_150 cover_o_150),(List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [] [] 1 0 0 0 9 (fun row => prependEndpoint 9 row∈(output_o_147.map (prependEndpoint 9)))
        exact plain_prepend_child 9 [] [] 1 0 0 0 9 output_o_147 cover_o_147),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_o_16529 : PrefixTransition → List EndpointRow
  | (4,0,0) => (output_o_15797.map (prependEndpoint 4))
  | (9,0,0) => (output_o_15798.map (prependEndpoint 9))
  | _ => []

def output_o_16529 : List EndpointRow :=
  ([(4,0,0),(9,0,0)] : List PrefixTransition).flatMap branches_o_16529

theorem cover_o_16529 : PlainNodeCoverage [17,18] [] 1 0 0 0 8 output_o_16529 := by
  exact plain_node_cons 17 [18] [] 1 0 0 0 8 [(4,0,0),(9,0,0)] branches_o_16529 local_query1035_edges_18
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [18] [] 0 0 0 0 9 (fun row => prependEndpoint 4 row∈(output_o_15797.map (prependEndpoint 4)))
        exact plain_prepend_child 4 [18] [] 0 0 0 0 9 output_o_15797 cover_o_15797),(List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [18] [] 1 0 0 0 9 (fun row => prependEndpoint 9 row∈(output_o_15798.map (prependEndpoint 9)))
        exact plain_prepend_child 9 [18] [] 1 0 0 0 9 output_o_15798 cover_o_15798),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_o_15800 : PrefixTransition → List EndpointRow
  | _ => []

def output_o_15800 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_o_15800

theorem cover_o_15800 : PlainNodeCoverage [18] [] 0 1 1 0 8 output_o_15800 := by
  exact plain_node_cons 18 [] [] 0 1 1 0 8 [] branches_o_15800 local_query1035_edges_5
    (by intro edge hEdge; cases hEdge)

def branches_o_15801 : PrefixTransition → List EndpointRow
  | _ => []

def output_o_15801 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_o_15801

theorem cover_o_15801 : PlainNodeCoverage [18] [] 0 1 1 1 9 output_o_15801 := by
  exact plain_node_cons 18 [] [] 0 1 1 1 9 [] branches_o_15801 local_query1035_edges_6
    (by intro edge hEdge; cases hEdge)

def branches_o_16530 : PrefixTransition → List EndpointRow
  | (8,1,0) => (output_o_15800.map (prependEndpoint 8))
  | (8,1,1) => (output_o_15801.map (prependEndpoint 8))
  | _ => []

def output_o_16530 : List EndpointRow :=
  ([(8,1,0),(8,1,1)] : List PrefixTransition).flatMap branches_o_16530

theorem cover_o_16530 : PlainNodeCoverage [17,18] [] 1 0 0 1 9 output_o_16530 := by
  exact plain_node_cons 17 [18] [] 1 0 0 1 9 [(8,1,0),(8,1,1)] branches_o_16530 local_query1035_edges_19
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [18] [] 0 1 1 0 8 (fun row => prependEndpoint 8 row∈(output_o_15800.map (prependEndpoint 8)))
        exact plain_prepend_child 8 [18] [] 0 1 1 0 8 output_o_15800 cover_o_15800),(List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [18] [] 0 1 1 1 9 (fun row => prependEndpoint 8 row∈(output_o_15801.map (prependEndpoint 8)))
        exact plain_prepend_child 8 [18] [] 0 1 1 1 9 output_o_15801 cover_o_15801),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_o_16531 : PrefixTransition → List EndpointRow
  | (14,0,0) => (output_o_16529.map (prependEndpoint 14))
  | (14,0,1) => (output_o_16530.map (prependEndpoint 14))
  | _ => []

def output_o_16531 : List EndpointRow :=
  ([(14,0,0),(14,0,1)] : List PrefixTransition).flatMap branches_o_16531

theorem cover_o_16531 : PlainNodeCoverage [13,17,18] [] 0 1 1 0 4 output_o_16531 := by
  exact plain_node_cons 13 [17,18] [] 0 1 1 0 4 [(14,0,0),(14,0,1)] branches_o_16531 local_query1035_edges_20
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [17,18] [] 1 0 0 0 8 (fun row => prependEndpoint 14 row∈(output_o_16529.map (prependEndpoint 14)))
        exact plain_prepend_child 14 [17,18] [] 1 0 0 0 8 output_o_16529 cover_o_16529),(List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [17,18] [] 1 0 0 1 9 (fun row => prependEndpoint 14 row∈(output_o_16530.map (prependEndpoint 14)))
        exact plain_prepend_child 14 [17,18] [] 1 0 0 1 9 output_o_16530 cover_o_16530),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_o_16532 : PrefixTransition → List EndpointRow
  | _ => []

def output_o_16532 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_o_16532

theorem cover_o_16532 : PlainNodeCoverage [17,18] [] 1 1 1 0 7 output_o_16532 := by
  exact plain_node_cons 17 [18] [] 1 1 1 0 7 [] branches_o_16532 local_query1035_edges_21
    (by intro edge hEdge; cases hEdge)

def branches_o_15805 : PrefixTransition → List EndpointRow
  | _ => []

def output_o_15805 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_o_15805

theorem cover_o_15805 : PlainNodeCoverage [18] [] 1 1 1 0 8 output_o_15805 := by
  exact plain_node_cons 18 [] [] 1 1 1 0 8 [] branches_o_15805 local_query1035_edges_7
    (by intro edge hEdge; cases hEdge)

def output_o_144 : List EndpointRow := [([],1,0)]

theorem cover_o_144 : PlainNodeCoverage [] [] 1 1 1 0 8 output_o_144 := by
  exact plain_node_nil [] 1 1 1 0 8 output_o_144
    (by exact List.mem_cons_self)

def output_o_145 : List EndpointRow := [([],1,1)]

theorem cover_o_145 : PlainNodeCoverage [] [] 1 1 1 1 9 output_o_145 := by
  exact plain_node_nil [] 1 1 1 1 9 output_o_145
    (by exact List.mem_cons_self)

def branches_o_15806 : PrefixTransition → List EndpointRow
  | (18,1,0) => (output_o_144.map (prependEndpoint 18))
  | (18,1,1) => (output_o_145.map (prependEndpoint 18))
  | _ => []

def output_o_15806 : List EndpointRow :=
  ([(18,1,0),(18,1,1)] : List PrefixTransition).flatMap branches_o_15806

theorem cover_o_15806 : PlainNodeCoverage [18] [] 1 1 1 1 9 output_o_15806 := by
  exact plain_node_cons 18 [] [] 1 1 1 1 9 [(18,1,0),(18,1,1)] branches_o_15806 local_query1035_edges_8
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [] [] 1 1 1 0 8 (fun row => prependEndpoint 18 row∈(output_o_144.map (prependEndpoint 18)))
        exact plain_prepend_child 18 [] [] 1 1 1 0 8 output_o_144 cover_o_144),(List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [] [] 1 1 1 1 9 (fun row => prependEndpoint 18 row∈(output_o_145.map (prependEndpoint 18)))
        exact plain_prepend_child 18 [] [] 1 1 1 1 9 output_o_145 cover_o_145),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_o_16533 : PrefixTransition → List EndpointRow
  | (18,1,0) => (output_o_15805.map (prependEndpoint 18))
  | (18,1,1) => (output_o_15806.map (prependEndpoint 18))
  | _ => []

def output_o_16533 : List EndpointRow :=
  ([(18,1,0),(18,1,1)] : List PrefixTransition).flatMap branches_o_16533

theorem cover_o_16533 : PlainNodeCoverage [17,18] [] 1 1 1 1 8 output_o_16533 := by
  exact plain_node_cons 17 [18] [] 1 1 1 1 8 [(18,1,0),(18,1,1)] branches_o_16533 local_query1035_edges_22
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [18] [] 1 1 1 0 8 (fun row => prependEndpoint 18 row∈(output_o_15805.map (prependEndpoint 18)))
        exact plain_prepend_child 18 [18] [] 1 1 1 0 8 output_o_15805 cover_o_15805),(List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [18] [] 1 1 1 1 9 (fun row => prependEndpoint 18 row∈(output_o_15806.map (prependEndpoint 18)))
        exact plain_prepend_child 18 [18] [] 1 1 1 1 9 output_o_15806 cover_o_15806),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_o_16534 : PrefixTransition → List EndpointRow
  | (18,1,0) => (output_o_16532.map (prependEndpoint 18))
  | (18,1,1) => (output_o_16533.map (prependEndpoint 18))
  | _ => []

def output_o_16534 : List EndpointRow :=
  ([(18,1,0),(18,1,1)] : List PrefixTransition).flatMap branches_o_16534

theorem cover_o_16534 : PlainNodeCoverage [13,17,18] [] 0 1 1 1 5 output_o_16534 := by
  exact plain_node_cons 13 [17,18] [] 0 1 1 1 5 [(18,1,0),(18,1,1)] branches_o_16534 local_query1035_edges_23
    (List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [17,18] [] 1 1 1 0 7 (fun row => prependEndpoint 18 row∈(output_o_16532.map (prependEndpoint 18)))
        exact plain_prepend_child 18 [17,18] [] 1 1 1 0 7 output_o_16532 cover_o_16532),(List.forall_mem_cons.mpr ⟨(by
        change PrefixPortCover [17,18] [] 1 1 1 1 8 (fun row => prependEndpoint 18 row∈(output_o_16533.map (prependEndpoint 18)))
        exact plain_prepend_child 18 [17,18] [] 1 1 1 1 8 output_o_16533 cover_o_16533),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16535_7 : PrefixTransition → List EndpointRow
  | (6,1,0) => (output_o_16531.map (prependEndpoint 6))
  | (6,1,1) => (output_o_16534.map (prependEndpoint 6))
  | _ => []

def output_f_16535_7 : List EndpointRow :=
  ([(6,1,0),(6,1,1)] : List PrefixTransition).flatMap branches_f_16535_7

theorem cover_f_16535_7 : FilteredNodeCoverage [4,13,17,18] [] 1 0 0 1 0 7 output_f_16535_7 := by
  exact filtered_node_cons 4 [13,17,18] [] 1 0 0 1 0 7 [(6,1,0),(6,1,1)] branches_f_16535_7 local_query1035_edges_24
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 7 [13,17,18] [] 0 1 1 0 4 (output_o_16531.map (prependEndpoint 6))
        exact filtered_prepend_from_plain 6 7 [13,17,18] [] 0 1 1 0 4 output_o_16531 cover_o_16531),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 7 [13,17,18] [] 0 1 1 1 5 (output_o_16534.map (prependEndpoint 6))
        exact filtered_prepend_from_plain 6 7 [13,17,18] [] 0 1 1 1 5 output_o_16534 cover_o_16534),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16558_7 : PrefixTransition → List EndpointRow
  | (14,0,1) => (output_f_16535_7.map (prependEndpoint 14))
  | _ => []

def output_f_16558_7 : List EndpointRow :=
  ([(14,0,1)] : List PrefixTransition).flatMap branches_f_16558_7

theorem cover_f_16558_7 : FilteredNodeCoverage [18,4,13,17,18] [] 1 0 1 1 9 7 output_f_16558_7 := by
  exact filtered_node_cons 18 [4,13,17,18] [] 1 0 1 1 9 7 [(14,0,1)] branches_f_16558_7 local_query1035_edges_44
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 7 [4,13,17,18] [] 1 0 0 1 0 (output_f_16535_7.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 7 [4,13,17,18] [] 1 0 0 1 0 output_f_16535_7 (by decide) cover_f_16535_7),(by intro edge hEdge; cases hEdge)⟩)

def branches_f_16559_6 : PrefixTransition → List EndpointRow
  | (13,1,0) => (output_f_16557_7.map (prependEndpoint 13))
  | (13,1,1) => (output_f_16558_7.map (prependEndpoint 13))
  | _ => []

def output_f_16559_6 : List EndpointRow :=
  ([(13,1,0),(13,1,1)] : List PrefixTransition).flatMap branches_f_16559_6

theorem cover_f_16559_6 : FilteredNodeCoverage [13,18,4,13,17,18] [] 1 0 1 0 5 6 output_f_16559_6 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 1 0 1 0 5 6 [(13,1,0),(13,1,1)] branches_f_16559_6 local_query1035_edges_45
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 6 [18,4,13,17,18] [] 1 0 1 0 8 (output_f_16557_7.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 6 [18,4,13,17,18] [] 1 0 1 0 8 output_f_16557_7 (by decide) cover_f_16557_7),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 6 [18,4,13,17,18] [] 1 0 1 1 9 (output_f_16558_7.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 6 [18,4,13,17,18] [] 1 0 1 1 9 output_f_16558_7 (by decide) cover_f_16558_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16562_6 : PrefixTransition → List EndpointRow
  | (18,0,0) => []
  | (18,0,1) => []
  | _ => []

def output_f_16562_6 : List EndpointRow :=
  ([(18,0,0),(18,0,1)] : List PrefixTransition).flatMap branches_f_16562_6

theorem cover_f_16562_6 : FilteredNodeCoverage [13,18,4,13,17,18] [] 1 0 1 1 6 6 output_f_16562_6 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 1 0 1 1 6 6 [(18,0,0),(18,0,1)] branches_f_16562_6 local_query1035_edges_48
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 6 [18,4,13,17,18] [] 1 1 0 0 7 []
        exact filtered_prepend_outside 18 6 [18,4,13,17,18] [] 1 1 0 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 6 [18,4,13,17,18] [] 1 1 0 1 8 []
        exact filtered_prepend_outside 18 6 [18,4,13,17,18] [] 1 1 0 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16563_6 : PrefixTransition → List EndpointRow
  | (12,1,0) => (output_f_16559_6.map (prependEndpoint 12))
  | (12,1,1) => (output_f_16562_6.map (prependEndpoint 12))
  | _ => []

def output_f_16563_6 : List EndpointRow :=
  ([(12,1,0),(12,1,1)] : List PrefixTransition).flatMap branches_f_16563_6

theorem cover_f_16563_6 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 0 1 1 0 5 6 output_f_16563_6 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 0 1 1 0 5 6 [(12,1,0),(12,1,1)] branches_f_16563_6 local_query1035_edges_49
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 6 [13,18,4,13,17,18] [] 1 0 1 0 5 (output_f_16559_6.map (prependEndpoint 12))
        exact filtered_prepend_normal 12 6 [13,18,4,13,17,18] [] 1 0 1 0 5 output_f_16559_6 (by decide) cover_f_16559_6),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 6 [13,18,4,13,17,18] [] 1 0 1 1 6 (output_f_16562_6.map (prependEndpoint 12))
        exact filtered_prepend_normal 12 6 [13,18,4,13,17,18] [] 1 0 1 1 6 output_f_16562_6 (by decide) cover_f_16562_6),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16577_6 : PrefixTransition → List EndpointRow
  | (17,0,0) => []
  | (17,0,1) => []
  | _ => []

def output_f_16577_6 : List EndpointRow :=
  ([(17,0,0),(17,0,1)] : List PrefixTransition).flatMap branches_f_16577_6

theorem cover_f_16577_6 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 0 1 1 1 6 6 output_f_16577_6 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 0 1 1 1 6 6 [(17,0,0),(17,0,1)] branches_f_16577_6 local_query1035_edges_61
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 6 [13,18,4,13,17,18] [] 1 1 0 0 4 []
        exact filtered_prepend_outside 17 6 [13,18,4,13,17,18] [] 1 1 0 0 4 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 6 [13,18,4,13,17,18] [] 1 1 0 1 5 []
        exact filtered_prepend_outside 17 6 [13,18,4,13,17,18] [] 1 1 0 1 5 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16578_1 : PrefixTransition → List EndpointRow
  | (7,1,0) => (output_f_16563_6.map (prependEndpoint 7))
  | (7,1,1) => (output_f_16577_6.map (prependEndpoint 7))
  | _ => []

def output_f_16578_1 : List EndpointRow :=
  ([(7,1,0),(7,1,1)] : List PrefixTransition).flatMap branches_f_16578_1

theorem cover_f_16578_1 : FilteredNodeCoverage [12,11,13,18,4,13,17,18] [] 0 0 0 1 7 1 output_f_16578_1 := by
  exact filtered_node_cons 12 [11,13,18,4,13,17,18] [] 0 0 0 1 7 1 [(7,1,0),(7,1,1)] branches_f_16578_1 Q5SavedAnnotatedFilteredQuery0.local_edges_6
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [11,13,18,4,13,17,18] [] 0 1 1 0 5 (output_f_16563_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [11,13,18,4,13,17,18] [] 0 1 1 0 5 output_f_16563_6 (by decide) cover_f_16563_6),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [11,13,18,4,13,17,18] [] 0 1 1 1 6 (output_f_16577_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [11,13,18,4,13,17,18] [] 0 1 1 1 6 output_f_16577_6 (by decide) cover_f_16577_6),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16579_2 : PrefixTransition → List EndpointRow
  | (3,0,0) => (output_f_16556_1.map (prependEndpoint 3))
  | (3,0,1) => (output_f_16578_1.map (prependEndpoint 3))
  | _ => []

def output_f_16579_2 : List EndpointRow :=
  ([(3,0,0),(3,0,1)] : List PrefixTransition).flatMap branches_f_16579_2

theorem cover_f_16579_2 : FilteredNodeCoverage [13,12,11,13,18,4,13,17,18] [] 0 0 0 0 7 2 output_f_16579_2 := by
  exact filtered_node_cons 13 [12,11,13,18,4,13,17,18] [] 0 0 0 0 7 2 [(3,0,0),(3,0,1)] branches_f_16579_2 Q5SavedAnnotatedFilteredQuery0.local_edges_1
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 2 [12,11,13,18,4,13,17,18] [] 0 0 0 0 6 (output_f_16556_1.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 2 [12,11,13,18,4,13,17,18] [] 0 0 0 0 6 output_f_16556_1 (by decide) cover_f_16556_1),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 2 [12,11,13,18,4,13,17,18] [] 0 0 0 1 7 (output_f_16578_1.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 2 [12,11,13,18,4,13,17,18] [] 0 0 0 1 7 output_f_16578_1 (by decide) cover_f_16578_1),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16582_8 : PrefixTransition → List EndpointRow
  | (2,0,0) => []
  | (2,0,1) => []
  | _ => []

def output_f_16582_8 : List EndpointRow :=
  ([(2,0,0),(2,0,1)] : List PrefixTransition).flatMap branches_f_16582_8

theorem cover_f_16582_8 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 1 0 0 0 6 8 output_f_16582_8 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 1 0 0 0 6 8 [(2,0,0),(2,0,1)] branches_f_16582_8 local_query1035_edges_64
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 8 [13,18,4,13,17,18] [] 0 0 0 0 5 []
        exact filtered_prepend_outside 2 8 [13,18,4,13,17,18] [] 0 0 0 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 8 [13,18,4,13,17,18] [] 0 0 0 1 6 []
        exact filtered_prepend_outside 2 8 [13,18,4,13,17,18] [] 0 0 0 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16585_8 : PrefixTransition → List EndpointRow
  | (6,1,0) => []
  | (6,1,1) => []
  | _ => []

def output_f_16585_8 : List EndpointRow :=
  ([(6,1,0),(6,1,1)] : List PrefixTransition).flatMap branches_f_16585_8

theorem cover_f_16585_8 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 1 0 0 1 7 8 output_f_16585_8 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 1 0 0 1 7 8 [(6,1,0),(6,1,1)] branches_f_16585_8 local_query1035_edges_65
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 8 [13,18,4,13,17,18] [] 0 1 1 0 4 []
        exact filtered_prepend_outside 6 8 [13,18,4,13,17,18] [] 0 1 1 0 4 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 8 [13,18,4,13,17,18] [] 0 1 1 1 5 []
        exact filtered_prepend_outside 6 8 [13,18,4,13,17,18] [] 0 1 1 1 5 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16586_5 : PrefixTransition → List EndpointRow
  | (13,0,0) => (output_f_16582_8.map (prependEndpoint 13))
  | (13,0,1) => (output_f_16585_8.map (prependEndpoint 13))
  | _ => []

def output_f_16586_5 : List EndpointRow :=
  ([(13,0,0),(13,0,1)] : List PrefixTransition).flatMap branches_f_16586_5

theorem cover_f_16586_5 : FilteredNodeCoverage [12,11,13,18,4,13,17,18] [] 0 1 1 0 5 5 output_f_16586_5 := by
  exact filtered_node_cons 12 [11,13,18,4,13,17,18] [] 0 1 1 0 5 5 [(13,0,0),(13,0,1)] branches_f_16586_5 Q5SavedAnnotatedFilteredQuery0.local_edges_10
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 5 [11,13,18,4,13,17,18] [] 1 0 0 0 6 (output_f_16582_8.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 5 [11,13,18,4,13,17,18] [] 1 0 0 0 6 output_f_16582_8 (by decide) cover_f_16582_8),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 5 [11,13,18,4,13,17,18] [] 1 0 0 1 7 (output_f_16585_8.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 5 [11,13,18,4,13,17,18] [] 1 0 0 1 7 output_f_16585_8 (by decide) cover_f_16585_8),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16593_5 : PrefixTransition → List EndpointRow
  | (17,1,0) => []
  | (17,1,1) => []
  | _ => []

def output_f_16593_5 : List EndpointRow :=
  ([(17,1,0),(17,1,1)] : List PrefixTransition).flatMap branches_f_16593_5

theorem cover_f_16593_5 : FilteredNodeCoverage [12,11,13,18,4,13,17,18] [] 0 1 1 1 6 5 output_f_16593_5 := by
  exact filtered_node_cons 12 [11,13,18,4,13,17,18] [] 0 1 1 1 6 5 [(17,1,0),(17,1,1)] branches_f_16593_5 Q5SavedAnnotatedFilteredQuery0.local_edges_47
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 5 [11,13,18,4,13,17,18] [] 1 1 1 0 5 []
        exact filtered_prepend_outside 17 5 [11,13,18,4,13,17,18] [] 1 1 1 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 5 [11,13,18,4,13,17,18] [] 1 1 1 1 6 []
        exact filtered_prepend_outside 17 5 [11,13,18,4,13,17,18] [] 1 1 1 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16594_2 : PrefixTransition → List EndpointRow
  | (7,1,0) => (output_f_16586_5.map (prependEndpoint 7))
  | (7,1,1) => (output_f_16593_5.map (prependEndpoint 7))
  | _ => []

def output_f_16594_2 : List EndpointRow :=
  ([(7,1,0),(7,1,1)] : List PrefixTransition).flatMap branches_f_16594_2

theorem cover_f_16594_2 : FilteredNodeCoverage [13,12,11,13,18,4,13,17,18] [] 0 0 0 1 8 2 output_f_16594_2 := by
  exact filtered_node_cons 13 [12,11,13,18,4,13,17,18] [] 0 0 0 1 8 2 [(7,1,0),(7,1,1)] branches_f_16594_2 Q5SavedAnnotatedFilteredQuery0.local_edges_9
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 [12,11,13,18,4,13,17,18] [] 0 1 1 0 5 (output_f_16586_5.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 2 [12,11,13,18,4,13,17,18] [] 0 1 1 0 5 output_f_16586_5 (by decide) cover_f_16586_5),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 [12,11,13,18,4,13,17,18] [] 0 1 1 1 6 (output_f_16593_5.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 2 [12,11,13,18,4,13,17,18] [] 0 1 1 1 6 output_f_16593_5 (by decide) cover_f_16593_5),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16595_1 : PrefixTransition → List EndpointRow
  | (3,0,0) => (output_f_16579_2.map (prependEndpoint 3))
  | (3,0,1) => (output_f_16594_2.map (prependEndpoint 3))
  | _ => []

def output_f_16595_1 : List EndpointRow :=
  ([(3,0,0),(3,0,1)] : List PrefixTransition).flatMap branches_f_16595_1

theorem cover_f_16595_1 : FilteredNodeCoverage [8,13,12,11,13,18,4,13,17,18] [] 1 0 0 0 1 1 output_f_16595_1 := by
  exact filtered_node_cons 8 [13,12,11,13,18,4,13,17,18] [] 1 0 0 0 1 1 [(3,0,0),(3,0,1)] branches_f_16595_1 Q5SavedAnnotatedFilteredQuery0.local_edges_0
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [13,12,11,13,18,4,13,17,18] [] 0 0 0 0 7 (output_f_16579_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [13,12,11,13,18,4,13,17,18] [] 0 0 0 0 7 output_f_16579_2 (by decide) cover_f_16579_2),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [13,12,11,13,18,4,13,17,18] [] 0 0 0 1 8 (output_f_16594_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [13,12,11,13,18,4,13,17,18] [] 0 0 0 1 8 output_f_16594_2 (by decide) cover_f_16594_2),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16598_7 : PrefixTransition → List EndpointRow
  | (2,1,0) => []
  | (2,1,1) => []
  | _ => []

def output_f_16598_7 : List EndpointRow :=
  ([(2,1,0),(2,1,1)] : List PrefixTransition).flatMap branches_f_16598_7

theorem cover_f_16598_7 : FilteredNodeCoverage [12,11,13,18,4,13,17,18] [] 1 0 0 0 6 7 output_f_16598_7 := by
  exact filtered_node_cons 12 [11,13,18,4,13,17,18] [] 1 0 0 0 6 7 [(2,1,0),(2,1,1)] branches_f_16598_7 Q5SavedAnnotatedFilteredQuery0.local_edges_52
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 7 [11,13,18,4,13,17,18] [] 0 0 1 0 6 []
        exact filtered_prepend_outside 2 7 [11,13,18,4,13,17,18] [] 0 0 1 0 6 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 7 [11,13,18,4,13,17,18] [] 0 0 1 1 7 []
        exact filtered_prepend_outside 2 7 [11,13,18,4,13,17,18] [] 0 0 1 1 7 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16537_2 : PrefixTransition → List EndpointRow
  | (14,0,0) => []
  | (14,0,1) => []
  | _ => []

def output_f_16537_2 : List EndpointRow :=
  ([(14,0,0),(14,0,1)] : List PrefixTransition).flatMap branches_f_16537_2

theorem cover_f_16537_2 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 0 1 0 5 2 output_f_16537_2 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 0 1 0 5 2 [(14,0,0),(14,0,1)] branches_f_16537_2 local_query1035_edges_26
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 2 [18,4,13,17,18] [] 1 0 0 0 8 []
        exact filtered_prepend_outside 14 2 [18,4,13,17,18] [] 1 0 0 0 8 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 2 [18,4,13,17,18] [] 1 0 0 1 9 []
        exact filtered_prepend_outside 14 2 [18,4,13,17,18] [] 1 0 0 1 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16540_2 : PrefixTransition → List EndpointRow
  | (18,1,0) => []
  | (18,1,1) => []
  | _ => []

def output_f_16540_2 : List EndpointRow :=
  ([(18,1,0),(18,1,1)] : List PrefixTransition).flatMap branches_f_16540_2

theorem cover_f_16540_2 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 0 1 1 6 2 output_f_16540_2 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 0 1 1 6 2 [(18,1,0),(18,1,1)] branches_f_16540_2 local_query1035_edges_29
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 2 [18,4,13,17,18] [] 1 1 1 0 7 []
        exact filtered_prepend_outside 18 2 [18,4,13,17,18] [] 1 1 1 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 2 [18,4,13,17,18] [] 1 1 1 1 8 []
        exact filtered_prepend_outside 18 2 [18,4,13,17,18] [] 1 1 1 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16599_0 : PrefixTransition → List EndpointRow
  | (2,1,0) => (output_f_16537_2.map (prependEndpoint 2))
  | (2,1,1) => (output_f_16540_2.map (prependEndpoint 2))
  | _ => []

def output_f_16599_0 : List EndpointRow :=
  ([(2,1,0),(2,1,1)] : List PrefixTransition).flatMap branches_f_16599_0

theorem cover_f_16599_0 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 0 1 0 0 5 0 output_f_16599_0 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 0 1 0 0 5 0 [(2,1,0),(2,1,1)] branches_f_16599_0 local_query1035_edges_72
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 0 [13,18,4,13,17,18] [] 0 0 1 0 5 (output_f_16537_2.map (prependEndpoint 2))
        exact filtered_prepend_normal 2 0 [13,18,4,13,17,18] [] 0 0 1 0 5 output_f_16537_2 (by decide) cover_f_16537_2),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 0 [13,18,4,13,17,18] [] 0 0 1 1 6 (output_f_16540_2.map (prependEndpoint 2))
        exact filtered_prepend_normal 2 0 [13,18,4,13,17,18] [] 0 0 1 1 6 output_f_16540_2 (by decide) cover_f_16540_2),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16551_7 : PrefixTransition → List EndpointRow
  | (4,0,0) => []
  | (4,0,1) => []
  | _ => []

def output_f_16551_7 : List EndpointRow :=
  ([(4,0,0),(4,0,1)] : List PrefixTransition).flatMap branches_f_16551_7

theorem cover_f_16551_7 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 1 0 0 4 7 output_f_16551_7 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 1 0 0 4 7 [(4,0,0),(4,0,1)] branches_f_16551_7 local_query1035_edges_13
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 7 [18,4,13,17,18] [] 0 0 0 0 8 []
        exact filtered_prepend_outside 4 7 [18,4,13,17,18] [] 0 0 0 0 8 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 7 [18,4,13,17,18] [] 0 0 0 1 9 []
        exact filtered_prepend_outside 4 7 [18,4,13,17,18] [] 0 0 0 1 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16552_1 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_16552_1 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_16552_1

theorem cover_f_16552_1 : FilteredNodeCoverage [18,4,13,17,18] [] 0 1 1 0 7 1 output_f_16552_1 := by
  exact filtered_node_cons 18 [4,13,17,18] [] 0 1 1 0 7 1 [] branches_f_16552_1 local_query1035_edges_40
    (by intro edge hEdge; cases hEdge)

def branches_f_16553_1 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_16553_1 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_16553_1

theorem cover_f_16553_1 : FilteredNodeCoverage [18,4,13,17,18] [] 0 1 1 1 8 1 output_f_16553_1 := by
  exact filtered_node_cons 18 [4,13,17,18] [] 0 1 1 1 8 1 [] branches_f_16553_1 local_query1035_edges_41
    (by intro edge hEdge; cases hEdge)

def branches_f_16554_7 : PrefixTransition → List EndpointRow
  | (8,1,0) => (output_f_16552_1.map (prependEndpoint 8))
  | (8,1,1) => (output_f_16553_1.map (prependEndpoint 8))
  | _ => []

def output_f_16554_7 : List EndpointRow :=
  ([(8,1,0),(8,1,1)] : List PrefixTransition).flatMap branches_f_16554_7

theorem cover_f_16554_7 : FilteredNodeCoverage [13,18,4,13,17,18] [] 0 1 0 1 5 7 output_f_16554_7 := by
  exact filtered_node_cons 13 [18,4,13,17,18] [] 0 1 0 1 5 7 [(8,1,0),(8,1,1)] branches_f_16554_7 local_query1035_edges_16
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 7 [18,4,13,17,18] [] 0 1 1 0 7 (output_f_16552_1.map (prependEndpoint 8))
        exact filtered_prepend_normal 8 7 [18,4,13,17,18] [] 0 1 1 0 7 output_f_16552_1 (by decide) cover_f_16552_1),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 7 [18,4,13,17,18] [] 0 1 1 1 8 (output_f_16553_1.map (prependEndpoint 8))
        exact filtered_prepend_normal 8 7 [18,4,13,17,18] [] 0 1 1 1 8 output_f_16553_1 (by decide) cover_f_16553_1),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16600_0 : PrefixTransition → List EndpointRow
  | (7,0,0) => (output_f_16551_7.map (prependEndpoint 7))
  | (7,0,1) => (output_f_16554_7.map (prependEndpoint 7))
  | _ => []

def output_f_16600_0 : List EndpointRow :=
  ([(7,0,0),(7,0,1)] : List PrefixTransition).flatMap branches_f_16600_0

theorem cover_f_16600_0 : FilteredNodeCoverage [11,13,18,4,13,17,18] [] 0 1 0 1 6 0 output_f_16600_0 := by
  exact filtered_node_cons 11 [13,18,4,13,17,18] [] 0 1 0 1 6 0 [(7,0,0),(7,0,1)] branches_f_16600_0 local_query1035_edges_73
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 0 [13,18,4,13,17,18] [] 0 1 0 0 4 (output_f_16551_7.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 0 [13,18,4,13,17,18] [] 0 1 0 0 4 output_f_16551_7 (by decide) cover_f_16551_7),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 0 [13,18,4,13,17,18] [] 0 1 0 1 5 (output_f_16554_7.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 0 [13,18,4,13,17,18] [] 0 1 0 1 5 output_f_16554_7 (by decide) cover_f_16554_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16601_7 : PrefixTransition → List EndpointRow
  | (7,0,0) => (output_f_16599_0.map (prependEndpoint 7))
  | (7,0,1) => (output_f_16600_0.map (prependEndpoint 7))
  | _ => []

def output_f_16601_7 : List EndpointRow :=
  ([(7,0,0),(7,0,1)] : List PrefixTransition).flatMap branches_f_16601_7

theorem cover_f_16601_7 : FilteredNodeCoverage [12,11,13,18,4,13,17,18] [] 1 0 0 1 7 7 output_f_16601_7 := by
  exact filtered_node_cons 12 [11,13,18,4,13,17,18] [] 1 0 0 1 7 7 [(7,0,0),(7,0,1)] branches_f_16601_7 Q5SavedAnnotatedFilteredQuery0.local_edges_63
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 7 [11,13,18,4,13,17,18] [] 0 1 0 0 5 (output_f_16599_0.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 7 [11,13,18,4,13,17,18] [] 0 1 0 0 5 output_f_16599_0 (by decide) cover_f_16599_0),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 7 [11,13,18,4,13,17,18] [] 0 1 0 1 6 (output_f_16600_0.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 7 [11,13,18,4,13,17,18] [] 0 1 0 1 6 output_f_16600_0 (by decide) cover_f_16600_0),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16602_6 : PrefixTransition → List EndpointRow
  | (13,0,0) => (output_f_16598_7.map (prependEndpoint 13))
  | (13,0,1) => (output_f_16601_7.map (prependEndpoint 13))
  | _ => []

def output_f_16602_6 : List EndpointRow :=
  ([(13,0,0),(13,0,1)] : List PrefixTransition).flatMap branches_f_16602_6

theorem cover_f_16602_6 : FilteredNodeCoverage [13,12,11,13,18,4,13,17,18] [] 0 1 1 0 6 6 output_f_16602_6 := by
  exact filtered_node_cons 13 [12,11,13,18,4,13,17,18] [] 0 1 1 0 6 6 [(13,0,0),(13,0,1)] branches_f_16602_6 Q5SavedAnnotatedFilteredQuery0.local_edges_51
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 6 [12,11,13,18,4,13,17,18] [] 1 0 0 0 6 (output_f_16598_7.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 6 [12,11,13,18,4,13,17,18] [] 1 0 0 0 6 output_f_16598_7 (by decide) cover_f_16598_7),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 6 [12,11,13,18,4,13,17,18] [] 1 0 0 1 7 (output_f_16601_7.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 6 [12,11,13,18,4,13,17,18] [] 1 0 0 1 7 output_f_16601_7 (by decide) cover_f_16601_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16609_6 : PrefixTransition → List EndpointRow
  | (17,1,0) => []
  | (17,1,1) => []
  | _ => []

def output_f_16609_6 : List EndpointRow :=
  ([(17,1,0),(17,1,1)] : List PrefixTransition).flatMap branches_f_16609_6

theorem cover_f_16609_6 : FilteredNodeCoverage [13,12,11,13,18,4,13,17,18] [] 0 1 1 1 7 6 output_f_16609_6 := by
  exact filtered_node_cons 13 [12,11,13,18,4,13,17,18] [] 0 1 1 1 7 6 [(17,1,0),(17,1,1)] branches_f_16609_6 Q5SavedAnnotatedFilteredQuery0.local_edges_66
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 6 [12,11,13,18,4,13,17,18] [] 1 1 1 0 5 []
        exact filtered_prepend_outside 17 6 [12,11,13,18,4,13,17,18] [] 1 1 1 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 6 [12,11,13,18,4,13,17,18] [] 1 1 1 1 6 []
        exact filtered_prepend_outside 17 6 [12,11,13,18,4,13,17,18] [] 1 1 1 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_16610_1 : PrefixTransition → List EndpointRow
  | (7,1,0) => (output_f_16602_6.map (prependEndpoint 7))
  | (7,1,1) => (output_f_16609_6.map (prependEndpoint 7))
  | _ => []

def output_f_16610_1 : List EndpointRow :=
  ([(7,1,0),(7,1,1)] : List PrefixTransition).flatMap branches_f_16610_1

theorem cover_f_16610_1 : FilteredNodeCoverage [8,13,12,11,13,18,4,13,17,18] [] 1 0 0 1 2 1 output_f_16610_1 := by
  exact filtered_node_cons 8 [13,12,11,13,18,4,13,17,18] [] 1 0 0 1 2 1 [(7,1,0),(7,1,1)] branches_f_16610_1 Q5SavedAnnotatedFilteredQuery0.local_edges_50
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [13,12,11,13,18,4,13,17,18] [] 0 1 1 0 6 (output_f_16602_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [13,12,11,13,18,4,13,17,18] [] 0 1 1 0 6 output_f_16602_6 (by decide) cover_f_16602_6),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [13,12,11,13,18,4,13,17,18] [] 0 1 1 1 7 (output_f_16609_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [13,12,11,13,18,4,13,17,18] [] 0 1 1 1 7 output_f_16609_6 (by decide) cover_f_16609_6),(by intro edge hEdge; cases hEdge)⟩)⟩)

def memoOutputs : List EndpointRow := output_f_16595_1++output_f_16610_1

theorem memo_output_rows :
    memoOutputs.all (fun row => decide (row∈savedOutputs))=true := by
  decide +kernel

theorem saved_query1035_memoized_coverage :
    FilteredEndpointCoverage [8,13,12,11,13,18,4,13,17,18] [] 1 0 1 1
      savedOutputs := by
  have hRoots := filtered_roots_union [8,13,12,11,13,18,4,13,17,18] [] 1 0 1 1
    output_f_16595_1 output_f_16610_1 cover_f_16595_1 cover_f_16610_1
  intro row hRow hCheck
  have hMem : row∈memoOutputs := hRoots row hRow hCheck
  exact of_decide_eq_true ((List.all_eq_true.mp memo_output_rows) row hMem)

end Q5MemoizedFilteredQuery1035
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_4
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_13
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_16
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_18
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_19
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_20
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_21
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_22
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_23
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_24
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_26
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_29
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_30
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_40
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_41
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_42
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_43
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_44
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_45
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_48
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_49
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_61
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_64
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_65
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_72
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.local_query1035_edges_73
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16537_0
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16540_0
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16541_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16551_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16552_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16553_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16554_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16555_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16556_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16557_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_146
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_15797
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_150
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_147
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_15798
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_16529
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_15800
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_15801
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_16530
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_16531
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_16532
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_15805
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_144
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_145
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_15806
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_16533
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_o_16534
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16535_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16558_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16559_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16562_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16563_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16577_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16578_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16579_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16582_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16585_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16586_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16593_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16594_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16595_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16598_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16537_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16540_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16599_0
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16551_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16552_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16553_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16554_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16600_0
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16601_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16602_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16609_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.cover_f_16610_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.memo_output_rows
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1035.saved_query1035_memoized_coverage
