import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSavedAnnotatedFilteredQuery0

/-! Memoized terminal-state coverage over the immutable saved query1 DAG.
Transitions reuse accepted local facts or new one-cell certificates. No inverse
or accumulated-word checker is reduced by these node coverage proofs.
The final finite goal contains only named list constructors and membership.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open EarlyOddCarryAnnotatedPredecessors PhaseFiveAnnotatedFiniteCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q5MemoizedFilteredQuery1

def savedOutputs : List EndpointRow :=
  [([3,7,13,9,8,10,5,11,14,14],0,0),
   ([3,7,13,9,8,14,15,11,4,9],1,0),
   ([3,7,13,9,8,14,15,15,14,14],0,0)]

theorem local_query1_edges_0 :
    prefixPortTransitions 0 [] 1 0 0 0 1=[] := by
  decide +kernel

theorem local_query1_edges_1 :
    prefixPortTransitions 0 [] 1 0 0 1 2=[] := by
  decide +kernel

theorem local_query1_edges_2 :
    prefixPortTransitions 4 [] 1 0 1 0 3=[(10,0,0),(10,0,1)] := by
  decide +kernel

theorem local_query1_edges_3 :
    prefixPortTransitions 0 [] 1 1 1 0 0=[(14,0,0)] := by
  decide +kernel

theorem local_query1_edges_4 :
    prefixPortTransitions 0 [] 1 1 1 1 1=[] := by
  decide +kernel

theorem local_query1_edges_5 :
    prefixPortTransitions 4 [] 1 0 1 1 4=[(14,1,0),(14,1,1)] := by
  decide +kernel

theorem local_query1_edges_10 :
    prefixPortTransitions 0 [] 0 1 1 0 0=[(9,1,0),(14,1,0)] := by
  decide +kernel

theorem local_query1_edges_11 :
    prefixPortTransitions 0 [] 0 1 1 1 1=[] := by
  decide +kernel

theorem local_query1_edges_36 :
    prefixPortTransitions 3 [] 0 1 1 1 0=[(16,0,0),(16,0,1)] := by
  decide +kernel

theorem local_query1_edges_39 :
    prefixPortTransitions 3 [] 1 0 0 0 0=[(1,0,0),(1,0,1)] := by
  decide +kernel

theorem local_query1_edges_40 :
    prefixPortTransitions 6 [] 0 1 1 0 2=[(11,1,0),(11,1,1)] := by
  decide +kernel

theorem local_query1_edges_41 :
    prefixPortTransitions 6 [] 0 1 1 1 3=[(16,0,0),(16,0,1)] := by
  decide +kernel

theorem local_query1_edges_42 :
    prefixPortTransitions 3 [] 1 0 0 1 1=[(5,1,0),(5,1,1)] := by
  decide +kernel

theorem local_query1_edges_43 :
    prefixPortTransitions 4 [] 1 0 0 0 3=[(0,0,0),(0,0,1)] := by
  decide +kernel

theorem local_query1_edges_44 :
    prefixPortTransitions 4 [] 1 0 0 1 4=[(4,1,0),(4,1,1)] := by
  decide +kernel

theorem local_query1_edges_45 :
    prefixPortTransitions 6 [] 1 1 1 0 2=[(11,0,0),(11,0,1)] := by
  decide +kernel

theorem local_query1_edges_46 :
    prefixPortTransitions 4 [] 1 1 1 0 2=[(10,0,0),(10,0,1)] := by
  decide +kernel

theorem local_query1_edges_47 :
    prefixPortTransitions 4 [] 1 1 1 1 3=[(14,1,0),(14,1,1)] := by
  decide +kernel

theorem local_query1_edges_48 :
    prefixPortTransitions 6 [] 1 1 1 1 3=[(15,1,0),(15,1,1)] := by
  decide +kernel

theorem local_query1_edges_49 :
    prefixPortTransitions 3 [] 1 1 1 1 0=[(15,1,0),(15,1,1)] := by
  decide +kernel

def branches_f_89_2 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_89_2 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_89_2

theorem cover_f_89_2 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 0 0 0 0 6 2 output_f_89_2 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 0 0 0 0 6 2 [] branches_f_89_2 Q5SavedAnnotatedFilteredQuery0.local_edges_3
    (by intro edge hEdge; cases hEdge)

def branches_f_90_2 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_90_2 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_90_2

theorem cover_f_90_2 : FilteredNodeCoverage [8,9,3,6,4,0] [] 0 0 1 1 0 2 output_f_90_2 := by
  exact filtered_node_cons 8 [9,3,6,4,0] [] 0 0 1 1 0 2 [] branches_f_90_2 Q5SavedAnnotatedFilteredQuery0.local_edges_5
    (by intro edge hEdge; cases hEdge)

def branches_f_91_2 : PrefixTransition → List EndpointRow
  | (4,1,1) => (output_f_90_2.map (prependEndpoint 4))
  | _ => []

def output_f_91_2 : List EndpointRow :=
  ([(4,1,1)] : List PrefixTransition).flatMap branches_f_91_2

theorem cover_f_91_2 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 0 0 0 1 7 2 output_f_91_2 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 0 0 0 1 7 2 [(4,1,1)] branches_f_91_2 Q5SavedAnnotatedFilteredQuery0.local_edges_4
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 2 [8,9,3,6,4,0] [] 0 0 1 1 0 (output_f_90_2.map (prependEndpoint 4))
        exact filtered_prepend_normal 4 2 [8,9,3,6,4,0] [] 0 0 1 1 0 output_f_90_2 (by decide) cover_f_90_2),(by intro edge hEdge; cases hEdge)⟩)

def branches_f_92_1 : PrefixTransition → List EndpointRow
  | (3,0,0) => (output_f_89_2.map (prependEndpoint 3))
  | (3,0,1) => (output_f_91_2.map (prependEndpoint 3))
  | _ => []

def output_f_92_1 : List EndpointRow :=
  ([(3,0,0),(3,0,1)] : List PrefixTransition).flatMap branches_f_92_1

theorem cover_f_92_1 : FilteredNodeCoverage [12,16,8,9,3,6,4,0] [] 0 0 0 0 6 1 output_f_92_1 := by
  exact filtered_node_cons 12 [16,8,9,3,6,4,0] [] 0 0 0 0 6 1 [(3,0,0),(3,0,1)] branches_f_92_1 Q5SavedAnnotatedFilteredQuery0.local_edges_2
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [16,8,9,3,6,4,0] [] 0 0 0 0 6 (output_f_89_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [16,8,9,3,6,4,0] [] 0 0 0 0 6 output_f_89_2 (by decide) cover_f_89_2),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [16,8,9,3,6,4,0] [] 0 0 0 1 7 (output_f_91_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [16,8,9,3,6,4,0] [] 0 0 0 1 7 output_f_91_2 (by decide) cover_f_91_2),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_93_6 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_93_6 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_93_6

theorem cover_f_93_6 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 0 1 1 0 5 6 output_f_93_6 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 0 1 1 0 5 6 [] branches_f_93_6 Q5SavedAnnotatedFilteredQuery0.local_edges_7
    (by intro edge hEdge; cases hEdge)

def branches_f_94_6 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_94_6 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_94_6

theorem cover_f_94_6 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 0 1 1 1 6 6 output_f_94_6 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 0 1 1 1 6 6 [] branches_f_94_6 Q5SavedAnnotatedFilteredQuery0.local_edges_8
    (by intro edge hEdge; cases hEdge)

def branches_f_95_1 : PrefixTransition → List EndpointRow
  | (7,1,0) => (output_f_93_6.map (prependEndpoint 7))
  | (7,1,1) => (output_f_94_6.map (prependEndpoint 7))
  | _ => []

def output_f_95_1 : List EndpointRow :=
  ([(7,1,0),(7,1,1)] : List PrefixTransition).flatMap branches_f_95_1

theorem cover_f_95_1 : FilteredNodeCoverage [12,16,8,9,3,6,4,0] [] 0 0 0 1 7 1 output_f_95_1 := by
  exact filtered_node_cons 12 [16,8,9,3,6,4,0] [] 0 0 0 1 7 1 [(7,1,0),(7,1,1)] branches_f_95_1 Q5SavedAnnotatedFilteredQuery0.local_edges_6
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [16,8,9,3,6,4,0] [] 0 1 1 0 5 (output_f_93_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [16,8,9,3,6,4,0] [] 0 1 1 0 5 output_f_93_6 (by decide) cover_f_93_6),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [16,8,9,3,6,4,0] [] 0 1 1 1 6 (output_f_94_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [16,8,9,3,6,4,0] [] 0 1 1 1 6 output_f_94_6 (by decide) cover_f_94_6),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_96_2 : PrefixTransition → List EndpointRow
  | (3,0,0) => (output_f_92_1.map (prependEndpoint 3))
  | (3,0,1) => (output_f_95_1.map (prependEndpoint 3))
  | _ => []

def output_f_96_2 : List EndpointRow :=
  ([(3,0,0),(3,0,1)] : List PrefixTransition).flatMap branches_f_96_2

theorem cover_f_96_2 : FilteredNodeCoverage [13,12,16,8,9,3,6,4,0] [] 0 0 0 0 7 2 output_f_96_2 := by
  exact filtered_node_cons 13 [12,16,8,9,3,6,4,0] [] 0 0 0 0 7 2 [(3,0,0),(3,0,1)] branches_f_96_2 Q5SavedAnnotatedFilteredQuery0.local_edges_1
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 2 [12,16,8,9,3,6,4,0] [] 0 0 0 0 6 (output_f_92_1.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 2 [12,16,8,9,3,6,4,0] [] 0 0 0 0 6 output_f_92_1 (by decide) cover_f_92_1),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 2 [12,16,8,9,3,6,4,0] [] 0 0 0 1 7 (output_f_95_1.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 2 [12,16,8,9,3,6,4,0] [] 0 0 0 1 7 output_f_95_1 (by decide) cover_f_95_1),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_97_8 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_97_8 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_97_8

theorem cover_f_97_8 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 1 0 0 0 6 8 output_f_97_8 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 1 0 0 0 6 8 [] branches_f_97_8 Q5SavedAnnotatedFilteredQuery0.local_edges_11
    (by intro edge hEdge; cases hEdge)

def branches_f_144_3 : PrefixTransition → List EndpointRow
  | (1,0,0) => []
  | (1,0,1) => []
  | _ => []

def output_f_144_3 : List EndpointRow :=
  ([(1,0,0),(1,0,1)] : List PrefixTransition).flatMap branches_f_144_3

theorem cover_f_144_3 : FilteredNodeCoverage [3,6,4,0] [] 1 0 0 0 0 3 output_f_144_3 := by
  exact filtered_node_cons 3 [6,4,0] [] 1 0 0 0 0 3 [(1,0,0),(1,0,1)] branches_f_144_3 local_query1_edges_39
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 3 [6,4,0] [] 0 0 0 0 3 []
        exact filtered_prepend_outside 1 3 [6,4,0] [] 0 0 0 0 3 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 3 [6,4,0] [] 0 0 0 1 4 []
        exact filtered_prepend_outside 1 3 [6,4,0] [] 0 0 0 1 4 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_98_1 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_98_1 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_98_1

theorem cover_f_98_1 : FilteredNodeCoverage [0] [] 1 0 0 0 1 1 output_f_98_1 := by
  exact filtered_node_cons 0 [] [] 1 0 0 0 1 1 [] branches_f_98_1 local_query1_edges_0
    (by intro edge hEdge; cases hEdge)

def branches_f_99_1 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_99_1 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_99_1

theorem cover_f_99_1 : FilteredNodeCoverage [0] [] 1 0 0 1 2 1 output_f_99_1 := by
  exact filtered_node_cons 0 [] [] 1 0 0 1 2 1 [] branches_f_99_1 local_query1_edges_1
    (by intro edge hEdge; cases hEdge)

def branches_f_100_9 : PrefixTransition → List EndpointRow
  | (10,0,0) => (output_f_98_1.map (prependEndpoint 10))
  | (10,0,1) => (output_f_99_1.map (prependEndpoint 10))
  | _ => []

def output_f_100_9 : List EndpointRow :=
  ([(10,0,0),(10,0,1)] : List PrefixTransition).flatMap branches_f_100_9

theorem cover_f_100_9 : FilteredNodeCoverage [4,0] [] 1 0 1 0 3 9 output_f_100_9 := by
  exact filtered_node_cons 4 [0] [] 1 0 1 0 3 9 [(10,0,0),(10,0,1)] branches_f_100_9 local_query1_edges_2
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 9 [0] [] 1 0 0 0 1 (output_f_98_1.map (prependEndpoint 10))
        exact filtered_prepend_normal 10 9 [0] [] 1 0 0 0 1 output_f_98_1 (by decide) cover_f_98_1),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 9 [0] [] 1 0 0 1 2 (output_f_99_1.map (prependEndpoint 10))
        exact filtered_prepend_normal 10 9 [0] [] 1 0 0 1 2 output_f_99_1 (by decide) cover_f_99_1),(by intro edge hEdge; cases hEdge)⟩)⟩)

def output_f_101_9 : List EndpointRow := [([],0,0)]

theorem cover_f_101_9 : FilteredNodeCoverage [] [] 1 1 0 0 9 9 output_f_101_9 := by
  exact filtered_node_nil [] 1 1 0 0 9 9 output_f_101_9
    (by exact List.mem_cons_self)

def branches_f_102_5 : PrefixTransition → List EndpointRow
  | (14,0,0) => (output_f_101_9.map (prependEndpoint 14))
  | _ => []

def output_f_102_5 : List EndpointRow :=
  ([(14,0,0)] : List PrefixTransition).flatMap branches_f_102_5

theorem cover_f_102_5 : FilteredNodeCoverage [0] [] 1 1 1 0 0 5 output_f_102_5 := by
  exact filtered_node_cons 0 [] [] 1 1 1 0 0 5 [(14,0,0)] branches_f_102_5 local_query1_edges_3
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 5 [] [] 1 1 0 0 9 (output_f_101_9.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 5 [] [] 1 1 0 0 9 output_f_101_9 (by decide) cover_f_101_9),(by intro edge hEdge; cases hEdge)⟩)

def branches_f_103_5 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_103_5 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_103_5

theorem cover_f_103_5 : FilteredNodeCoverage [0] [] 1 1 1 1 1 5 output_f_103_5 := by
  exact filtered_node_cons 0 [] [] 1 1 1 1 1 5 [] branches_f_103_5 local_query1_edges_4
    (by intro edge hEdge; cases hEdge)

def branches_f_104_9 : PrefixTransition → List EndpointRow
  | (14,1,0) => (output_f_102_5.map (prependEndpoint 14))
  | (14,1,1) => (output_f_103_5.map (prependEndpoint 14))
  | _ => []

def output_f_104_9 : List EndpointRow :=
  ([(14,1,0),(14,1,1)] : List PrefixTransition).flatMap branches_f_104_9

theorem cover_f_104_9 : FilteredNodeCoverage [4,0] [] 1 0 1 1 4 9 output_f_104_9 := by
  exact filtered_node_cons 4 [0] [] 1 0 1 1 4 9 [(14,1,0),(14,1,1)] branches_f_104_9 local_query1_edges_5
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 9 [0] [] 1 1 1 0 0 (output_f_102_5.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 9 [0] [] 1 1 1 0 0 output_f_102_5 (by decide) cover_f_102_5),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 9 [0] [] 1 1 1 1 1 (output_f_103_5.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 9 [0] [] 1 1 1 1 1 output_f_103_5 (by decide) cover_f_103_5),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_145_2 : PrefixTransition → List EndpointRow
  | (11,1,0) => (output_f_100_9.map (prependEndpoint 11))
  | (11,1,1) => (output_f_104_9.map (prependEndpoint 11))
  | _ => []

def output_f_145_2 : List EndpointRow :=
  ([(11,1,0),(11,1,1)] : List PrefixTransition).flatMap branches_f_145_2

theorem cover_f_145_2 : FilteredNodeCoverage [6,4,0] [] 0 1 1 0 2 2 output_f_145_2 := by
  exact filtered_node_cons 6 [4,0] [] 0 1 1 0 2 2 [(11,1,0),(11,1,1)] branches_f_145_2 local_query1_edges_40
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 2 [4,0] [] 1 0 1 0 3 (output_f_100_9.map (prependEndpoint 11))
        exact filtered_prepend_normal 11 2 [4,0] [] 1 0 1 0 3 output_f_100_9 (by decide) cover_f_100_9),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 2 [4,0] [] 1 0 1 1 4 (output_f_104_9.map (prependEndpoint 11))
        exact filtered_prepend_normal 11 2 [4,0] [] 1 0 1 1 4 output_f_104_9 (by decide) cover_f_104_9),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_146_2 : PrefixTransition → List EndpointRow
  | (16,0,0) => []
  | (16,0,1) => []
  | _ => []

def output_f_146_2 : List EndpointRow :=
  ([(16,0,0),(16,0,1)] : List PrefixTransition).flatMap branches_f_146_2

theorem cover_f_146_2 : FilteredNodeCoverage [6,4,0] [] 0 1 1 1 3 2 output_f_146_2 := by
  exact filtered_node_cons 6 [4,0] [] 0 1 1 1 3 2 [(16,0,0),(16,0,1)] branches_f_146_2 local_query1_edges_41
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 2 [4,0] [] 1 1 0 0 2 []
        exact filtered_prepend_outside 16 2 [4,0] [] 1 1 0 0 2 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 2 [4,0] [] 1 1 0 1 3 []
        exact filtered_prepend_outside 16 2 [4,0] [] 1 1 0 1 3 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_147_3 : PrefixTransition → List EndpointRow
  | (5,1,0) => (output_f_145_2.map (prependEndpoint 5))
  | (5,1,1) => (output_f_146_2.map (prependEndpoint 5))
  | _ => []

def output_f_147_3 : List EndpointRow :=
  ([(5,1,0),(5,1,1)] : List PrefixTransition).flatMap branches_f_147_3

theorem cover_f_147_3 : FilteredNodeCoverage [3,6,4,0] [] 1 0 0 1 1 3 output_f_147_3 := by
  exact filtered_node_cons 3 [6,4,0] [] 1 0 0 1 1 3 [(5,1,0),(5,1,1)] branches_f_147_3 local_query1_edges_42
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 3 [6,4,0] [] 0 1 1 0 2 (output_f_145_2.map (prependEndpoint 5))
        exact filtered_prepend_normal 5 3 [6,4,0] [] 0 1 1 0 2 output_f_145_2 (by decide) cover_f_145_2),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 3 [6,4,0] [] 0 1 1 1 3 (output_f_146_2.map (prependEndpoint 5))
        exact filtered_prepend_normal 5 3 [6,4,0] [] 0 1 1 1 3 output_f_146_2 (by decide) cover_f_146_2),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_148_7 : PrefixTransition → List EndpointRow
  | (10,0,0) => (output_f_144_3.map (prependEndpoint 10))
  | (10,0,1) => (output_f_147_3.map (prependEndpoint 10))
  | _ => []

def output_f_148_7 : List EndpointRow :=
  ([(10,0,0),(10,0,1)] : List PrefixTransition).flatMap branches_f_148_7

theorem cover_f_148_7 : FilteredNodeCoverage [9,3,6,4,0] [] 0 1 1 0 8 7 output_f_148_7 := by
  exact filtered_node_cons 9 [3,6,4,0] [] 0 1 1 0 8 7 [(10,0,0),(10,0,1)] branches_f_148_7 Q5SavedAnnotatedFilteredQuery0.local_edges_36
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 7 [3,6,4,0] [] 1 0 0 0 0 (output_f_144_3.map (prependEndpoint 10))
        exact filtered_prepend_normal 10 7 [3,6,4,0] [] 1 0 0 0 0 output_f_144_3 (by decide) cover_f_144_3),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 7 [3,6,4,0] [] 1 0 0 1 1 (output_f_147_3.map (prependEndpoint 10))
        exact filtered_prepend_normal 10 7 [3,6,4,0] [] 1 0 0 1 1 output_f_147_3 (by decide) cover_f_147_3),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_139_2 : PrefixTransition → List EndpointRow
  | (16,0,0) => []
  | (16,0,1) => []
  | _ => []

def output_f_139_2 : List EndpointRow :=
  ([(16,0,0),(16,0,1)] : List PrefixTransition).flatMap branches_f_139_2

theorem cover_f_139_2 : FilteredNodeCoverage [3,6,4,0] [] 0 1 1 1 0 2 output_f_139_2 := by
  exact filtered_node_cons 3 [6,4,0] [] 0 1 1 1 0 2 [(16,0,0),(16,0,1)] branches_f_139_2 local_query1_edges_36
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 2 [6,4,0] [] 1 1 0 0 2 []
        exact filtered_prepend_outside 16 2 [6,4,0] [] 1 1 0 0 2 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 2 [6,4,0] [] 1 1 0 1 3 []
        exact filtered_prepend_outside 16 2 [6,4,0] [] 1 1 0 1 3 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_149_3 : PrefixTransition → List EndpointRow
  | (0,0,0) => []
  | (0,0,1) => []
  | _ => []

def output_f_149_3 : List EndpointRow :=
  ([(0,0,0),(0,0,1)] : List PrefixTransition).flatMap branches_f_149_3

theorem cover_f_149_3 : FilteredNodeCoverage [4,0] [] 1 0 0 0 3 3 output_f_149_3 := by
  exact filtered_node_cons 4 [0] [] 1 0 0 0 3 3 [(0,0,0),(0,0,1)] branches_f_149_3 local_query1_edges_43
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 3 [0] [] 0 0 0 0 1 []
        exact filtered_prepend_outside 0 3 [0] [] 0 0 0 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 3 [0] [] 0 0 0 1 2 []
        exact filtered_prepend_outside 0 3 [0] [] 0 0 0 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def output_f_109_8 : List EndpointRow := [([],1,0)]

theorem cover_f_109_8 : FilteredNodeCoverage [] [] 0 1 1 0 9 8 output_f_109_8 := by
  exact filtered_node_nil [] 0 1 1 0 9 8 output_f_109_8
    (by exact List.mem_cons_self)

def branches_f_111_1 : PrefixTransition → List EndpointRow
  | (9,1,0) => (output_f_109_8.map (prependEndpoint 9))
  | (14,1,0) => []
  | _ => []

def output_f_111_1 : List EndpointRow :=
  ([(9,1,0),(14,1,0)] : List PrefixTransition).flatMap branches_f_111_1

theorem cover_f_111_1 : FilteredNodeCoverage [0] [] 0 1 1 0 0 1 output_f_111_1 := by
  exact filtered_node_cons 0 [] [] 0 1 1 0 0 1 [(9,1,0),(14,1,0)] branches_f_111_1 local_query1_edges_10
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 [] [] 0 1 1 0 9 (output_f_109_8.map (prependEndpoint 9))
        exact filtered_prepend_normal 9 1 [] [] 0 1 1 0 9 output_f_109_8 (by decide) cover_f_109_8),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 1 [] [] 1 1 1 0 9 []
        exact filtered_prepend_outside 14 1 [] [] 1 1 1 0 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_112_1 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_112_1 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_112_1

theorem cover_f_112_1 : FilteredNodeCoverage [0] [] 0 1 1 1 1 1 output_f_112_1 := by
  exact filtered_node_cons 0 [] [] 0 1 1 1 1 1 [] branches_f_112_1 local_query1_edges_11
    (by intro edge hEdge; cases hEdge)

def branches_f_150_3 : PrefixTransition → List EndpointRow
  | (4,1,0) => (output_f_111_1.map (prependEndpoint 4))
  | (4,1,1) => (output_f_112_1.map (prependEndpoint 4))
  | _ => []

def output_f_150_3 : List EndpointRow :=
  ([(4,1,0),(4,1,1)] : List PrefixTransition).flatMap branches_f_150_3

theorem cover_f_150_3 : FilteredNodeCoverage [4,0] [] 1 0 0 1 4 3 output_f_150_3 := by
  exact filtered_node_cons 4 [0] [] 1 0 0 1 4 3 [(4,1,0),(4,1,1)] branches_f_150_3 local_query1_edges_44
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 3 [0] [] 0 1 1 0 0 (output_f_111_1.map (prependEndpoint 4))
        exact filtered_prepend_normal 4 3 [0] [] 0 1 1 0 0 output_f_111_1 (by decide) cover_f_111_1),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 3 [0] [] 0 1 1 1 1 (output_f_112_1.map (prependEndpoint 4))
        exact filtered_prepend_normal 4 3 [0] [] 0 1 1 1 1 output_f_112_1 (by decide) cover_f_112_1),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_151_8 : PrefixTransition → List EndpointRow
  | (11,0,0) => (output_f_149_3.map (prependEndpoint 11))
  | (11,0,1) => (output_f_150_3.map (prependEndpoint 11))
  | _ => []

def output_f_151_8 : List EndpointRow :=
  ([(11,0,0),(11,0,1)] : List PrefixTransition).flatMap branches_f_151_8

theorem cover_f_151_8 : FilteredNodeCoverage [6,4,0] [] 1 1 1 0 2 8 output_f_151_8 := by
  exact filtered_node_cons 6 [4,0] [] 1 1 1 0 2 8 [(11,0,0),(11,0,1)] branches_f_151_8 local_query1_edges_45
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 8 [4,0] [] 1 0 0 0 3 (output_f_149_3.map (prependEndpoint 11))
        exact filtered_prepend_normal 11 8 [4,0] [] 1 0 0 0 3 output_f_149_3 (by decide) cover_f_149_3),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 8 [4,0] [] 1 0 0 1 4 (output_f_150_3.map (prependEndpoint 11))
        exact filtered_prepend_normal 11 8 [4,0] [] 1 0 0 1 4 output_f_150_3 (by decide) cover_f_150_3),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_98_3 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_98_3 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_98_3

theorem cover_f_98_3 : FilteredNodeCoverage [0] [] 1 0 0 0 1 3 output_f_98_3 := by
  exact filtered_node_cons 0 [] [] 1 0 0 0 1 3 [] branches_f_98_3 local_query1_edges_0
    (by intro edge hEdge; cases hEdge)

def branches_f_99_3 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_99_3 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_99_3

theorem cover_f_99_3 : FilteredNodeCoverage [0] [] 1 0 0 1 2 3 output_f_99_3 := by
  exact filtered_node_cons 0 [] [] 1 0 0 1 2 3 [] branches_f_99_3 local_query1_edges_1
    (by intro edge hEdge; cases hEdge)

def branches_f_152_7 : PrefixTransition → List EndpointRow
  | (10,0,0) => (output_f_98_3.map (prependEndpoint 10))
  | (10,0,1) => (output_f_99_3.map (prependEndpoint 10))
  | _ => []

def output_f_152_7 : List EndpointRow :=
  ([(10,0,0),(10,0,1)] : List PrefixTransition).flatMap branches_f_152_7

theorem cover_f_152_7 : FilteredNodeCoverage [4,0] [] 1 1 1 0 2 7 output_f_152_7 := by
  exact filtered_node_cons 4 [0] [] 1 1 1 0 2 7 [(10,0,0),(10,0,1)] branches_f_152_7 local_query1_edges_46
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 7 [0] [] 1 0 0 0 1 (output_f_98_3.map (prependEndpoint 10))
        exact filtered_prepend_normal 10 7 [0] [] 1 0 0 0 1 output_f_98_3 (by decide) cover_f_98_3),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 7 [0] [] 1 0 0 1 2 (output_f_99_3.map (prependEndpoint 10))
        exact filtered_prepend_normal 10 7 [0] [] 1 0 0 1 2 output_f_99_3 (by decide) cover_f_99_3),(by intro edge hEdge; cases hEdge)⟩)⟩)

def output_f_101_7 : List EndpointRow := [([],0,0)]

theorem cover_f_101_7 : FilteredNodeCoverage [] [] 1 1 0 0 9 7 output_f_101_7 := by
  exact filtered_node_nil [] 1 1 0 0 9 7 output_f_101_7
    (by exact List.mem_cons_self)

def branches_f_102_7 : PrefixTransition → List EndpointRow
  | (14,0,0) => (output_f_101_7.map (prependEndpoint 14))
  | _ => []

def output_f_102_7 : List EndpointRow :=
  ([(14,0,0)] : List PrefixTransition).flatMap branches_f_102_7

theorem cover_f_102_7 : FilteredNodeCoverage [0] [] 1 1 1 0 0 7 output_f_102_7 := by
  exact filtered_node_cons 0 [] [] 1 1 1 0 0 7 [(14,0,0)] branches_f_102_7 local_query1_edges_3
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 7 [] [] 1 1 0 0 9 (output_f_101_7.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 7 [] [] 1 1 0 0 9 output_f_101_7 (by decide) cover_f_101_7),(by intro edge hEdge; cases hEdge)⟩)

def branches_f_103_7 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_103_7 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_103_7

theorem cover_f_103_7 : FilteredNodeCoverage [0] [] 1 1 1 1 1 7 output_f_103_7 := by
  exact filtered_node_cons 0 [] [] 1 1 1 1 1 7 [] branches_f_103_7 local_query1_edges_4
    (by intro edge hEdge; cases hEdge)

def branches_f_153_7 : PrefixTransition → List EndpointRow
  | (14,1,0) => (output_f_102_7.map (prependEndpoint 14))
  | (14,1,1) => (output_f_103_7.map (prependEndpoint 14))
  | _ => []

def output_f_153_7 : List EndpointRow :=
  ([(14,1,0),(14,1,1)] : List PrefixTransition).flatMap branches_f_153_7

theorem cover_f_153_7 : FilteredNodeCoverage [4,0] [] 1 1 1 1 3 7 output_f_153_7 := by
  exact filtered_node_cons 4 [0] [] 1 1 1 1 3 7 [(14,1,0),(14,1,1)] branches_f_153_7 local_query1_edges_47
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 7 [0] [] 1 1 1 0 0 (output_f_102_7.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 7 [0] [] 1 1 1 0 0 output_f_102_7 (by decide) cover_f_102_7),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 7 [0] [] 1 1 1 1 1 (output_f_103_7.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 7 [0] [] 1 1 1 1 1 output_f_103_7 (by decide) cover_f_103_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_154_8 : PrefixTransition → List EndpointRow
  | (15,1,0) => (output_f_152_7.map (prependEndpoint 15))
  | (15,1,1) => (output_f_153_7.map (prependEndpoint 15))
  | _ => []

def output_f_154_8 : List EndpointRow :=
  ([(15,1,0),(15,1,1)] : List PrefixTransition).flatMap branches_f_154_8

theorem cover_f_154_8 : FilteredNodeCoverage [6,4,0] [] 1 1 1 1 3 8 output_f_154_8 := by
  exact filtered_node_cons 6 [4,0] [] 1 1 1 1 3 8 [(15,1,0),(15,1,1)] branches_f_154_8 local_query1_edges_48
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 8 [4,0] [] 1 1 1 0 2 (output_f_152_7.map (prependEndpoint 15))
        exact filtered_prepend_normal 15 8 [4,0] [] 1 1 1 0 2 output_f_152_7 (by decide) cover_f_152_7),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 8 [4,0] [] 1 1 1 1 3 (output_f_153_7.map (prependEndpoint 15))
        exact filtered_prepend_normal 15 8 [4,0] [] 1 1 1 1 3 output_f_153_7 (by decide) cover_f_153_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_155_7 : PrefixTransition → List EndpointRow
  | (15,1,0) => (output_f_151_8.map (prependEndpoint 15))
  | (15,1,1) => (output_f_154_8.map (prependEndpoint 15))
  | _ => []

def output_f_155_7 : List EndpointRow :=
  ([(15,1,0),(15,1,1)] : List PrefixTransition).flatMap branches_f_155_7

theorem cover_f_155_7 : FilteredNodeCoverage [3,6,4,0] [] 1 1 1 1 0 7 output_f_155_7 := by
  exact filtered_node_cons 3 [6,4,0] [] 1 1 1 1 0 7 [(15,1,0),(15,1,1)] branches_f_155_7 local_query1_edges_49
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 7 [6,4,0] [] 1 1 1 0 2 (output_f_151_8.map (prependEndpoint 15))
        exact filtered_prepend_normal 15 7 [6,4,0] [] 1 1 1 0 2 output_f_151_8 (by decide) cover_f_151_8),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 7 [6,4,0] [] 1 1 1 1 3 (output_f_154_8.map (prependEndpoint 15))
        exact filtered_prepend_normal 15 7 [6,4,0] [] 1 1 1 1 3 output_f_154_8 (by decide) cover_f_154_8),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_156_7 : PrefixTransition → List EndpointRow
  | (9,1,1) => (output_f_139_2.map (prependEndpoint 9))
  | (14,1,1) => (output_f_155_7.map (prependEndpoint 14))
  | _ => []

def output_f_156_7 : List EndpointRow :=
  ([(9,1,1),(14,1,1)] : List PrefixTransition).flatMap branches_f_156_7

theorem cover_f_156_7 : FilteredNodeCoverage [9,3,6,4,0] [] 0 1 1 1 9 7 output_f_156_7 := by
  exact filtered_node_cons 9 [3,6,4,0] [] 0 1 1 1 9 7 [(9,1,1),(14,1,1)] branches_f_156_7 Q5SavedAnnotatedFilteredQuery0.local_edges_43
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 7 [3,6,4,0] [] 0 1 1 1 0 (output_f_139_2.map (prependEndpoint 9))
        exact filtered_prepend_normal 9 7 [3,6,4,0] [] 0 1 1 1 0 output_f_139_2 (by decide) cover_f_139_2),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 7 [3,6,4,0] [] 1 1 1 1 0 (output_f_155_7.map (prependEndpoint 14))
        exact filtered_prepend_normal 14 7 [3,6,4,0] [] 1 1 1 1 0 output_f_155_7 (by decide) cover_f_155_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_157_1 : PrefixTransition → List EndpointRow
  | (8,1,0) => (output_f_148_7.map (prependEndpoint 8))
  | (8,1,1) => (output_f_156_7.map (prependEndpoint 8))
  | _ => []

def output_f_157_1 : List EndpointRow :=
  ([(8,1,0),(8,1,1)] : List PrefixTransition).flatMap branches_f_157_1

theorem cover_f_157_1 : FilteredNodeCoverage [8,9,3,6,4,0] [] 1 0 0 1 0 1 output_f_157_1 := by
  exact filtered_node_cons 8 [9,3,6,4,0] [] 1 0 0 1 0 1 [(8,1,0),(8,1,1)] branches_f_157_1 Q5SavedAnnotatedFilteredQuery0.local_edges_35
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 [9,3,6,4,0] [] 0 1 1 0 8 (output_f_148_7.map (prependEndpoint 8))
        exact filtered_prepend_normal 8 1 [9,3,6,4,0] [] 0 1 1 0 8 output_f_148_7 (by decide) cover_f_148_7),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 [9,3,6,4,0] [] 0 1 1 1 9 (output_f_156_7.map (prependEndpoint 8))
        exact filtered_prepend_normal 8 1 [9,3,6,4,0] [] 0 1 1 1 9 output_f_156_7 (by decide) cover_f_156_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_158_8 : PrefixTransition → List EndpointRow
  | (4,0,1) => []
  | (9,0,1) => (output_f_157_1.map (prependEndpoint 9))
  | _ => []

def output_f_158_8 : List EndpointRow :=
  ([(4,0,1),(9,0,1)] : List PrefixTransition).flatMap branches_f_158_8

theorem cover_f_158_8 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 1 0 0 1 7 8 output_f_158_8 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 1 0 0 1 7 8 [(4,0,1),(9,0,1)] branches_f_158_8 Q5SavedAnnotatedFilteredQuery0.local_edges_12
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 8 [8,9,3,6,4,0] [] 0 0 0 1 0 []
        exact filtered_prepend_outside 4 8 [8,9,3,6,4,0] [] 0 0 0 1 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 8 [8,9,3,6,4,0] [] 1 0 0 1 0 (output_f_157_1.map (prependEndpoint 9))
        exact filtered_prepend_normal 9 8 [8,9,3,6,4,0] [] 1 0 0 1 0 output_f_157_1 (by decide) cover_f_157_1),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_159_5 : PrefixTransition → List EndpointRow
  | (13,0,0) => (output_f_97_8.map (prependEndpoint 13))
  | (13,0,1) => (output_f_158_8.map (prependEndpoint 13))
  | _ => []

def output_f_159_5 : List EndpointRow :=
  ([(13,0,0),(13,0,1)] : List PrefixTransition).flatMap branches_f_159_5

theorem cover_f_159_5 : FilteredNodeCoverage [12,16,8,9,3,6,4,0] [] 0 1 1 0 5 5 output_f_159_5 := by
  exact filtered_node_cons 12 [16,8,9,3,6,4,0] [] 0 1 1 0 5 5 [(13,0,0),(13,0,1)] branches_f_159_5 Q5SavedAnnotatedFilteredQuery0.local_edges_10
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 5 [16,8,9,3,6,4,0] [] 1 0 0 0 6 (output_f_97_8.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 5 [16,8,9,3,6,4,0] [] 1 0 0 0 6 output_f_97_8 (by decide) cover_f_97_8),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 5 [16,8,9,3,6,4,0] [] 1 0 0 1 7 (output_f_158_8.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 5 [16,8,9,3,6,4,0] [] 1 0 0 1 7 output_f_158_8 (by decide) cover_f_158_8),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_162_5 : PrefixTransition → List EndpointRow
  | (17,1,0) => []
  | (17,1,1) => []
  | _ => []

def output_f_162_5 : List EndpointRow :=
  ([(17,1,0),(17,1,1)] : List PrefixTransition).flatMap branches_f_162_5

theorem cover_f_162_5 : FilteredNodeCoverage [12,16,8,9,3,6,4,0] [] 0 1 1 1 6 5 output_f_162_5 := by
  exact filtered_node_cons 12 [16,8,9,3,6,4,0] [] 0 1 1 1 6 5 [(17,1,0),(17,1,1)] branches_f_162_5 Q5SavedAnnotatedFilteredQuery0.local_edges_47
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 5 [16,8,9,3,6,4,0] [] 1 1 1 0 5 []
        exact filtered_prepend_outside 17 5 [16,8,9,3,6,4,0] [] 1 1 1 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 5 [16,8,9,3,6,4,0] [] 1 1 1 1 6 []
        exact filtered_prepend_outside 17 5 [16,8,9,3,6,4,0] [] 1 1 1 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_163_2 : PrefixTransition → List EndpointRow
  | (7,1,0) => (output_f_159_5.map (prependEndpoint 7))
  | (7,1,1) => (output_f_162_5.map (prependEndpoint 7))
  | _ => []

def output_f_163_2 : List EndpointRow :=
  ([(7,1,0),(7,1,1)] : List PrefixTransition).flatMap branches_f_163_2

theorem cover_f_163_2 : FilteredNodeCoverage [13,12,16,8,9,3,6,4,0] [] 0 0 0 1 8 2 output_f_163_2 := by
  exact filtered_node_cons 13 [12,16,8,9,3,6,4,0] [] 0 0 0 1 8 2 [(7,1,0),(7,1,1)] branches_f_163_2 Q5SavedAnnotatedFilteredQuery0.local_edges_9
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 [12,16,8,9,3,6,4,0] [] 0 1 1 0 5 (output_f_159_5.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 2 [12,16,8,9,3,6,4,0] [] 0 1 1 0 5 output_f_159_5 (by decide) cover_f_159_5),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 [12,16,8,9,3,6,4,0] [] 0 1 1 1 6 (output_f_162_5.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 2 [12,16,8,9,3,6,4,0] [] 0 1 1 1 6 output_f_162_5 (by decide) cover_f_162_5),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_164_1 : PrefixTransition → List EndpointRow
  | (3,0,0) => (output_f_96_2.map (prependEndpoint 3))
  | (3,0,1) => (output_f_163_2.map (prependEndpoint 3))
  | _ => []

def output_f_164_1 : List EndpointRow :=
  ([(3,0,0),(3,0,1)] : List PrefixTransition).flatMap branches_f_164_1

theorem cover_f_164_1 : FilteredNodeCoverage [8,13,12,16,8,9,3,6,4,0] [] 1 0 0 0 1 1 output_f_164_1 := by
  exact filtered_node_cons 8 [13,12,16,8,9,3,6,4,0] [] 1 0 0 0 1 1 [(3,0,0),(3,0,1)] branches_f_164_1 Q5SavedAnnotatedFilteredQuery0.local_edges_0
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [13,12,16,8,9,3,6,4,0] [] 0 0 0 0 7 (output_f_96_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [13,12,16,8,9,3,6,4,0] [] 0 0 0 0 7 output_f_96_2 (by decide) cover_f_96_2),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 [13,12,16,8,9,3,6,4,0] [] 0 0 0 1 8 (output_f_163_2.map (prependEndpoint 3))
        exact filtered_prepend_normal 3 1 [13,12,16,8,9,3,6,4,0] [] 0 0 0 1 8 output_f_163_2 (by decide) cover_f_163_2),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_175_7 : PrefixTransition → List EndpointRow
  | (2,1,0) => []
  | (2,1,1) => []
  | _ => []

def output_f_175_7 : List EndpointRow :=
  ([(2,1,0),(2,1,1)] : List PrefixTransition).flatMap branches_f_175_7

theorem cover_f_175_7 : FilteredNodeCoverage [12,16,8,9,3,6,4,0] [] 1 0 0 0 6 7 output_f_175_7 := by
  exact filtered_node_cons 12 [16,8,9,3,6,4,0] [] 1 0 0 0 6 7 [(2,1,0),(2,1,1)] branches_f_175_7 Q5SavedAnnotatedFilteredQuery0.local_edges_52
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 7 [16,8,9,3,6,4,0] [] 0 0 1 0 6 []
        exact filtered_prepend_outside 2 7 [16,8,9,3,6,4,0] [] 0 0 1 0 6 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 7 [16,8,9,3,6,4,0] [] 0 0 1 1 7 []
        exact filtered_prepend_outside 2 7 [16,8,9,3,6,4,0] [] 0 0 1 1 7 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_176_0 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_176_0 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_176_0

theorem cover_f_176_0 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 0 1 0 0 5 0 output_f_176_0 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 0 1 0 0 5 0 [] branches_f_176_0 Q5SavedAnnotatedFilteredQuery0.local_edges_64
    (by intro edge hEdge; cases hEdge)

def branches_f_177_0 : PrefixTransition → List EndpointRow
  | _ => []

def output_f_177_0 : List EndpointRow :=
  ([] : List PrefixTransition).flatMap branches_f_177_0

theorem cover_f_177_0 : FilteredNodeCoverage [16,8,9,3,6,4,0] [] 0 1 0 1 6 0 output_f_177_0 := by
  exact filtered_node_cons 16 [8,9,3,6,4,0] [] 0 1 0 1 6 0 [] branches_f_177_0 Q5SavedAnnotatedFilteredQuery0.local_edges_65
    (by intro edge hEdge; cases hEdge)

def branches_f_178_7 : PrefixTransition → List EndpointRow
  | (7,0,0) => (output_f_176_0.map (prependEndpoint 7))
  | (7,0,1) => (output_f_177_0.map (prependEndpoint 7))
  | _ => []

def output_f_178_7 : List EndpointRow :=
  ([(7,0,0),(7,0,1)] : List PrefixTransition).flatMap branches_f_178_7

theorem cover_f_178_7 : FilteredNodeCoverage [12,16,8,9,3,6,4,0] [] 1 0 0 1 7 7 output_f_178_7 := by
  exact filtered_node_cons 12 [16,8,9,3,6,4,0] [] 1 0 0 1 7 7 [(7,0,0),(7,0,1)] branches_f_178_7 Q5SavedAnnotatedFilteredQuery0.local_edges_63
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 7 [16,8,9,3,6,4,0] [] 0 1 0 0 5 (output_f_176_0.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 7 [16,8,9,3,6,4,0] [] 0 1 0 0 5 output_f_176_0 (by decide) cover_f_176_0),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 7 [16,8,9,3,6,4,0] [] 0 1 0 1 6 (output_f_177_0.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 7 [16,8,9,3,6,4,0] [] 0 1 0 1 6 output_f_177_0 (by decide) cover_f_177_0),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_179_6 : PrefixTransition → List EndpointRow
  | (13,0,0) => (output_f_175_7.map (prependEndpoint 13))
  | (13,0,1) => (output_f_178_7.map (prependEndpoint 13))
  | _ => []

def output_f_179_6 : List EndpointRow :=
  ([(13,0,0),(13,0,1)] : List PrefixTransition).flatMap branches_f_179_6

theorem cover_f_179_6 : FilteredNodeCoverage [13,12,16,8,9,3,6,4,0] [] 0 1 1 0 6 6 output_f_179_6 := by
  exact filtered_node_cons 13 [12,16,8,9,3,6,4,0] [] 0 1 1 0 6 6 [(13,0,0),(13,0,1)] branches_f_179_6 Q5SavedAnnotatedFilteredQuery0.local_edges_51
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 6 [12,16,8,9,3,6,4,0] [] 1 0 0 0 6 (output_f_175_7.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 6 [12,16,8,9,3,6,4,0] [] 1 0 0 0 6 output_f_175_7 (by decide) cover_f_175_7),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 6 [12,16,8,9,3,6,4,0] [] 1 0 0 1 7 (output_f_178_7.map (prependEndpoint 13))
        exact filtered_prepend_normal 13 6 [12,16,8,9,3,6,4,0] [] 1 0 0 1 7 output_f_178_7 (by decide) cover_f_178_7),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_186_6 : PrefixTransition → List EndpointRow
  | (17,1,0) => []
  | (17,1,1) => []
  | _ => []

def output_f_186_6 : List EndpointRow :=
  ([(17,1,0),(17,1,1)] : List PrefixTransition).flatMap branches_f_186_6

theorem cover_f_186_6 : FilteredNodeCoverage [13,12,16,8,9,3,6,4,0] [] 0 1 1 1 7 6 output_f_186_6 := by
  exact filtered_node_cons 13 [12,16,8,9,3,6,4,0] [] 0 1 1 1 7 6 [(17,1,0),(17,1,1)] branches_f_186_6 Q5SavedAnnotatedFilteredQuery0.local_edges_66
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 6 [12,16,8,9,3,6,4,0] [] 1 1 1 0 5 []
        exact filtered_prepend_outside 17 6 [12,16,8,9,3,6,4,0] [] 1 1 1 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 6 [12,16,8,9,3,6,4,0] [] 1 1 1 1 6 []
        exact filtered_prepend_outside 17 6 [12,16,8,9,3,6,4,0] [] 1 1 1 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

def branches_f_187_1 : PrefixTransition → List EndpointRow
  | (7,1,0) => (output_f_179_6.map (prependEndpoint 7))
  | (7,1,1) => (output_f_186_6.map (prependEndpoint 7))
  | _ => []

def output_f_187_1 : List EndpointRow :=
  ([(7,1,0),(7,1,1)] : List PrefixTransition).flatMap branches_f_187_1

theorem cover_f_187_1 : FilteredNodeCoverage [8,13,12,16,8,9,3,6,4,0] [] 1 0 0 1 2 1 output_f_187_1 := by
  exact filtered_node_cons 8 [13,12,16,8,9,3,6,4,0] [] 1 0 0 1 2 1 [(7,1,0),(7,1,1)] branches_f_187_1 Q5SavedAnnotatedFilteredQuery0.local_edges_50
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [13,12,16,8,9,3,6,4,0] [] 0 1 1 0 6 (output_f_179_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [13,12,16,8,9,3,6,4,0] [] 0 1 1 0 6 output_f_179_6 (by decide) cover_f_179_6),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 1 [13,12,16,8,9,3,6,4,0] [] 0 1 1 1 7 (output_f_186_6.map (prependEndpoint 7))
        exact filtered_prepend_normal 7 1 [13,12,16,8,9,3,6,4,0] [] 0 1 1 1 7 output_f_186_6 (by decide) cover_f_186_6),(by intro edge hEdge; cases hEdge)⟩)⟩)

def memoOutputs : List EndpointRow := output_f_164_1++output_f_187_1

theorem memo_output_rows :
    memoOutputs.all (fun row => decide (row∈savedOutputs))=true := by
  decide +kernel

theorem saved_query1_memoized_coverage :
    FilteredEndpointCoverage [8,13,12,16,8,9,3,6,4,0] [] 1 0 1 1
      savedOutputs := by
  have hRoots := filtered_roots_union [8,13,12,16,8,9,3,6,4,0] [] 1 0 1 1
    output_f_164_1 output_f_187_1 cover_f_164_1 cover_f_187_1
  intro row hRow hCheck
  have hMem : row∈memoOutputs := hRoots row hRow hCheck
  exact of_decide_eq_true ((List.all_eq_true.mp memo_output_rows) row hMem)

theorem phase5_saved_query1_endpoint_rows
    (Q : Nat → List Nat) (B : List Nat)
    (hParent : PhaseFiveAnnotatedTerminalPrefix Q B 10)
    (hTarget : (Q 7).take 10=[8,13,12,16,8,9,3,6,4,0]) :
    PhaseFiveAnnotatedTerminalPrefix Q B 10 ∧
      phaseFiveEndpoint Q 10∈savedOutputs := by
  have hcover : FilteredEndpointCoverage ((Q 7).take 10) [] 1 0 1 1 savedOutputs :=
    Eq.mpr (congrArg (fun ys : List Nat =>
      FilteredEndpointCoverage ys [] 1 0 1 1 savedOutputs) hTarget)
      saved_query1_memoized_coverage
  exact phase5_saved_endpoint_coverage Q B 10 hParent savedOutputs hcover

end Q5MemoizedFilteredQuery1
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_0
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_4
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_10
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_11
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_36
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_39
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_40
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_41
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_42
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_43
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_44
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_45
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_46
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_47
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_48
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.local_query1_edges_49
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_89_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_90_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_91_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_92_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_93_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_94_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_95_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_96_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_97_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_144_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_98_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_99_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_100_9
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_101_9
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_102_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_103_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_104_9
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_145_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_146_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_147_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_148_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_139_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_149_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_109_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_111_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_112_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_150_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_151_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_98_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_99_3
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_152_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_101_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_102_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_103_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_153_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_154_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_155_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_156_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_157_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_158_8
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_159_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_162_5
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_163_2
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_164_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_175_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_176_0
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_177_0
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_178_7
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_179_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_186_6
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.cover_f_187_1
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.memo_output_rows
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.saved_query1_memoized_coverage
#print axioms UniformCapLeftTailDynamics.Q5MemoizedFilteredQuery1.phase5_saved_query1_endpoint_rows
