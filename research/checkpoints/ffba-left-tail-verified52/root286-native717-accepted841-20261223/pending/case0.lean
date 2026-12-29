import P196.UniformCapLeftTailDynamics.RootEightClosingSavedTwelveEighteenSevenExclusion

/-! The first recorded closing case has an empty terminal cover already
on its fixed eight-cell prefix. The remaining target tail is arbitrary.
Only recorded one-cell equations and accepted filtered-node steps are used.
The two root equations are reused from accepted838.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor
open ClosingTailFiniteCover ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedDoubleTwelveTenElevenExclusion

theorem local_edges_45 :
    prefixPortTransitions 10 [] 0 1 0 0 8=[(0,1,0),(0,1,1)] := by
  decide +kernel

theorem local_edges_50 :
    prefixPortTransitions 10 [] 0 1 0 1 9=[(5,0,0),(5,0,1)] := by
  decide +kernel

theorem local_edges_40 :
    prefixPortTransitions 10 [] 0 1 0 0 0=[] := by
  decide +kernel

theorem local_edges_51 :
    prefixPortTransitions 10 [] 0 1 0 1 1=[(9,0,0),(9,0,1)] := by
  decide +kernel

theorem local_edges_7 :
    prefixPortTransitions 10 [] 1 0 1 0 1=[(14,0,0)] := by
  decide +kernel

theorem local_edges_21 :
    prefixPortTransitions 10 [] 1 0 1 1 2=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem local_edges_23 :
    prefixPortTransitions 10 [] 1 1 0 0 0=[] := by
  decide +kernel

theorem local_edges_24 :
    prefixPortTransitions 1 [] 1 0 1 0 1=[(9,1,0),(9,1,1)] := by
  decide +kernel

theorem local_edges_25 :
    prefixPortTransitions 1 [] 1 0 1 1 2=[] := by
  decide +kernel

theorem local_edges_26 :
    prefixPortTransitions 10 [] 0 1 1 0 8=[(10,1,0),(10,1,1)] := by
  decide +kernel

theorem local_edges_31 :
    prefixPortTransitions 10 [] 0 1 1 1 9=[(15,0,0),(15,0,1)] := by
  decide +kernel

theorem local_edges_32 :
    prefixPortTransitions 10 [] 1 1 0 1 1=[(8,1,0),(8,1,1)] := by
  decide +kernel

theorem local_edges_72 :
    prefixPortTransitions 6 [] 0 0 0 0 5=[(0,1,0),(0,1,1)] := by
  decide +kernel

theorem local_edges_73 :
    prefixPortTransitions 6 [] 0 0 0 1 6=[(5,0,0),(5,0,1)] := by
  decide +kernel

theorem local_edges_75 :
    prefixPortTransitions 6 [] 0 1 1 0 4=[(10,1,0),(10,1,1)] := by
  decide +kernel

theorem local_edges_76 :
    prefixPortTransitions 6 [] 0 1 1 1 5=[(15,0,0),(15,0,1)] := by
  decide +kernel

theorem local_edges_74 :
    prefixPortTransitions 11 [] 1 0 0 0 6=[(2,0,0),(2,0,1)] := by
  decide +kernel

theorem local_edges_77 :
    prefixPortTransitions 11 [] 1 0 0 1 7=[(6,1,0),(6,1,1)] := by
  decide +kernel

theorem local_edges_78 :
    prefixPortTransitions 10 [] 0 1 1 0 3=[(13,0,0),(13,0,1)] := by
  decide +kernel

theorem local_edges_85 :
    prefixPortTransitions 10 [] 0 1 1 1 4=[(17,1,0),(17,1,1)] := by
  decide +kernel

theorem local_edges_71 :
    prefixPortTransitions 12 [] 0 0 0 0 8=[(2,0,0),(2,0,1)] := by
  decide +kernel

theorem local_edges_86 :
    prefixPortTransitions 12 [] 0 0 0 1 9=[(6,1,0),(6,1,1)] := by
  decide +kernel

theorem local_edges_22 :
    prefixPortTransitions 6 [] 0 0 1 0 5=[(10,1,0),(10,1,1)] := by
  decide +kernel

theorem local_edges_33 :
    prefixPortTransitions 6 [] 0 0 1 1 6=[(15,0,0),(15,0,1)] := by
  decide +kernel

theorem local_edges_91 :
    prefixPortTransitions 11 [] 0 1 0 0 5=[(2,1,0),(2,1,1)] := by
  decide +kernel

theorem local_edges_39 :
    prefixPortTransitions 6 [] 0 1 0 0 4=[(0,1,0),(0,1,1)] := by
  decide +kernel

theorem local_edges_52 :
    prefixPortTransitions 6 [] 0 1 0 1 5=[(5,0,0),(5,0,1)] := by
  decide +kernel

theorem local_edges_92 :
    prefixPortTransitions 11 [] 0 1 0 1 6=[(7,0,0),(7,0,1)] := by
  decide +kernel

theorem local_edges_90 :
    prefixPortTransitions 10 [] 1 0 0 0 4=[(2,1,0),(2,1,1)] := by
  decide +kernel

theorem local_edges_93 :
    prefixPortTransitions 10 [] 1 0 0 1 5=[(7,0,0),(7,0,1)] := by
  decide +kernel

theorem local_edges_94 :
    prefixPortTransitions 12 [] 0 1 1 0 7=[(12,0,0),(12,0,1)] := by
  decide +kernel

theorem local_edges_79 :
    prefixPortTransitions 6 [] 1 0 0 0 5=[(0,0,0),(0,0,1)] := by
  decide +kernel

theorem local_edges_80 :
    prefixPortTransitions 6 [] 1 0 0 1 6=[(4,1,0),(4,1,1)] := by
  decide +kernel

theorem local_edges_95 :
    prefixPortTransitions 11 [] 1 0 1 0 6=[(12,0,0),(12,0,1)] := by
  decide +kernel

theorem local_edges_96 :
    prefixPortTransitions 11 [] 1 0 1 1 7=[(16,1,0),(16,1,1)] := by
  decide +kernel

theorem local_edges_97 :
    prefixPortTransitions 10 [] 1 1 1 0 3=[(12,1,0),(12,1,1)] := by
  decide +kernel

theorem local_edges_98 :
    prefixPortTransitions 11 [] 1 1 0 0 5=[(2,0,0),(2,0,1)] := by
  decide +kernel

theorem local_edges_99 :
    prefixPortTransitions 11 [] 1 1 0 1 6=[(6,1,0),(6,1,1)] := by
  decide +kernel

theorem local_edges_100 :
    prefixPortTransitions 10 [] 1 1 1 1 4=[(17,0,0),(17,0,1)] := by
  decide +kernel

theorem local_edges_101 :
    prefixPortTransitions 12 [] 0 1 1 1 8=[(16,1,0),(16,1,1)] := by
  decide +kernel

theorem n45_b7 (tail : List Nat) :
    FilteredNodeCoverage (10::1::tail) [] 0 1 0 0 8 7 [] := by
  exact filtered_node_cons 10 (1::tail) [] 0 1 0 0 8 7 [(0,1,0),(0,1,1)] (fun _ => []) local_edges_45
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 7 (1::tail) [] 0 0 1 0 1 []
        exact filtered_prepend_outside 0 7 (1::tail) [] 0 0 1 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 7 (1::tail) [] 0 0 1 1 2 []
        exact filtered_prepend_outside 0 7 (1::tail) [] 0 0 1 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n50_b7 (tail : List Nat) :
    FilteredNodeCoverage (10::1::tail) [] 0 1 0 1 9 7 [] := by
  exact filtered_node_cons 10 (1::tail) [] 0 1 0 1 9 7 [(5,0,0),(5,0,1)] (fun _ => []) local_edges_50
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 7 (1::tail) [] 0 1 0 0 0 []
        exact filtered_prepend_outside 5 7 (1::tail) [] 0 1 0 0 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 7 (1::tail) [] 0 1 0 1 1 []
        exact filtered_prepend_outside 5 7 (1::tail) [] 0 1 0 1 1 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n45_b9 (tail : List Nat) :
    FilteredNodeCoverage (10::1::tail) [] 0 1 0 0 8 9 [] := by
  exact filtered_node_cons 10 (1::tail) [] 0 1 0 0 8 9 [(0,1,0),(0,1,1)] (fun _ => []) local_edges_45
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 9 (1::tail) [] 0 0 1 0 1 []
        exact filtered_prepend_outside 0 9 (1::tail) [] 0 0 1 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 9 (1::tail) [] 0 0 1 1 2 []
        exact filtered_prepend_outside 0 9 (1::tail) [] 0 0 1 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n50_b9 (tail : List Nat) :
    FilteredNodeCoverage (10::1::tail) [] 0 1 0 1 9 9 [] := by
  exact filtered_node_cons 10 (1::tail) [] 0 1 0 1 9 9 [(5,0,0),(5,0,1)] (fun _ => []) local_edges_50
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 9 (1::tail) [] 0 1 0 0 0 []
        exact filtered_prepend_outside 5 9 (1::tail) [] 0 1 0 0 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 9 (1::tail) [] 0 1 0 1 1 []
        exact filtered_prepend_outside 5 9 (1::tail) [] 0 1 0 1 1 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n40_b2 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 0 1 0 0 0 2 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 0 1 0 0 0 2 [] (fun _ => []) local_edges_40
    (by intro edge hEdge; cases hEdge)

theorem n40_b0 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 0 1 0 0 0 0 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 0 1 0 0 0 0 [] (fun _ => []) local_edges_40
    (by intro edge hEdge; cases hEdge)

theorem n51_b2 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 0 1 0 1 1 2 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 0 1 0 1 1 2 [(9,0,0),(9,0,1)] (fun _ => []) local_edges_51
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 2 (10::1::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 2 (10::1::tail) [] 0 1 0 0 8 [] (by decide) (n45_b7 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 2 (10::1::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 2 (10::1::tail) [] 0 1 0 1 9 [] (by decide) (n50_b7 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n51_b0 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 0 1 0 1 1 0 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 0 1 0 1 1 0 [(9,0,0),(9,0,1)] (fun _ => []) local_edges_51
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 0 (10::1::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 0 (10::1::tail) [] 0 1 0 0 8 [] (by decide) (n45_b9 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 0 (10::1::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 0 (10::1::tail) [] 0 1 0 1 9 [] (by decide) (n50_b9 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n7_b3 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 1 0 1 0 1 3 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 1 0 1 0 1 3 [(14,0,0)] (fun _ => []) local_edges_7
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 3 (10::1::tail) [] 1 0 0 0 9 []
        exact filtered_prepend_outside 14 3 (10::1::tail) [] 1 0 0 0 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)

theorem n21_b3 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 1 0 1 1 2 3 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 1 0 1 1 2 3 [(18,1,0),(18,1,1)] (fun _ => []) local_edges_21
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 3 (10::1::tail) [] 1 1 1 0 8 []
        exact filtered_prepend_outside 18 3 (10::1::tail) [] 1 1 1 0 8 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 3 (10::1::tail) [] 1 1 1 1 9 []
        exact filtered_prepend_outside 18 3 (10::1::tail) [] 1 1 1 1 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n23_b8 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 1 1 0 0 0 8 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 1 1 0 0 0 8 [] (fun _ => []) local_edges_23
    (by intro edge hEdge; cases hEdge)

theorem p24_a10_b0 (tail : List Nat) :
    FilteredPrependCoverage 10 0 (1::tail) [] 1 0 1 0 1 [] := by
  exact filtered_prepend_cons 10 1 tail [] 1 0 1 0 1 0 [(9,1,0),(9,1,1)] (fun _ => []) local_edges_24
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 10 9 0 tail [] 1 0 1 0 0 []
        exact filtered_double_prepend_excess_high_one 10 9 0 tail [] 1 0 1 0 0 (by decide) (by decide) (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 10 9 0 tail [] 1 0 1 1 1 []
        exact filtered_double_prepend_excess_high_one 10 9 0 tail [] 1 0 1 1 1 (by decide) (by decide) (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem p25_a10_b0 (tail : List Nat) :
    FilteredPrependCoverage 10 0 (1::tail) [] 1 0 1 1 2 [] := by
  exact filtered_prepend_cons 10 1 tail [] 1 0 1 1 2 0 [] (fun _ => []) local_edges_25
    (by intro edge hEdge; cases hEdge)

theorem n26_b0 (tail : List Nat) :
    FilteredNodeCoverage (10::1::tail) [] 0 1 1 0 8 0 [] := by
  exact filtered_node_cons 10 (1::tail) [] 0 1 1 0 8 0 [(10,1,0),(10,1,1)] (fun _ => []) local_edges_26
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 0 (1::tail) [] 1 0 1 0 1 []
        exact p24_a10_b0 tail),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 0 (1::tail) [] 1 0 1 1 2 []
        exact p25_a10_b0 tail),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n31_b0 (tail : List Nat) :
    FilteredNodeCoverage (10::1::tail) [] 0 1 1 1 9 0 [] := by
  exact filtered_node_cons 10 (1::tail) [] 0 1 1 1 9 0 [(15,0,0),(15,0,1)] (fun _ => []) local_edges_31
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 (1::tail) [] 1 1 0 0 0 []
        exact filtered_prepend_outside 15 0 (1::tail) [] 1 1 0 0 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 (1::tail) [] 1 1 0 1 1 []
        exact filtered_prepend_outside 15 0 (1::tail) [] 1 1 0 1 1 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n32_b8 (tail : List Nat) :
    FilteredNodeCoverage (10::10::1::tail) [] 1 1 0 1 1 8 [] := by
  exact filtered_node_cons 10 (10::1::tail) [] 1 1 0 1 1 8 [(8,1,0),(8,1,1)] (fun _ => []) local_edges_32
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 8 (10::1::tail) [] 0 1 1 0 8 []
        exact filtered_prepend_normal 8 8 (10::1::tail) [] 0 1 1 0 8 [] (by decide) (n26_b0 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 8 (10::1::tail) [] 0 1 1 1 9 []
        exact filtered_prepend_normal 8 8 (10::1::tail) [] 0 1 1 1 9 [] (by decide) (n31_b0 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n72_b3 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 0 0 0 5 3 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 0 0 0 5 3 [(0,1,0),(0,1,1)] (fun _ => []) local_edges_72
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 3 (10::10::1::tail) [] 0 0 1 0 1 []
        exact filtered_prepend_outside 0 3 (10::10::1::tail) [] 0 0 1 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 3 (10::10::1::tail) [] 0 0 1 1 2 []
        exact filtered_prepend_outside 0 3 (10::10::1::tail) [] 0 0 1 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n73_b3 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 0 0 1 6 3 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 0 0 1 6 3 [(5,0,0),(5,0,1)] (fun _ => []) local_edges_73
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 3 (10::10::1::tail) [] 0 1 0 0 0 []
        exact filtered_prepend_normal 5 3 (10::10::1::tail) [] 0 1 0 0 0 [] (by decide) (n40_b2 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 3 (10::10::1::tail) [] 0 1 0 1 1 []
        exact filtered_prepend_normal 5 3 (10::10::1::tail) [] 0 1 0 1 1 [] (by decide) (n51_b2 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n75_b7 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 1 1 0 4 7 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 1 1 0 4 7 [(10,1,0),(10,1,1)] (fun _ => []) local_edges_75
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 7 (10::10::1::tail) [] 1 0 1 0 1 []
        exact filtered_prepend_normal 10 7 (10::10::1::tail) [] 1 0 1 0 1 [] (by decide) (n7_b3 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 7 (10::10::1::tail) [] 1 0 1 1 2 []
        exact filtered_prepend_normal 10 7 (10::10::1::tail) [] 1 0 1 1 2 [] (by decide) (n21_b3 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n76_b7 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 1 1 1 5 7 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 1 1 1 5 7 [(15,0,0),(15,0,1)] (fun _ => []) local_edges_76
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 7 (10::10::1::tail) [] 1 1 0 0 0 []
        exact filtered_prepend_normal 15 7 (10::10::1::tail) [] 1 1 0 0 0 [] (by decide) (n23_b8 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 7 (10::10::1::tail) [] 1 1 0 1 1 []
        exact filtered_prepend_normal 15 7 (10::10::1::tail) [] 1 1 0 1 1 [] (by decide) (n32_b8 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem p74_a13_b3 (tail : List Nat) :
    FilteredPrependCoverage 13 3 (11::6::10::10::1::tail) [] 1 0 0 0 6 [] := by
  exact filtered_prepend_cons 13 11 (6::10::10::1::tail) [] 1 0 0 0 6 3 [(2,0,0),(2,0,1)] (fun _ => []) local_edges_74
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 2 3 (6::10::10::1::tail) [] 0 0 0 0 5 []
        exact filtered_double_prepend_excess_low 13 2 3 (6::10::10::1::tail) [] 0 0 0 0 5 [] (by decide) (by decide) (n72_b3 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 2 3 (6::10::10::1::tail) [] 0 0 0 1 6 []
        exact filtered_double_prepend_excess_low 13 2 3 (6::10::10::1::tail) [] 0 0 0 1 6 [] (by decide) (by decide) (n73_b3 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem p77_a13_b3 (tail : List Nat) :
    FilteredPrependCoverage 13 3 (11::6::10::10::1::tail) [] 1 0 0 1 7 [] := by
  exact filtered_prepend_cons 13 11 (6::10::10::1::tail) [] 1 0 0 1 7 3 [(6,1,0),(6,1,1)] (fun _ => []) local_edges_77
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 6 3 (6::10::10::1::tail) [] 0 1 1 0 4 []
        exact filtered_double_prepend_excess_low 13 6 3 (6::10::10::1::tail) [] 0 1 1 0 4 [] (by decide) (by decide) (n75_b7 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 6 3 (6::10::10::1::tail) [] 0 1 1 1 5 []
        exact filtered_double_prepend_excess_low 13 6 3 (6::10::10::1::tail) [] 0 1 1 1 5 [] (by decide) (by decide) (n76_b7 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n78_b3 (tail : List Nat) :
    FilteredNodeCoverage (10::11::6::10::10::1::tail) [] 0 1 1 0 3 3 [] := by
  exact filtered_node_cons 10 (11::6::10::10::1::tail) [] 0 1 1 0 3 3 [(13,0,0),(13,0,1)] (fun _ => []) local_edges_78
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 3 (11::6::10::10::1::tail) [] 1 0 0 0 6 []
        exact p74_a13_b3 tail),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 3 (11::6::10::10::1::tail) [] 1 0 0 1 7 []
        exact p77_a13_b3 tail),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n85_b3 (tail : List Nat) :
    FilteredNodeCoverage (10::11::6::10::10::1::tail) [] 0 1 1 1 4 3 [] := by
  exact filtered_node_cons 10 (11::6::10::10::1::tail) [] 0 1 1 1 4 3 [(17,1,0),(17,1,1)] (fun _ => []) local_edges_85
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 3 (11::6::10::10::1::tail) [] 1 1 1 0 5 []
        exact filtered_prepend_outside 17 3 (11::6::10::10::1::tail) [] 1 1 1 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 3 (11::6::10::10::1::tail) [] 1 1 1 1 6 []
        exact filtered_prepend_outside 17 3 (11::6::10::10::1::tail) [] 1 1 1 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n71_b3 (tail : List Nat) :
    FilteredNodeCoverage (12::10::11::6::10::10::1::tail) [] 0 0 0 0 8 3 [] := by
  exact filtered_node_cons 12 (10::11::6::10::10::1::tail) [] 0 0 0 0 8 3 [(2,0,0),(2,0,1)] (fun _ => []) local_edges_71
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 3 (10::11::6::10::10::1::tail) [] 0 0 0 0 4 []
        exact filtered_prepend_deficit_zero 2 3 (10::11::6::10::10::1::tail) [] 0 0 0 4 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 3 (10::11::6::10::10::1::tail) [] 0 0 0 1 5 []
        exact filtered_prepend_deficit_zero 2 3 (10::11::6::10::10::1::tail) [] 0 0 1 5 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n86_b3 (tail : List Nat) :
    FilteredNodeCoverage (12::10::11::6::10::10::1::tail) [] 0 0 0 1 9 3 [] := by
  exact filtered_node_cons 12 (10::11::6::10::10::1::tail) [] 0 0 0 1 9 3 [(6,1,0),(6,1,1)] (fun _ => []) local_edges_86
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 3 (10::11::6::10::10::1::tail) [] 0 1 1 0 3 []
        exact filtered_prepend_normal 6 3 (10::11::6::10::10::1::tail) [] 0 1 1 0 3 [] (by decide) (n78_b3 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 3 (10::11::6::10::10::1::tail) [] 0 1 1 1 4 []
        exact filtered_prepend_normal 6 3 (10::11::6::10::10::1::tail) [] 0 1 1 1 4 [] (by decide) (n85_b3 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n87_b1 (tail : List Nat) :
    FilteredNodeCoverage (12::12::10::11::6::10::10::1::tail) [] 0 1 0 0 3 1 [] := by
  exact filtered_node_cons 12 (12::10::11::6::10::10::1::tail) [] 0 1 0 0 3 1 [(4,0,0),(4,0,1)] (fun _ => []) ClosingSavedTwelveEighteenSevenExclusion.saved_edges_3
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 1 (12::10::11::6::10::10::1::tail) [] 0 0 0 0 8 []
        exact filtered_prepend_normal 4 1 (12::10::11::6::10::10::1::tail) [] 0 0 0 0 8 [] (by decide) (n71_b3 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 1 (12::10::11::6::10::10::1::tail) [] 0 0 0 1 9 []
        exact filtered_prepend_normal 4 1 (12::10::11::6::10::10::1::tail) [] 0 0 0 1 9 [] (by decide) (n86_b3 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem p7_a10_b0 (tail : List Nat) :
    FilteredPrependCoverage 10 0 (10::10::1::tail) [] 1 0 1 0 1 [] := by
  exact filtered_prepend_cons 10 10 (10::1::tail) [] 1 0 1 0 1 0 [(14,0,0)] (fun _ => []) local_edges_7
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 10 14 0 (10::1::tail) [] 1 0 0 0 9 []
        exact filtered_double_prepend_excess_high_one 10 14 0 (10::1::tail) [] 1 0 0 0 9 (by decide) (by decide) (by decide)),(by intro edge hEdge; cases hEdge)⟩)

theorem p21_a10_b0 (tail : List Nat) :
    FilteredPrependCoverage 10 0 (10::10::1::tail) [] 1 0 1 1 2 [] := by
  exact filtered_prepend_cons 10 10 (10::1::tail) [] 1 0 1 1 2 0 [(18,1,0),(18,1,1)] (fun _ => []) local_edges_21
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 10 18 0 (10::1::tail) [] 1 1 1 0 8 []
        exact filtered_double_prepend_excess_high_one 10 18 0 (10::1::tail) [] 1 1 1 0 8 (by decide) (by decide) (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 10 18 0 (10::1::tail) [] 1 1 1 1 9 []
        exact filtered_double_prepend_excess_high_one 10 18 0 (10::1::tail) [] 1 1 1 1 9 (by decide) (by decide) (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n22_b0 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 0 1 0 5 0 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 0 1 0 5 0 [(10,1,0),(10,1,1)] (fun _ => []) local_edges_22
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 0 (10::10::1::tail) [] 1 0 1 0 1 []
        exact p7_a10_b0 tail),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 0 (10::10::1::tail) [] 1 0 1 1 2 []
        exact p21_a10_b0 tail),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n33_b0 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 0 1 1 6 0 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 0 1 1 6 0 [(15,0,0),(15,0,1)] (fun _ => []) local_edges_33
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 (10::10::1::tail) [] 1 1 0 0 0 []
        exact filtered_prepend_outside 15 0 (10::10::1::tail) [] 1 1 0 0 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 (10::10::1::tail) [] 1 1 0 1 1 []
        exact filtered_prepend_outside 15 0 (10::10::1::tail) [] 1 1 0 1 1 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n91_b2 (tail : List Nat) :
    FilteredNodeCoverage (11::6::10::10::1::tail) [] 0 1 0 0 5 2 [] := by
  exact filtered_node_cons 11 (6::10::10::1::tail) [] 0 1 0 0 5 2 [(2,1,0),(2,1,1)] (fun _ => []) local_edges_91
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 2 (6::10::10::1::tail) [] 0 0 1 0 5 []
        exact filtered_prepend_normal 2 2 (6::10::10::1::tail) [] 0 0 1 0 5 [] (by decide) (n22_b0 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 2 (6::10::10::1::tail) [] 0 0 1 1 6 []
        exact filtered_prepend_normal 2 2 (6::10::10::1::tail) [] 0 0 1 1 6 [] (by decide) (n33_b0 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n39_b5 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 1 0 0 4 5 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 1 0 0 4 5 [(0,1,0),(0,1,1)] (fun _ => []) local_edges_39
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 5 (10::10::1::tail) [] 0 0 1 0 1 []
        exact filtered_prepend_outside 0 5 (10::10::1::tail) [] 0 0 1 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 5 (10::10::1::tail) [] 0 0 1 1 2 []
        exact filtered_prepend_outside 0 5 (10::10::1::tail) [] 0 0 1 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n52_b5 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 0 1 0 1 5 5 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 0 1 0 1 5 5 [(5,0,0),(5,0,1)] (fun _ => []) local_edges_52
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 5 (10::10::1::tail) [] 0 1 0 0 0 []
        exact filtered_prepend_normal 5 5 (10::10::1::tail) [] 0 1 0 0 0 [] (by decide) (n40_b0 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 5 (10::10::1::tail) [] 0 1 0 1 1 []
        exact filtered_prepend_normal 5 5 (10::10::1::tail) [] 0 1 0 1 1 [] (by decide) (n51_b0 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n92_b2 (tail : List Nat) :
    FilteredNodeCoverage (11::6::10::10::1::tail) [] 0 1 0 1 6 2 [] := by
  exact filtered_node_cons 11 (6::10::10::1::tail) [] 0 1 0 1 6 2 [(7,0,0),(7,0,1)] (fun _ => []) local_edges_92
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 (6::10::10::1::tail) [] 0 1 0 0 4 []
        exact filtered_prepend_normal 7 2 (6::10::10::1::tail) [] 0 1 0 0 4 [] (by decide) (n39_b5 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 2 (6::10::10::1::tail) [] 0 1 0 1 5 []
        exact filtered_prepend_normal 7 2 (6::10::10::1::tail) [] 0 1 0 1 5 [] (by decide) (n52_b5 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n90_b5 (tail : List Nat) :
    FilteredNodeCoverage (10::11::6::10::10::1::tail) [] 1 0 0 0 4 5 [] := by
  exact filtered_node_cons 10 (11::6::10::10::1::tail) [] 1 0 0 0 4 5 [(2,1,0),(2,1,1)] (fun _ => []) local_edges_90
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 5 (11::6::10::10::1::tail) [] 0 0 1 0 6 []
        exact filtered_prepend_outside 2 5 (11::6::10::10::1::tail) [] 0 0 1 0 6 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 5 (11::6::10::10::1::tail) [] 0 0 1 1 7 []
        exact filtered_prepend_outside 2 5 (11::6::10::10::1::tail) [] 0 0 1 1 7 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n93_b5 (tail : List Nat) :
    FilteredNodeCoverage (10::11::6::10::10::1::tail) [] 1 0 0 1 5 5 [] := by
  exact filtered_node_cons 10 (11::6::10::10::1::tail) [] 1 0 0 1 5 5 [(7,0,0),(7,0,1)] (fun _ => []) local_edges_93
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 5 (11::6::10::10::1::tail) [] 0 1 0 0 5 []
        exact filtered_prepend_normal 7 5 (11::6::10::10::1::tail) [] 0 1 0 0 5 [] (by decide) (n91_b2 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 5 (11::6::10::10::1::tail) [] 0 1 0 1 6 []
        exact filtered_prepend_normal 7 5 (11::6::10::10::1::tail) [] 0 1 0 1 6 [] (by decide) (n92_b2 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n94_b7 (tail : List Nat) :
    FilteredNodeCoverage (12::10::11::6::10::10::1::tail) [] 0 1 1 0 7 7 [] := by
  exact filtered_node_cons 12 (10::11::6::10::10::1::tail) [] 0 1 1 0 7 7 [(12,0,0),(12,0,1)] (fun _ => []) local_edges_94
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 7 (10::11::6::10::10::1::tail) [] 1 0 0 0 4 []
        exact filtered_prepend_normal 12 7 (10::11::6::10::10::1::tail) [] 1 0 0 0 4 [] (by decide) (n90_b5 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 7 (10::11::6::10::10::1::tail) [] 1 0 0 1 5 []
        exact filtered_prepend_normal 12 7 (10::11::6::10::10::1::tail) [] 1 0 0 1 5 [] (by decide) (n93_b5 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n79_b9 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 1 0 0 0 5 9 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 1 0 0 0 5 9 [(0,0,0),(0,0,1)] (fun _ => []) local_edges_79
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 9 (10::10::1::tail) [] 0 0 0 0 1 []
        exact filtered_prepend_outside 0 9 (10::10::1::tail) [] 0 0 0 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 9 (10::10::1::tail) [] 0 0 0 1 2 []
        exact filtered_prepend_outside 0 9 (10::10::1::tail) [] 0 0 0 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n80_b9 (tail : List Nat) :
    FilteredNodeCoverage (6::10::10::1::tail) [] 1 0 0 1 6 9 [] := by
  exact filtered_node_cons 6 (10::10::1::tail) [] 1 0 0 1 6 9 [(4,1,0),(4,1,1)] (fun _ => []) local_edges_80
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 9 (10::10::1::tail) [] 0 1 1 0 0 []
        exact filtered_prepend_outside 4 9 (10::10::1::tail) [] 0 1 1 0 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 9 (10::10::1::tail) [] 0 1 1 1 1 []
        exact filtered_prepend_outside 4 9 (10::10::1::tail) [] 0 1 1 1 1 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n95_b3 (tail : List Nat) :
    FilteredNodeCoverage (11::6::10::10::1::tail) [] 1 0 1 0 6 3 [] := by
  exact filtered_node_cons 11 (6::10::10::1::tail) [] 1 0 1 0 6 3 [(12,0,0),(12,0,1)] (fun _ => []) local_edges_95
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 3 (6::10::10::1::tail) [] 1 0 0 0 5 []
        exact filtered_prepend_normal 12 3 (6::10::10::1::tail) [] 1 0 0 0 5 [] (by decide) (n79_b9 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 3 (6::10::10::1::tail) [] 1 0 0 1 6 []
        exact filtered_prepend_normal 12 3 (6::10::10::1::tail) [] 1 0 0 1 6 [] (by decide) (n80_b9 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n96_b3 (tail : List Nat) :
    FilteredNodeCoverage (11::6::10::10::1::tail) [] 1 0 1 1 7 3 [] := by
  exact filtered_node_cons 11 (6::10::10::1::tail) [] 1 0 1 1 7 3 [(16,1,0),(16,1,1)] (fun _ => []) local_edges_96
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 3 (6::10::10::1::tail) [] 1 1 1 0 4 []
        exact filtered_prepend_outside 16 3 (6::10::10::1::tail) [] 1 1 1 0 4 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 3 (6::10::10::1::tail) [] 1 1 1 1 5 []
        exact filtered_prepend_outside 16 3 (6::10::10::1::tail) [] 1 1 1 1 5 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n97_b9 (tail : List Nat) :
    FilteredNodeCoverage (10::11::6::10::10::1::tail) [] 1 1 1 0 3 9 [] := by
  exact filtered_node_cons 10 (11::6::10::10::1::tail) [] 1 1 1 0 3 9 [(12,1,0),(12,1,1)] (fun _ => []) local_edges_97
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 9 (11::6::10::10::1::tail) [] 1 0 1 0 6 []
        exact filtered_prepend_normal 12 9 (11::6::10::10::1::tail) [] 1 0 1 0 6 [] (by decide) (n95_b3 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 12 9 (11::6::10::10::1::tail) [] 1 0 1 1 7 []
        exact filtered_prepend_normal 12 9 (11::6::10::10::1::tail) [] 1 0 1 1 7 [] (by decide) (n96_b3 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n98_b8 (tail : List Nat) :
    FilteredNodeCoverage (11::6::10::10::1::tail) [] 1 1 0 0 5 8 [] := by
  exact filtered_node_cons 11 (6::10::10::1::tail) [] 1 1 0 0 5 8 [(2,0,0),(2,0,1)] (fun _ => []) local_edges_98
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 8 (6::10::10::1::tail) [] 0 0 0 0 5 []
        exact filtered_prepend_outside 2 8 (6::10::10::1::tail) [] 0 0 0 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 2 8 (6::10::10::1::tail) [] 0 0 0 1 6 []
        exact filtered_prepend_outside 2 8 (6::10::10::1::tail) [] 0 0 0 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n99_b8 (tail : List Nat) :
    FilteredNodeCoverage (11::6::10::10::1::tail) [] 1 1 0 1 6 8 [] := by
  exact filtered_node_cons 11 (6::10::10::1::tail) [] 1 1 0 1 6 8 [(6,1,0),(6,1,1)] (fun _ => []) local_edges_99
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 8 (6::10::10::1::tail) [] 0 1 1 0 4 []
        exact filtered_prepend_outside 6 8 (6::10::10::1::tail) [] 0 1 1 0 4 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 8 (6::10::10::1::tail) [] 0 1 1 1 5 []
        exact filtered_prepend_outside 6 8 (6::10::10::1::tail) [] 0 1 1 1 5 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n100_b9 (tail : List Nat) :
    FilteredNodeCoverage (10::11::6::10::10::1::tail) [] 1 1 1 1 4 9 [] := by
  exact filtered_node_cons 10 (11::6::10::10::1::tail) [] 1 1 1 1 4 9 [(17,0,0),(17,0,1)] (fun _ => []) local_edges_100
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 9 (11::6::10::10::1::tail) [] 1 1 0 0 5 []
        exact filtered_prepend_normal 17 9 (11::6::10::10::1::tail) [] 1 1 0 0 5 [] (by decide) (n98_b8 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 9 (11::6::10::10::1::tail) [] 1 1 0 1 6 []
        exact filtered_prepend_normal 17 9 (11::6::10::10::1::tail) [] 1 1 0 1 6 [] (by decide) (n99_b8 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n101_b7 (tail : List Nat) :
    FilteredNodeCoverage (12::10::11::6::10::10::1::tail) [] 0 1 1 1 8 7 [] := by
  exact filtered_node_cons 12 (10::11::6::10::10::1::tail) [] 0 1 1 1 8 7 [(16,1,0),(16,1,1)] (fun _ => []) local_edges_101
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 7 (10::11::6::10::10::1::tail) [] 1 1 1 0 3 []
        exact filtered_prepend_normal 16 7 (10::11::6::10::10::1::tail) [] 1 1 1 0 3 [] (by decide) (n97_b9 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 16 7 (10::11::6::10::10::1::tail) [] 1 1 1 1 4 []
        exact filtered_prepend_normal 16 7 (10::11::6::10::10::1::tail) [] 1 1 1 1 4 [] (by decide) (n100_b9 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n102_b1 (tail : List Nat) :
    FilteredNodeCoverage (12::12::10::11::6::10::10::1::tail) [] 0 1 0 1 4 1 [] := by
  exact filtered_node_cons 12 (12::10::11::6::10::10::1::tail) [] 0 1 0 1 4 1 [(8,1,0),(8,1,1)] (fun _ => []) ClosingSavedTwelveEighteenSevenExclusion.saved_edges_6
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 (12::10::11::6::10::10::1::tail) [] 0 1 1 0 7 []
        exact filtered_prepend_normal 8 1 (12::10::11::6::10::10::1::tail) [] 0 1 1 0 7 [] (by decide) (n94_b7 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 (12::10::11::6::10::10::1::tail) [] 0 1 1 1 8 []
        exact filtered_prepend_normal 8 1 (12::10::11::6::10::10::1::tail) [] 0 1 1 1 8 [] (by decide) (n101_b7 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem closing_double_twelve_ten_eleven_terminal_cover (tail : List Nat) :
    ClosingTerminalCover (12::12::10::11::6::10::10::1::tail) [] [] := by
  exact closing_terminal_cover_of_filtered_roots (12::12::10::11::6::10::10::1::tail) [] [] []
    (n87_b1 tail) (n102_b1 tail)

theorem closing_double_twelve_ten_eleven_actual_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (tail : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hLength : (12::12::10::11::6::10::10::1::tail).length=10)
    (hTake : (Q 1).take 10=(12::12::10::11::6::10::10::1::tail)) :
    False := by
  apply closing_tail_rejected_by_terminal_finite_check Q B (12::12::10::11::6::10::10::1::tail) n
    [] [] hWhole hLength hTake
  · change ClosingTerminalCover (12::12::10::11::6::10::10::1::tail.take 1) [] []
    exact closing_double_twelve_ten_eleven_terminal_cover (tail.take 1)
  · exact closing_double_twelve_ten_eleven_terminal_cover tail
  · unfold ClosingFinitePossible
    cases decide ((ClosingActualOneRow Q).2.1=0 ∧
      (ClosingActualOneRow Q).2.2=0) <;> rfl

end ClosingSavedDoubleTwelveTenElevenExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_45
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_50
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_40
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_51
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_7
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_21
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_23
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_24
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_25
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_26
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_31
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_32
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_72
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_73
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_75
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_76
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_74
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_77
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_78
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_85
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_71
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_86
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_22
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_33
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_91
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_39
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_52
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_92
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_90
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_93
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_94
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_79
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_80
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_95
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_96
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_97
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_98
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_99
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_100
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.local_edges_101
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n45_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n50_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n45_b9
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n50_b9
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n40_b2
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n40_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n51_b2
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n51_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n7_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n21_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n23_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.p24_a10_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.p25_a10_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n26_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n31_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n32_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n72_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n73_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n75_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n76_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.p74_a13_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.p77_a13_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n78_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n85_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n71_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n86_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n87_b1
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.p7_a10_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.p21_a10_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n22_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n33_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n91_b2
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n39_b5
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n52_b5
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n92_b2
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n90_b5
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n93_b5
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n94_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n79_b9
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n80_b9
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n95_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n96_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n97_b9
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n98_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n99_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n100_b9
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n101_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.n102_b1
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.closing_double_twelve_ten_eleven_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedDoubleTwelveTenElevenExclusion.closing_double_twelve_ten_eleven_actual_impossible
