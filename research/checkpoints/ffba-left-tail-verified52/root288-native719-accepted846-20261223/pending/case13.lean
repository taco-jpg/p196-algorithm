import P196.UniformCapLeftTailDynamics.RootEightClosingSavedThirteenEighteenTwelveFiveExclusion

/-! Empty terminal coverage from one recorded closing case.
The fixed target prefix is retained exactly and its later tail is arbitrary.
Recorded one-cell equations and accepted filtered-node steps carry the proof.
The saved source and image endpoint ports remain separate.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor
open ClosingTailFiniteCover ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedThirteenSixteenSevenTwoExclusion

theorem local_edges_1971 :
    prefixPortTransitions 16 [] 0 1 0 0 8=[(3,1,0),(3,1,1)] := by
  decide +kernel

theorem local_edges_1985 :
    prefixPortTransitions 2 [] 0 1 1 1 0=[(15,1,0),(15,1,1)] := by
  decide +kernel

theorem local_edges_1975 :
    prefixPortTransitions 11 [] 0 1 1 0 1=[] := by
  decide +kernel

theorem local_edges_1976 :
    prefixPortTransitions 11 [] 0 1 1 1 2=[] := by
  decide +kernel

theorem local_edges_1977 :
    prefixPortTransitions 2 [] 0 0 0 1 1=[(5,1,0),(5,1,1)] := by
  decide +kernel

theorem local_edges_1951 :
    prefixPortTransitions 13 [] 1 0 1 0 7=[(12,1,0),(12,1,1)] := by
  decide +kernel

theorem local_edges_1952 :
    prefixPortTransitions 13 [] 1 0 1 1 8=[(17,0,0),(17,0,1)] := by
  decide +kernel

theorem local_edges_1953 :
    prefixPortTransitions 16 [] 0 0 1 0 9=[(13,1,0),(13,1,1)] := by
  decide +kernel

theorem local_edges_1972 :
    prefixPortTransitions 11 [] 0 0 0 0 2=[(4,1,0)] := by
  decide +kernel

theorem local_edges_1835 :
    prefixPortTransitions 16 [] 0 0 0 0 6=[] := by
  decide +kernel

theorem local_edges_1341 :
    prefixPortTransitions 0 [] 0 0 1 1 0=[(15,0,0),(15,0,1)] := by
  decide +kernel

theorem local_edges_1836 :
    prefixPortTransitions 16 [] 0 0 0 1 7=[(4,1,1)] := by
  decide +kernel

theorem local_edges_1964 :
    prefixPortTransitions 13 [] 0 1 0 0 6=[(3,0,0),(3,0,1)] := by
  decide +kernel

theorem local_edges_1838 :
    prefixPortTransitions 16 [] 0 1 1 0 5=[] := by
  decide +kernel

theorem local_edges_1839 :
    prefixPortTransitions 16 [] 0 1 1 1 6=[] := by
  decide +kernel

theorem local_edges_1965 :
    prefixPortTransitions 13 [] 0 1 0 1 7=[(7,1,0),(7,1,1)] := by
  decide +kernel

theorem local_edges_1966 :
    prefixPortTransitions 16 [] 0 1 0 1 9=[(8,0,0),(8,0,1)] := by
  decide +kernel

theorem local_edges_1973 :
    prefixPortTransitions 11 [] 0 0 0 1 3=[(9,0,0),(9,0,1)] := by
  decide +kernel

theorem local_edges_1974 :
    prefixPortTransitions 2 [] 0 0 0 0 0=[(1,0,0),(1,0,1)] := by
  decide +kernel

theorem local_edges_1978 :
    prefixPortTransitions 7 [] 0 1 0 0 6=[(0,0,0),(0,0,1)] := by
  decide +kernel

theorem local_edges_1986 :
    prefixPortTransitions 7 [] 0 1 0 1 7=[(4,1,1)] := by
  decide +kernel

theorem n1950_b1 (tail : List Nat) :
    FilteredNodeCoverage (13::16::7::2::11::16::13::16::0::tail) [] 0 1 0 0 3 1 [] := by
  exact filtered_node_cons 13 (16::7::2::11::16::13::16::0::tail) [] 0 1 0 0 3 1 [] (fun _ => []) ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_0
    (by intro edge hEdge; cases hEdge)

theorem n1971_b8 (tail : List Nat) :
    FilteredNodeCoverage (16::7::2::11::16::13::16::0::tail) [] 0 1 0 0 8 8 [] := by
  exact filtered_node_cons 16 (7::2::11::16::13::16::0::tail) [] 0 1 0 0 8 8 [(3,1,0),(3,1,1)] (fun _ => []) local_edges_1971
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 8 (7::2::11::16::13::16::0::tail) [] 0 0 1 0 7 []
        exact filtered_prepend_outside 3 8 (7::2::11::16::13::16::0::tail) [] 0 0 1 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 8 (7::2::11::16::13::16::0::tail) [] 0 0 1 1 8 []
        exact filtered_prepend_outside 3 8 (7::2::11::16::13::16::0::tail) [] 0 0 1 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1985_b4 (tail : List Nat) :
    FilteredNodeCoverage (2::11::16::13::16::0::tail) [] 0 1 1 1 0 4 [] := by
  exact filtered_node_cons 2 (11::16::13::16::0::tail) [] 0 1 1 1 0 4 [(15,1,0),(15,1,1)] (fun _ => []) local_edges_1985
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 4 (11::16::13::16::0::tail) [] 1 1 1 0 1 []
        exact filtered_prepend_outside 15 4 (11::16::13::16::0::tail) [] 1 1 1 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 4 (11::16::13::16::0::tail) [] 1 1 1 1 2 []
        exact filtered_prepend_outside 15 4 (11::16::13::16::0::tail) [] 1 1 1 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1975_b5 (tail : List Nat) :
    FilteredNodeCoverage (11::16::13::16::0::tail) [] 0 1 1 0 1 5 [] := by
  exact filtered_node_cons 11 (16::13::16::0::tail) [] 0 1 1 0 1 5 [] (fun _ => []) local_edges_1975
    (by intro edge hEdge; cases hEdge)

theorem n1976_b5 (tail : List Nat) :
    FilteredNodeCoverage (11::16::13::16::0::tail) [] 0 1 1 1 2 5 [] := by
  exact filtered_node_cons 11 (16::13::16::0::tail) [] 0 1 1 1 2 5 [] (fun _ => []) local_edges_1976
    (by intro edge hEdge; cases hEdge)

theorem n1977_b0 (tail : List Nat) :
    FilteredNodeCoverage (2::11::16::13::16::0::tail) [] 0 0 0 1 1 0 [] := by
  exact filtered_node_cons 2 (11::16::13::16::0::tail) [] 0 0 0 1 1 0 [(5,1,0),(5,1,1)] (fun _ => []) local_edges_1977
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 0 (11::16::13::16::0::tail) [] 0 1 1 0 1 []
        exact filtered_prepend_normal 5 0 (11::16::13::16::0::tail) [] 0 1 1 0 1 [] (by decide) (n1975_b5 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 0 (11::16::13::16::0::tail) [] 0 1 1 1 2 []
        exact filtered_prepend_normal 5 0 (11::16::13::16::0::tail) [] 0 1 1 1 2 [] (by decide) (n1976_b5 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem p1951_b3 (tail : List Nat) :
    FilteredPrependCoverage 13 3 (13::16::0::tail) [] 1 0 1 0 7 [] := by
  exact filtered_prepend_cons 13 13 (16::0::tail) [] 1 0 1 0 7 3 [(12,1,0),(12,1,1)] (fun _ => []) local_edges_1951
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 12 3 (16::0::tail) [] 1 0 1 0 6 []
        exact filtered_double_prepend_excess_high_one 13 12 3 (16::0::tail) [] 1 0 1 0 6 (by decide) (by decide) (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 12 3 (16::0::tail) [] 1 0 1 1 7 []
        exact filtered_double_prepend_excess_high_one 13 12 3 (16::0::tail) [] 1 0 1 1 7 (by decide) (by decide) (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem p1952_b3 (tail : List Nat) :
    FilteredPrependCoverage 13 3 (13::16::0::tail) [] 1 0 1 1 8 [] := by
  exact filtered_prepend_cons 13 13 (16::0::tail) [] 1 0 1 1 8 3 [(17,0,0),(17,0,1)] (fun _ => []) local_edges_1952
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 17 3 (16::0::tail) [] 1 1 0 0 5 []
        exact filtered_double_prepend_excess_high_one 13 17 3 (16::0::tail) [] 1 1 0 0 5 (by decide) (by decide) (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 13 17 3 (16::0::tail) [] 1 1 0 1 6 []
        exact filtered_double_prepend_excess_high_one 13 17 3 (16::0::tail) [] 1 1 0 1 6 (by decide) (by decide) (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1953_b3 (tail : List Nat) :
    FilteredNodeCoverage (16::13::16::0::tail) [] 0 0 1 0 9 3 [] := by
  exact filtered_node_cons 16 (13::16::0::tail) [] 0 0 1 0 9 3 [(13,1,0),(13,1,1)] (fun _ => []) local_edges_1953
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 3 (13::16::0::tail) [] 1 0 1 0 7 []
        exact p1951_b3 tail),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 3 (13::16::0::tail) [] 1 0 1 1 8 []
        exact p1952_b3 tail),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1972_b1 (tail : List Nat) :
    FilteredNodeCoverage (11::16::13::16::0::tail) [] 0 0 0 0 2 1 [] := by
  exact filtered_node_cons 11 (16::13::16::0::tail) [] 0 0 0 0 2 1 [(4,1,0)] (fun _ => []) local_edges_1972
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 1 (16::13::16::0::tail) [] 0 0 1 0 9 []
        exact filtered_prepend_normal 4 1 (16::13::16::0::tail) [] 0 0 1 0 9 [] (by decide) (n1953_b3 tail)),(by intro edge hEdge; cases hEdge)⟩)

theorem n1963_b8 (tail : List Nat) :
    FilteredNodeCoverage (16::13::16::0::tail) [] 0 1 0 0 8 8 [] := by
  exact filtered_node_cons 16 (13::16::0::tail) [] 0 1 0 0 8 8 [(3,1,0),(3,1,1)] (fun _ => []) local_edges_1971
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 8 (13::16::0::tail) [] 0 0 1 0 7 []
        exact filtered_prepend_outside 3 8 (13::16::0::tail) [] 0 0 1 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 8 (13::16::0::tail) [] 0 0 1 1 8 []
        exact filtered_prepend_outside 3 8 (13::16::0::tail) [] 0 0 1 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1835_b3 (tail : List Nat) :
    FilteredNodeCoverage (16::0::tail) [] 0 0 0 0 6 3 [] := by
  exact filtered_node_cons 16 (0::tail) [] 0 0 0 0 6 3 [] (fun _ => []) local_edges_1835
    (by intro edge hEdge; cases hEdge)

theorem n1341_b1 (tail : List Nat) :
    FilteredNodeCoverage (0::tail) [] 0 0 1 1 0 1 [] := by
  exact filtered_node_cons 0 tail [] 0 0 1 1 0 1 [(15,0,0),(15,0,1)] (fun _ => []) local_edges_1341
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 1 tail [] 1 1 0 0 0 []
        exact filtered_prepend_outside 15 1 tail [] 1 1 0 0 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 1 tail [] 1 1 0 1 1 []
        exact filtered_prepend_outside 15 1 tail [] 1 1 0 1 1 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1836_b3 (tail : List Nat) :
    FilteredNodeCoverage (16::0::tail) [] 0 0 0 1 7 3 [] := by
  exact filtered_node_cons 16 (0::tail) [] 0 0 0 1 7 3 [(4,1,1)] (fun _ => []) local_edges_1836
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 3 (0::tail) [] 0 0 1 1 0 []
        exact filtered_prepend_normal 4 3 (0::tail) [] 0 0 1 1 0 [] (by decide) (n1341_b1 tail)),(by intro edge hEdge; cases hEdge)⟩)

theorem n1964_b0 (tail : List Nat) :
    FilteredNodeCoverage (13::16::0::tail) [] 0 1 0 0 6 0 [] := by
  exact filtered_node_cons 13 (16::0::tail) [] 0 1 0 0 6 0 [(3,0,0),(3,0,1)] (fun _ => []) local_edges_1964
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 0 (16::0::tail) [] 0 0 0 0 6 []
        exact filtered_prepend_normal 3 0 (16::0::tail) [] 0 0 0 0 6 [] (by decide) (n1835_b3 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 0 (16::0::tail) [] 0 0 0 1 7 []
        exact filtered_prepend_normal 3 0 (16::0::tail) [] 0 0 0 1 7 [] (by decide) (n1836_b3 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1838_b7 (tail : List Nat) :
    FilteredNodeCoverage (16::0::tail) [] 0 1 1 0 5 7 [] := by
  exact filtered_node_cons 16 (0::tail) [] 0 1 1 0 5 7 [] (fun _ => []) local_edges_1838
    (by intro edge hEdge; cases hEdge)

theorem n1839_b7 (tail : List Nat) :
    FilteredNodeCoverage (16::0::tail) [] 0 1 1 1 6 7 [] := by
  exact filtered_node_cons 16 (0::tail) [] 0 1 1 1 6 7 [] (fun _ => []) local_edges_1839
    (by intro edge hEdge; cases hEdge)

theorem n1965_b0 (tail : List Nat) :
    FilteredNodeCoverage (13::16::0::tail) [] 0 1 0 1 7 0 [] := by
  exact filtered_node_cons 13 (16::0::tail) [] 0 1 0 1 7 0 [(7,1,0),(7,1,1)] (fun _ => []) local_edges_1965
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 0 (16::0::tail) [] 0 1 1 0 5 []
        exact filtered_prepend_normal 7 0 (16::0::tail) [] 0 1 1 0 5 [] (by decide) (n1838_b7 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 0 (16::0::tail) [] 0 1 1 1 6 []
        exact filtered_prepend_normal 7 0 (16::0::tail) [] 0 1 1 1 6 [] (by decide) (n1839_b7 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1966_b8 (tail : List Nat) :
    FilteredNodeCoverage (16::13::16::0::tail) [] 0 1 0 1 9 8 [] := by
  exact filtered_node_cons 16 (13::16::0::tail) [] 0 1 0 1 9 8 [(8,0,0),(8,0,1)] (fun _ => []) local_edges_1966
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 8 (13::16::0::tail) [] 0 1 0 0 6 []
        exact filtered_prepend_normal 8 8 (13::16::0::tail) [] 0 1 0 0 6 [] (by decide) (n1964_b0 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 8 (13::16::0::tail) [] 0 1 0 1 7 []
        exact filtered_prepend_normal 8 8 (13::16::0::tail) [] 0 1 0 1 7 [] (by decide) (n1965_b0 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1973_b1 (tail : List Nat) :
    FilteredNodeCoverage (11::16::13::16::0::tail) [] 0 0 0 1 3 1 [] := by
  exact filtered_node_cons 11 (16::13::16::0::tail) [] 0 0 0 1 3 1 [(9,0,0),(9,0,1)] (fun _ => []) local_edges_1973
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (16::13::16::0::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 1 (16::13::16::0::tail) [] 0 1 0 0 8 [] (by decide) (n1963_b8 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (16::13::16::0::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 1 (16::13::16::0::tail) [] 0 1 0 1 9 [] (by decide) (n1966_b8 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1974_b0 (tail : List Nat) :
    FilteredNodeCoverage (2::11::16::13::16::0::tail) [] 0 0 0 0 0 0 [] := by
  exact filtered_node_cons 2 (11::16::13::16::0::tail) [] 0 0 0 0 0 0 [(1,0,0),(1,0,1)] (fun _ => []) local_edges_1974
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 0 (11::16::13::16::0::tail) [] 0 0 0 0 2 []
        exact filtered_prepend_normal 1 0 (11::16::13::16::0::tail) [] 0 0 0 0 2 [] (by decide) (n1972_b1 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 0 (11::16::13::16::0::tail) [] 0 0 0 1 3 []
        exact filtered_prepend_normal 1 0 (11::16::13::16::0::tail) [] 0 0 0 1 3 [] (by decide) (n1973_b1 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1978_b0 (tail : List Nat) :
    FilteredNodeCoverage (7::2::11::16::13::16::0::tail) [] 0 1 0 0 6 0 [] := by
  exact filtered_node_cons 7 (2::11::16::13::16::0::tail) [] 0 1 0 0 6 0 [(0,0,0),(0,0,1)] (fun _ => []) local_edges_1978
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 0 (2::11::16::13::16::0::tail) [] 0 0 0 0 0 []
        exact filtered_prepend_normal 0 0 (2::11::16::13::16::0::tail) [] 0 0 0 0 0 [] (by decide) (n1974_b0 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 0 (2::11::16::13::16::0::tail) [] 0 0 0 1 1 []
        exact filtered_prepend_normal 0 0 (2::11::16::13::16::0::tail) [] 0 0 0 1 1 [] (by decide) (n1977_b0 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1986_b0 (tail : List Nat) :
    FilteredNodeCoverage (7::2::11::16::13::16::0::tail) [] 0 1 0 1 7 0 [] := by
  exact filtered_node_cons 7 (2::11::16::13::16::0::tail) [] 0 1 0 1 7 0 [(4,1,1)] (fun _ => []) local_edges_1986
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 0 (2::11::16::13::16::0::tail) [] 0 1 1 1 0 []
        exact filtered_prepend_normal 4 0 (2::11::16::13::16::0::tail) [] 0 1 1 1 0 [] (by decide) (n1985_b4 tail)),(by intro edge hEdge; cases hEdge)⟩)

theorem n1987_b8 (tail : List Nat) :
    FilteredNodeCoverage (16::7::2::11::16::13::16::0::tail) [] 0 1 0 1 9 8 [] := by
  exact filtered_node_cons 16 (7::2::11::16::13::16::0::tail) [] 0 1 0 1 9 8 [(8,0,0),(8,0,1)] (fun _ => []) local_edges_1966
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 8 (7::2::11::16::13::16::0::tail) [] 0 1 0 0 6 []
        exact filtered_prepend_normal 8 8 (7::2::11::16::13::16::0::tail) [] 0 1 0 0 6 [] (by decide) (n1978_b0 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 8 (7::2::11::16::13::16::0::tail) [] 0 1 0 1 7 []
        exact filtered_prepend_normal 8 8 (7::2::11::16::13::16::0::tail) [] 0 1 0 1 7 [] (by decide) (n1986_b0 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem n1988_b1 (tail : List Nat) :
    FilteredNodeCoverage (13::16::7::2::11::16::13::16::0::tail) [] 0 1 0 1 4 1 [] := by
  exact filtered_node_cons 13 (16::7::2::11::16::13::16::0::tail) [] 0 1 0 1 4 1 [(9,0,0),(9,0,1)] (fun _ => []) ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_1
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (16::7::2::11::16::13::16::0::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 1 (16::7::2::11::16::13::16::0::tail) [] 0 1 0 0 8 [] (by decide) (n1971_b8 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (16::7::2::11::16::13::16::0::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 1 (16::7::2::11::16::13::16::0::tail) [] 0 1 0 1 9 [] (by decide) (n1987_b8 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem closing_thirteen_sixteen_seven_two_terminal_cover (tail : List Nat) :
    ClosingTerminalCover (13::16::7::2::11::16::13::16::0::tail) [] [] := by
  exact closing_terminal_cover_of_filtered_roots (13::16::7::2::11::16::13::16::0::tail) [] [] []
    (n1950_b1 tail) (n1988_b1 tail)

theorem closing_thirteen_sixteen_seven_two_actual_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (tail : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hLength : (13::16::7::2::11::16::13::16::0::tail).length=10)
    (hTake : (Q 1).take 10=(13::16::7::2::11::16::13::16::0::tail)) :
    False := by
  apply closing_tail_rejected_by_terminal_finite_check Q B (13::16::7::2::11::16::13::16::0::tail) n
    [] [] hWhole hLength hTake
  · change ClosingTerminalCover (13::16::7::2::11::16::13::16::0::tail.take 0) [] []
    exact closing_thirteen_sixteen_seven_two_terminal_cover (tail.take 0)
  · exact closing_thirteen_sixteen_seven_two_terminal_cover tail
  · unfold ClosingFinitePossible
    cases decide ((ClosingActualOneRow Q).2.1=0 ∧
      (ClosingActualOneRow Q).2.2=0) <;> rfl

end ClosingSavedThirteenSixteenSevenTwoExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1971
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1985
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1975
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1976
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1977
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1951
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1952
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1953
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1972
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1835
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1341
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1836
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1964
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1838
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1839
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1965
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1966
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1973
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1974
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1978
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.local_edges_1986
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1950_b1
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1971_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1985_b4
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1975_b5
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1976_b5
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1977_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.p1951_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.p1952_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1953_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1972_b1
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1963_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1835_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1341_b1
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1836_b3
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1964_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1838_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1839_b7
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1965_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1966_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1973_b1
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1974_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1978_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1986_b0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1987_b8
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.n1988_b1
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.closing_thirteen_sixteen_seven_two_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenSixteenSevenTwoExclusion.closing_thirteen_sixteen_seven_two_actual_impossible
