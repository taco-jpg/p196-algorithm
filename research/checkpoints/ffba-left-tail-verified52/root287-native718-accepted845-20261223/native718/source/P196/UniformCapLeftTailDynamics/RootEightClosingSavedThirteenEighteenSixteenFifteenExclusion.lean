import P196.UniformCapLeftTailDynamics.RootEightClosingSavedThirteenEighteenTwelveFiveExclusion

/-! An empty terminal cover from recorded first-chunk case6 equations.
The suffix following the fixed nine-cell prefix remains arbitrary.
Only one-cell transition equalities are new reduction goals.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor
open ClosingTailFiniteCover ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedThirteenEighteenSixteenFifteenExclusion

theorem recorded_edges_0 :
    prefixPortTransitions 0 [] 1 0 0 0 0=[] := by
  decide +kernel

theorem recorded_edges_1 :
    prefixPortTransitions 0 [] 1 0 0 1 1=[] := by
  decide +kernel

theorem recorded_edges_2 :
    prefixPortTransitions 6 [] 0 0 1 0 6=[(10,0,0),(10,0,1)] := by
  decide +kernel

theorem recorded_edges_3 :
    prefixPortTransitions 6 [] 0 0 1 1 7=[] := by
  decide +kernel

theorem recorded_edges_4 :
    prefixPortTransitions 6 [] 0 1 0 0 5=[(0,0,0),(0,0,1)] := by
  decide +kernel

theorem recorded_edges_5 :
    prefixPortTransitions 6 [] 0 1 0 1 6=[(4,1,1)] := by
  decide +kernel

theorem recorded_edges_6 :
    prefixPortTransitions 13 [] 1 1 0 0 6=[(2,1,0),(2,1,1)] := by
  decide +kernel

theorem recorded_edges_7 :
    prefixPortTransitions 13 [] 1 1 0 1 7=[(7,0,0),(7,0,1)] := by
  decide +kernel

theorem recorded_edges_8 :
    prefixPortTransitions 7 [] 0 1 1 1 0=[(18,0,0),(18,0,1)] := by
  decide +kernel

theorem recorded_edges_9 :
    prefixPortTransitions 7 [] 1 0 0 0 0=[(3,0,0),(3,0,1)] := by
  decide +kernel

theorem recorded_edges_10 :
    prefixPortTransitions 7 [] 1 0 0 1 1=[(7,1,0),(7,1,1)] := by
  decide +kernel

theorem recorded_edges_11 :
    prefixPortTransitions 8 [] 0 1 1 0 7=[(10,0,0),(10,0,1)] := by
  decide +kernel

theorem recorded_edges_12 :
    prefixPortTransitions 8 [] 0 1 1 1 8=[(9,1,1),(14,1,1)] := by
  decide +kernel

theorem recorded_edges_13 :
    prefixPortTransitions 15 [] 0 0 1 0 7=[(14,0,0),(14,0,1)] := by
  decide +kernel

theorem recorded_edges_14 :
    prefixPortTransitions 15 [] 0 0 1 1 8=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem recorded_edges_15 :
    prefixPortTransitions 15 [] 0 1 0 0 6=[(4,0,0),(4,0,1)] := by
  decide +kernel

theorem recorded_edges_16 :
    prefixPortTransitions 15 [] 0 1 0 1 7=[(8,1,0),(8,1,1)] := by
  decide +kernel

theorem recorded_edges_17 :
    prefixPortTransitions 16 [] 0 1 0 0 8=[(3,1,0),(3,1,1)] := by
  decide +kernel

theorem recorded_edges_18 :
    prefixPortTransitions 16 [] 0 1 0 1 9=[(8,0,0),(8,0,1)] := by
  decide +kernel

theorem zero_seven_left (tail : List Nat) :
    FilteredNodeCoverage (0::tail) [] 1 0 0 0 0 7 [] := by
  exact filtered_node_cons 0 tail [] 1 0 0 0 0 7 [] (fun _ => []) recorded_edges_0
    (by intro edge hEdge; cases hEdge)

theorem zero_seven_right (tail : List Nat) :
    FilteredNodeCoverage (0::tail) [] 1 0 0 1 1 7 [] := by
  exact filtered_node_cons 0 tail [] 1 0 0 1 1 7 [] (fun _ => []) recorded_edges_1
    (by intro edge hEdge; cases hEdge)

theorem six_three_left (tail : List Nat) :
    FilteredNodeCoverage (6::0::tail) [] 0 0 1 0 6 3 [] := by
  exact filtered_node_cons 6 (0::tail) [] 0 0 1 0 6 3 [(10,0,0),(10,0,1)] (fun _ => []) recorded_edges_2
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 3 (0::tail) [] 1 0 0 0 0 []
        exact filtered_prepend_normal 10 3 (0::tail) [] 1 0 0 0 0 [] (by decide) (zero_seven_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 3 (0::tail) [] 1 0 0 1 1 []
        exact filtered_prepend_normal 10 3 (0::tail) [] 1 0 0 1 1 [] (by decide) (zero_seven_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem six_three_right (tail : List Nat) :
    FilteredNodeCoverage (6::0::tail) [] 0 0 1 1 7 3 [] := by
  exact filtered_node_cons 6 (0::tail) [] 0 0 1 1 7 3 [] (fun _ => []) recorded_edges_3
    (by intro edge hEdge; cases hEdge)

theorem six_eight_left (tail : List Nat) :
    FilteredNodeCoverage (6::0::tail) [] 0 1 0 0 5 8 [] := by
  exact filtered_node_cons 6 (0::tail) [] 0 1 0 0 5 8 [(0,0,0),(0,0,1)] (fun _ => []) recorded_edges_4
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 8 (0::tail) [] 0 0 0 0 0 []
        exact filtered_prepend_outside 0 8 (0::tail) [] 0 0 0 0 0 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 0 8 (0::tail) [] 0 0 0 1 1 []
        exact filtered_prepend_outside 0 8 (0::tail) [] 0 0 0 1 1 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem six_eight_right (tail : List Nat) :
    FilteredNodeCoverage (6::0::tail) [] 0 1 0 1 6 8 [] := by
  exact filtered_node_cons 6 (0::tail) [] 0 1 0 1 6 8 [(4,1,1)] (fun _ => []) recorded_edges_5
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 8 (0::tail) [] 0 1 1 1 0 []
        exact filtered_prepend_outside 4 8 (0::tail) [] 0 1 1 1 0 (by decide)),(by intro edge hEdge; cases hEdge)⟩)

theorem thirteen_after_eighteen_left (tail : List Nat) :
    FilteredPrependCoverage 18 8 (13::6::0::tail) [] 1 1 0 0 6 [] := by
  exact filtered_prepend_cons 18 13 (6::0::tail) [] 1 1 0 0 6 8 [(2,1,0),(2,1,1)] (fun _ => []) recorded_edges_6
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 18 2 8 (6::0::tail) [] 0 0 1 0 6 []
        exact filtered_double_prepend_excess_low 18 2 8 (6::0::tail) [] 0 0 1 0 6 [] (by decide) (by decide) (six_three_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 18 2 8 (6::0::tail) [] 0 0 1 1 7 []
        exact filtered_double_prepend_excess_low 18 2 8 (6::0::tail) [] 0 0 1 1 7 [] (by decide) (by decide) (six_three_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem thirteen_after_eighteen_right (tail : List Nat) :
    FilteredPrependCoverage 18 8 (13::6::0::tail) [] 1 1 0 1 7 [] := by
  exact filtered_prepend_cons 18 13 (6::0::tail) [] 1 1 0 1 7 8 [(7,0,0),(7,0,1)] (fun _ => []) recorded_edges_7
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 18 7 8 (6::0::tail) [] 0 1 0 0 5 []
        exact filtered_double_prepend_excess_low 18 7 8 (6::0::tail) [] 0 1 0 0 5 [] (by decide) (by decide) (six_eight_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredDoublePrependCoverage 18 7 8 (6::0::tail) [] 0 1 0 1 6 []
        exact filtered_double_prepend_excess_low 18 7 8 (6::0::tail) [] 0 1 0 1 6 [] (by decide) (by decide) (six_eight_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem seven_eight_right (tail : List Nat) :
    FilteredNodeCoverage (7::13::6::0::tail) [] 0 1 1 1 0 8 [] := by
  exact filtered_node_cons 7 (13::6::0::tail) [] 0 1 1 1 0 8 [(18,0,0),(18,0,1)] (fun _ => []) recorded_edges_8
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 8 (13::6::0::tail) [] 1 1 0 0 6 []
        exact thirteen_after_eighteen_left tail),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 8 (13::6::0::tail) [] 1 1 0 1 7 []
        exact thirteen_after_eighteen_right tail),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem seven_nine_left (tail : List Nat) :
    FilteredNodeCoverage (7::13::6::0::tail) [] 1 0 0 0 0 9 [] := by
  exact filtered_node_cons 7 (13::6::0::tail) [] 1 0 0 0 0 9 [(3,0,0),(3,0,1)] (fun _ => []) recorded_edges_9
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 9 (13::6::0::tail) [] 0 0 0 0 7 []
        exact filtered_prepend_outside 3 9 (13::6::0::tail) [] 0 0 0 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 9 (13::6::0::tail) [] 0 0 0 1 8 []
        exact filtered_prepend_outside 3 9 (13::6::0::tail) [] 0 0 0 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem seven_nine_right (tail : List Nat) :
    FilteredNodeCoverage (7::13::6::0::tail) [] 1 0 0 1 1 9 [] := by
  exact filtered_node_cons 7 (13::6::0::tail) [] 1 0 0 1 1 9 [(7,1,0),(7,1,1)] (fun _ => []) recorded_edges_10
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 9 (13::6::0::tail) [] 0 1 1 0 6 []
        exact filtered_prepend_outside 7 9 (13::6::0::tail) [] 0 1 1 0 6 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 7 9 (13::6::0::tail) [] 0 1 1 1 7 []
        exact filtered_prepend_outside 7 9 (13::6::0::tail) [] 0 1 1 1 7 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem eight_one_left (tail : List Nat) :
    FilteredNodeCoverage (8::7::13::6::0::tail) [] 0 1 1 0 7 1 [] := by
  exact filtered_node_cons 8 (7::13::6::0::tail) [] 0 1 1 0 7 1 [(10,0,0),(10,0,1)] (fun _ => []) recorded_edges_11
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 1 (7::13::6::0::tail) [] 1 0 0 0 0 []
        exact filtered_prepend_normal 10 1 (7::13::6::0::tail) [] 1 0 0 0 0 [] (by decide) (seven_nine_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 10 1 (7::13::6::0::tail) [] 1 0 0 1 1 []
        exact filtered_prepend_normal 10 1 (7::13::6::0::tail) [] 1 0 0 1 1 [] (by decide) (seven_nine_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem eight_one_right (tail : List Nat) :
    FilteredNodeCoverage (8::7::13::6::0::tail) [] 0 1 1 1 8 1 [] := by
  exact filtered_node_cons 8 (7::13::6::0::tail) [] 0 1 1 1 8 1 [(9,1,1),(14,1,1)] (fun _ => []) recorded_edges_12
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (7::13::6::0::tail) [] 0 1 1 1 0 []
        exact filtered_prepend_normal 9 1 (7::13::6::0::tail) [] 0 1 1 1 0 [] (by decide) (seven_eight_right tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 1 (7::13::6::0::tail) [] 1 1 1 1 0 []
        exact filtered_prepend_outside 14 1 (7::13::6::0::tail) [] 1 1 1 1 0 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem fifteen_two_left (tail : List Nat) :
    FilteredNodeCoverage (15::8::7::13::6::0::tail) [] 0 0 1 0 7 2 [] := by
  exact filtered_node_cons 15 (8::7::13::6::0::tail) [] 0 0 1 0 7 2 [(14,0,0),(14,0,1)] (fun _ => []) recorded_edges_13
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 2 (8::7::13::6::0::tail) [] 1 0 0 0 8 []
        exact filtered_prepend_outside 14 2 (8::7::13::6::0::tail) [] 1 0 0 0 8 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 14 2 (8::7::13::6::0::tail) [] 1 0 0 1 9 []
        exact filtered_prepend_outside 14 2 (8::7::13::6::0::tail) [] 1 0 0 1 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem fifteen_two_right (tail : List Nat) :
    FilteredNodeCoverage (15::8::7::13::6::0::tail) [] 0 0 1 1 8 2 [] := by
  exact filtered_node_cons 15 (8::7::13::6::0::tail) [] 0 0 1 1 8 2 [(18,1,0),(18,1,1)] (fun _ => []) recorded_edges_14
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 2 (8::7::13::6::0::tail) [] 1 1 1 0 7 []
        exact filtered_prepend_outside 18 2 (8::7::13::6::0::tail) [] 1 1 1 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 2 (8::7::13::6::0::tail) [] 1 1 1 1 8 []
        exact filtered_prepend_outside 18 2 (8::7::13::6::0::tail) [] 1 1 1 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem fifteen_seven_left (tail : List Nat) :
    FilteredNodeCoverage (15::8::7::13::6::0::tail) [] 0 1 0 0 6 7 [] := by
  exact filtered_node_cons 15 (8::7::13::6::0::tail) [] 0 1 0 0 6 7 [(4,0,0),(4,0,1)] (fun _ => []) recorded_edges_15
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 7 (8::7::13::6::0::tail) [] 0 0 0 0 8 []
        exact filtered_prepend_outside 4 7 (8::7::13::6::0::tail) [] 0 0 0 0 8 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 7 (8::7::13::6::0::tail) [] 0 0 0 1 9 []
        exact filtered_prepend_outside 4 7 (8::7::13::6::0::tail) [] 0 0 0 1 9 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem fifteen_seven_right (tail : List Nat) :
    FilteredNodeCoverage (15::8::7::13::6::0::tail) [] 0 1 0 1 7 7 [] := by
  exact filtered_node_cons 15 (8::7::13::6::0::tail) [] 0 1 0 1 7 7 [(8,1,0),(8,1,1)] (fun _ => []) recorded_edges_16
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 7 (8::7::13::6::0::tail) [] 0 1 1 0 7 []
        exact filtered_prepend_normal 8 7 (8::7::13::6::0::tail) [] 0 1 1 0 7 [] (by decide) (eight_one_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 7 (8::7::13::6::0::tail) [] 0 1 1 1 8 []
        exact filtered_prepend_normal 8 7 (8::7::13::6::0::tail) [] 0 1 1 1 8 [] (by decide) (eight_one_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem sixteen_one_left (tail : List Nat) :
    FilteredNodeCoverage (16::15::8::7::13::6::0::tail) [] 0 1 0 0 8 1 [] := by
  exact filtered_node_cons 16 (15::8::7::13::6::0::tail) [] 0 1 0 0 8 1 [(3,1,0),(3,1,1)] (fun _ => []) recorded_edges_17
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 (15::8::7::13::6::0::tail) [] 0 0 1 0 7 []
        exact filtered_prepend_normal 3 1 (15::8::7::13::6::0::tail) [] 0 0 1 0 7 [] (by decide) (fifteen_two_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 3 1 (15::8::7::13::6::0::tail) [] 0 0 1 1 8 []
        exact filtered_prepend_normal 3 1 (15::8::7::13::6::0::tail) [] 0 0 1 1 8 [] (by decide) (fifteen_two_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem sixteen_one_right (tail : List Nat) :
    FilteredNodeCoverage (16::15::8::7::13::6::0::tail) [] 0 1 0 1 9 1 [] := by
  exact filtered_node_cons 16 (15::8::7::13::6::0::tail) [] 0 1 0 1 9 1 [(8,0,0),(8,0,1)] (fun _ => []) recorded_edges_18
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 (15::8::7::13::6::0::tail) [] 0 1 0 0 6 []
        exact filtered_prepend_normal 8 1 (15::8::7::13::6::0::tail) [] 0 1 0 0 6 [] (by decide) (fifteen_seven_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 (15::8::7::13::6::0::tail) [] 0 1 0 1 7 []
        exact filtered_prepend_normal 8 1 (15::8::7::13::6::0::tail) [] 0 1 0 1 7 [] (by decide) (fifteen_seven_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem eighteen_eight_left (tail : List Nat) :
    FilteredNodeCoverage (18::16::15::8::7::13::6::0::tail) [] 0 1 0 0 8 8 [] := by
  exact filtered_node_cons 18 (16::15::8::7::13::6::0::tail) [] 0 1 0 0 8 8 [] (fun _ => []) ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_2
    (by intro edge hEdge; cases hEdge)

theorem eighteen_eight_right (tail : List Nat) :
    FilteredNodeCoverage (18::16::15::8::7::13::6::0::tail) [] 0 1 0 1 9 8 [] := by
  exact filtered_node_cons 18 (16::15::8::7::13::6::0::tail) [] 0 1 0 1 9 8 [(9,0,0),(9,0,1)] (fun _ => []) ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_3
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 8 (16::15::8::7::13::6::0::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 8 (16::15::8::7::13::6::0::tail) [] 0 1 0 0 8 [] (by decide) (sixteen_one_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 8 (16::15::8::7::13::6::0::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 8 (16::15::8::7::13::6::0::tail) [] 0 1 0 1 9 [] (by decide) (sixteen_one_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem thirteen_one_left (tail : List Nat) :
    FilteredNodeCoverage (13::18::16::15::8::7::13::6::0::tail) [] 0 1 0 0 3 1 [] := by
  exact filtered_node_cons 13 (18::16::15::8::7::13::6::0::tail) [] 0 1 0 0 3 1 [] (fun _ => []) ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_0
    (by intro edge hEdge; cases hEdge)

theorem thirteen_one_right (tail : List Nat) :
    FilteredNodeCoverage (13::18::16::15::8::7::13::6::0::tail) [] 0 1 0 1 4 1 [] := by
  exact filtered_node_cons 13 (18::16::15::8::7::13::6::0::tail) [] 0 1 0 1 4 1 [(9,0,0),(9,0,1)] (fun _ => []) ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_1
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (18::16::15::8::7::13::6::0::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 1 (18::16::15::8::7::13::6::0::tail) [] 0 1 0 0 8 [] (by decide) (eighteen_eight_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (18::16::15::8::7::13::6::0::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 1 (18::16::15::8::7::13::6::0::tail) [] 0 1 0 1 9 [] (by decide) (eighteen_eight_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem closing_thirteen_eighteen_sixteen_fifteen_eight_seven_thirteen_six_zero_terminal_cover
    (tail : List Nat) :
    ClosingTerminalCover (13::18::16::15::8::7::13::6::0::tail) [] [] := by
  exact closing_terminal_cover_of_filtered_roots (13::18::16::15::8::7::13::6::0::tail) [] [] []
    (thirteen_one_left tail) (thirteen_one_right tail)

theorem closing_thirteen_eighteen_sixteen_fifteen_eight_seven_thirteen_six_zero_actual_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (tail : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hLength : (13::18::16::15::8::7::13::6::0::tail).length=10)
    (hTake : (Q 1).take 10=(13::18::16::15::8::7::13::6::0::tail)) :
    False := by
  apply closing_tail_rejected_by_terminal_finite_check Q B (13::18::16::15::8::7::13::6::0::tail) n
    [] [] hWhole hLength hTake
  · change ClosingTerminalCover [13,18,16,15,8,7,13,6,0] [] []
    exact closing_thirteen_eighteen_sixteen_fifteen_eight_seven_thirteen_six_zero_terminal_cover []
  · exact closing_thirteen_eighteen_sixteen_fifteen_eight_seven_thirteen_six_zero_terminal_cover tail
  · unfold ClosingFinitePossible
    cases decide ((ClosingActualOneRow Q).2.1=0 ∧
      (ClosingActualOneRow Q).2.2=0) <;> rfl

end ClosingSavedThirteenEighteenSixteenFifteenExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_1
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_2
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_3
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_4
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_5
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_6
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_7
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_8
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_9
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_10
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_11
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_12
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_13
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_14
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_15
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_16
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_17
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.recorded_edges_18
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.zero_seven_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.zero_seven_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.six_three_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.six_three_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.six_eight_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.six_eight_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.thirteen_after_eighteen_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.thirteen_after_eighteen_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.seven_eight_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.seven_nine_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.seven_nine_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.eight_one_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.eight_one_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.fifteen_two_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.fifteen_two_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.fifteen_seven_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.fifteen_seven_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.sixteen_one_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.sixteen_one_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.eighteen_eight_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.eighteen_eight_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.thirteen_one_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.thirteen_one_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.closing_thirteen_eighteen_sixteen_fifteen_eight_seven_thirteen_six_zero_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenSixteenFifteenExclusion.closing_thirteen_eighteen_sixteen_fifteen_eight_seven_thirteen_six_zero_actual_impossible
