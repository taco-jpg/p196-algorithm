import P196.UniformCapLeftTailDynamics.RootEightClosingTerminalFilteredCoverage

/-! Empty closing covers from recorded one-cell equations in the first saved
closing chunk. The target suffix remains arbitrary. No inverse or complete
terminal checker is a reduction goal. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor
open ClosingTailFiniteCover ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedThirteenEighteenTwelveFiveExclusion

theorem saved_edges_0 :
    prefixPortTransitions 13 [] 0 1 0 0 3=[] := by
  decide +kernel

theorem saved_edges_1 :
    prefixPortTransitions 13 [] 0 1 0 1 4=[(9,0,0),(9,0,1)] := by
  decide +kernel

theorem saved_edges_2 :
    prefixPortTransitions 18 [] 0 1 0 0 8=[] := by
  decide +kernel

theorem saved_edges_3 :
    prefixPortTransitions 18 [] 0 1 0 1 9=[(9,0,0),(9,0,1)] := by
  decide +kernel

theorem saved_edges_4 :
    prefixPortTransitions 12 [] 0 1 0 0 8=[(1,1,0),(1,1,1)] := by
  decide +kernel

theorem saved_edges_5 :
    prefixPortTransitions 12 [] 0 1 0 1 9=[(6,0,0),(6,0,1)] := by
  decide +kernel

theorem saved_edges_6 :
    prefixPortTransitions 5 [] 0 0 1 0 3=[(11,0,0),(11,0,1)] := by
  decide +kernel

theorem saved_edges_7 :
    prefixPortTransitions 5 [] 0 0 1 1 4=[(15,1,0),(15,1,1)] := by
  decide +kernel

theorem saved_edges_8 :
    prefixPortTransitions 5 [] 0 1 0 0 2=[(1,0,0),(1,0,1)] := by
  decide +kernel

theorem saved_edges_9 :
    prefixPortTransitions 5 [] 0 1 0 1 3=[(5,1,0),(5,1,1)] := by
  decide +kernel

theorem saved_edges_10 :
    prefixPortTransitions 4 [] 0 1 1 0 1=[(11,0,0),(11,0,1)] := by
  decide +kernel

theorem saved_edges_11 :
    prefixPortTransitions 4 [] 0 1 1 1 2=[(15,1,0),(15,1,1)] := by
  decide +kernel

theorem saved_edges_12 :
    prefixPortTransitions 8 [] 0 1 1 0 1=[(13,0,0),(13,0,1)] := by
  decide +kernel

theorem saved_edges_13 :
    prefixPortTransitions 8 [] 0 1 1 1 2=[(17,1,0),(17,1,1)] := by
  decide +kernel

theorem five_zero_left (tail : List Nat) :
    FilteredNodeCoverage (5::tail) [] 0 0 1 0 3 0 [] := by
  exact filtered_node_cons 5 tail [] 0 0 1 0 3 0 [(11,0,0),(11,0,1)] (fun _ => []) saved_edges_6
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 0 tail [] 1 0 0 0 2 []
        exact filtered_prepend_outside 11 0 tail [] 1 0 0 0 2 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 0 tail [] 1 0 0 1 3 []
        exact filtered_prepend_outside 11 0 tail [] 1 0 0 1 3 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem five_zero_right (tail : List Nat) :
    FilteredNodeCoverage (5::tail) [] 0 0 1 1 4 0 [] := by
  exact filtered_node_cons 5 tail [] 0 0 1 1 4 0 [(15,1,0),(15,1,1)] (fun _ => []) saved_edges_7
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 tail [] 1 1 1 0 1 []
        exact filtered_prepend_outside 15 0 tail [] 1 1 1 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 tail [] 1 1 1 1 2 []
        exact filtered_prepend_outside 15 0 tail [] 1 1 1 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem five_five_left (tail : List Nat) :
    FilteredNodeCoverage (5::tail) [] 0 1 0 0 2 5 [] := by
  exact filtered_node_cons 5 tail [] 0 1 0 0 2 5 [(1,0,0),(1,0,1)] (fun _ => []) saved_edges_8
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 5 tail [] 0 0 0 0 2 []
        exact filtered_prepend_outside 1 5 tail [] 0 0 0 0 2 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 5 tail [] 0 0 0 1 3 []
        exact filtered_prepend_outside 1 5 tail [] 0 0 0 1 3 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem four_zero_left (tail : List Nat) :
    FilteredNodeCoverage (4::tail) [] 0 1 1 0 1 0 [] := by
  exact filtered_node_cons 4 tail [] 0 1 1 0 1 0 [(11,0,0),(11,0,1)] (fun _ => []) saved_edges_10
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 0 tail [] 1 0 0 0 2 []
        exact filtered_prepend_outside 11 0 tail [] 1 0 0 0 2 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 11 0 tail [] 1 0 0 1 3 []
        exact filtered_prepend_outside 11 0 tail [] 1 0 0 1 3 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem four_zero_right (tail : List Nat) :
    FilteredNodeCoverage (4::tail) [] 0 1 1 1 2 0 [] := by
  exact filtered_node_cons 4 tail [] 0 1 1 1 2 0 [(15,1,0),(15,1,1)] (fun _ => []) saved_edges_11
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 tail [] 1 1 1 0 1 []
        exact filtered_prepend_outside 15 0 tail [] 1 1 1 0 1 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 15 0 tail [] 1 1 1 1 2 []
        exact filtered_prepend_outside 15 0 tail [] 1 1 1 1 2 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem eight_zero_left (tail : List Nat) :
    FilteredNodeCoverage (8::tail) [] 0 1 1 0 1 0 [] := by
  exact filtered_node_cons 8 tail [] 0 1 1 0 1 0 [(13,0,0),(13,0,1)] (fun _ => []) saved_edges_12
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 0 tail [] 1 0 0 0 6 []
        exact filtered_prepend_outside 13 0 tail [] 1 0 0 0 6 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 13 0 tail [] 1 0 0 1 7 []
        exact filtered_prepend_outside 13 0 tail [] 1 0 0 1 7 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem eight_zero_right (tail : List Nat) :
    FilteredNodeCoverage (8::tail) [] 0 1 1 1 2 0 [] := by
  exact filtered_node_cons 8 tail [] 0 1 1 1 2 0 [(17,1,0),(17,1,1)] (fun _ => []) saved_edges_13
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 0 tail [] 1 1 1 0 5 []
        exact filtered_prepend_outside 17 0 tail [] 1 1 1 0 5 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 17 0 tail [] 1 1 1 1 6 []
        exact filtered_prepend_outside 17 0 tail [] 1 1 1 1 6 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem five_five_right (tail : List Nat)
    (hZero : FilteredNodeCoverage tail [] 0 1 1 0 1 0 [])
    (hOne : FilteredNodeCoverage tail [] 0 1 1 1 2 0 []) :
    FilteredNodeCoverage (5::tail) [] 0 1 0 1 3 5 [] := by
  exact filtered_node_cons 5 tail [] 0 1 0 1 3 5 [(5,1,0),(5,1,1)] (fun _ => []) saved_edges_9
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 5 tail [] 0 1 1 0 1 []
        exact filtered_prepend_normal 5 5 tail [] 0 1 1 0 1 [] (by decide) hZero),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 5 5 tail [] 0 1 1 1 2 []
        exact filtered_prepend_normal 5 5 tail [] 0 1 1 1 2 [] (by decide) hOne),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem twelve_one_left (tail : List Nat) :
    FilteredNodeCoverage (12::5::tail) [] 0 1 0 0 8 1 [] := by
  exact filtered_node_cons 12 (5::tail) [] 0 1 0 0 8 1 [(1,1,0),(1,1,1)] (fun _ => []) saved_edges_4
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 1 (5::tail) [] 0 0 1 0 3 []
        exact filtered_prepend_normal 1 1 (5::tail) [] 0 0 1 0 3 [] (by decide) (five_zero_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 1 1 (5::tail) [] 0 0 1 1 4 []
        exact filtered_prepend_normal 1 1 (5::tail) [] 0 0 1 1 4 [] (by decide) (five_zero_right tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem twelve_one_right (tail : List Nat)
    (hZero : FilteredNodeCoverage tail [] 0 1 1 0 1 0 [])
    (hOne : FilteredNodeCoverage tail [] 0 1 1 1 2 0 []) :
    FilteredNodeCoverage (12::5::tail) [] 0 1 0 1 9 1 [] := by
  exact filtered_node_cons 12 (5::tail) [] 0 1 0 1 9 1 [(6,0,0),(6,0,1)] (fun _ => []) saved_edges_5
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 1 (5::tail) [] 0 1 0 0 2 []
        exact filtered_prepend_normal 6 1 (5::tail) [] 0 1 0 0 2 [] (by decide) (five_five_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 6 1 (5::tail) [] 0 1 0 1 3 []
        exact filtered_prepend_normal 6 1 (5::tail) [] 0 1 0 1 3 [] (by decide) (five_five_right tail hZero hOne)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem eighteen_eight_left (tail : List Nat) :
    FilteredNodeCoverage (18::12::5::tail) [] 0 1 0 0 8 8 [] := by
  exact filtered_node_cons 18 (12::5::tail) [] 0 1 0 0 8 8 [] (fun _ => []) saved_edges_2
    (by intro edge hEdge; cases hEdge)

theorem eighteen_eight_right (tail : List Nat)
    (hZero : FilteredNodeCoverage tail [] 0 1 1 0 1 0 [])
    (hOne : FilteredNodeCoverage tail [] 0 1 1 1 2 0 []) :
    FilteredNodeCoverage (18::12::5::tail) [] 0 1 0 1 9 8 [] := by
  exact filtered_node_cons 18 (12::5::tail) [] 0 1 0 1 9 8 [(9,0,0),(9,0,1)] (fun _ => []) saved_edges_3
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 8 (12::5::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 8 (12::5::tail) [] 0 1 0 0 8 [] (by decide) (twelve_one_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 8 (12::5::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 8 (12::5::tail) [] 0 1 0 1 9 [] (by decide) (twelve_one_right tail hZero hOne)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem thirteen_one_left (tail : List Nat) :
    FilteredNodeCoverage (13::18::12::5::tail) [] 0 1 0 0 3 1 [] := by
  exact filtered_node_cons 13 (18::12::5::tail) [] 0 1 0 0 3 1 [] (fun _ => []) saved_edges_0
    (by intro edge hEdge; cases hEdge)

theorem thirteen_one_right (tail : List Nat)
    (hZero : FilteredNodeCoverage tail [] 0 1 1 0 1 0 [])
    (hOne : FilteredNodeCoverage tail [] 0 1 1 1 2 0 []) :
    FilteredNodeCoverage (13::18::12::5::tail) [] 0 1 0 1 4 1 [] := by
  exact filtered_node_cons 13 (18::12::5::tail) [] 0 1 0 1 4 1 [(9,0,0),(9,0,1)] (fun _ => []) saved_edges_1
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (18::12::5::tail) [] 0 1 0 0 8 []
        exact filtered_prepend_normal 9 1 (18::12::5::tail) [] 0 1 0 0 8 [] (by decide) (eighteen_eight_left tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 9 1 (18::12::5::tail) [] 0 1 0 1 9 []
        exact filtered_prepend_normal 9 1 (18::12::5::tail) [] 0 1 0 1 9 [] (by decide) (eighteen_eight_right tail hZero hOne)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem closing_thirteen_eighteen_twelve_five_cover
    (tail : List Nat)
    (hZero : FilteredNodeCoverage tail [] 0 1 1 0 1 0 [])
    (hOne : FilteredNodeCoverage tail [] 0 1 1 1 2 0 []) :
    ClosingTerminalCover (13::18::12::5::tail) [] [] := by
  exact closing_terminal_cover_of_filtered_roots (13::18::12::5::tail) [] [] []
    (thirteen_one_left tail) (thirteen_one_right tail hZero hOne)

theorem closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover
    (d : Nat) (tail : List Nat) (hd : d=4 ∨ d=8) :
    ClosingTerminalCover (13::18::12::5::d::tail) [] [] := by
  rcases hd with rfl | rfl
  · exact closing_thirteen_eighteen_twelve_five_cover (4::tail)
      (four_zero_left tail) (four_zero_right tail)
  · exact closing_thirteen_eighteen_twelve_five_cover (8::tail)
      (eight_zero_left tail) (eight_zero_right tail)

theorem closing_thirteen_eighteen_twelve_five_four_eight_actual_impossible
    (Q : Nat → List Nat) (B : List Nat) (n d : Nat) (tail : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hd : d=4 ∨ d=8)
    (hLength : (13::18::12::5::d::tail).length=10)
    (hTake : (Q 1).take 10=(13::18::12::5::d::tail)) :
    False := by
  apply closing_tail_rejected_by_terminal_finite_check Q B (13::18::12::5::d::tail) n
    [] [] hWhole hLength hTake
  · change ClosingTerminalCover (13::18::12::5::d::tail.take 4) [] []
    exact closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover d (tail.take 4) hd
  · exact closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover d tail hd
  · unfold ClosingFinitePossible
    cases decide ((ClosingActualOneRow Q).2.1=0 ∧
      (ClosingActualOneRow Q).2.2=0) <;> rfl

end ClosingSavedThirteenEighteenTwelveFiveExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_0
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_1
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_2
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_3
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_4
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_5
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_6
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_7
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_8
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_9
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_10
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_11
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_12
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.saved_edges_13
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.five_zero_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.five_zero_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.five_five_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.four_zero_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.four_zero_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.eight_zero_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.eight_zero_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.five_five_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.twelve_one_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.twelve_one_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.eighteen_eight_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.eighteen_eight_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.thirteen_one_left
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.thirteen_one_right
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.closing_thirteen_eighteen_twelve_five_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion.closing_thirteen_eighteen_twelve_five_four_eight_actual_impossible
