import P196.UniformCapLeftTailDynamics.RootEightClosingTerminalFilteredCoverage

/-! Empty closing coverage from seven saved one-cell equations.
The remaining target suffix is arbitrary; both saved queries26/27 follow.
No inverse or complete terminal checker is reduced by these proofs.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor
open ClosingTailFiniteCover ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedTwelveEighteenSevenExclusion

theorem saved_edges_0 :
    prefixPortTransitions 18 [] 0 0 0 0 8=[] := by
  decide +kernel

theorem saved_edges_1 :
    prefixPortTransitions 7 [] 0 0 1 1 0=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem saved_edges_2 :
    prefixPortTransitions 18 [] 0 0 0 1 9=[(4,1,1)] := by
  decide +kernel

theorem saved_edges_3 :
    prefixPortTransitions 12 [] 0 1 0 0 3=[(4,0,0),(4,0,1)] := by
  decide +kernel

theorem saved_edges_4 :
    prefixPortTransitions 18 [] 0 1 1 0 7=[] := by
  decide +kernel

theorem saved_edges_5 :
    prefixPortTransitions 18 [] 0 1 1 1 8=[] := by
  decide +kernel

theorem saved_edges_6 :
    prefixPortTransitions 12 [] 0 1 0 1 4=[(8,1,0),(8,1,1)] := by
  decide +kernel

theorem empty_node_0 (tail : List Nat) :
    FilteredNodeCoverage (18::7::tail) [] 0 0 0 0 8 3 [] := by
  exact filtered_node_cons 18 (7::tail) [] 0 0 0 0 8 3 [] (fun _ => []) saved_edges_0
    (by intro edge hEdge; cases hEdge)

theorem empty_node_1 (tail : List Nat) :
    FilteredNodeCoverage (7::tail) [] 0 0 1 1 0 1 [] := by
  exact filtered_node_cons 7 tail [] 0 0 1 1 0 1 [(18,1,0),(18,1,1)] (fun _ => []) saved_edges_1
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 1 tail [] 1 1 1 0 7 []
        exact filtered_prepend_outside 18 1 tail [] 1 1 1 0 7 (by decide)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 18 1 tail [] 1 1 1 1 8 []
        exact filtered_prepend_outside 18 1 tail [] 1 1 1 1 8 (by decide)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem empty_node_2 (tail : List Nat) :
    FilteredNodeCoverage (18::7::tail) [] 0 0 0 1 9 3 [] := by
  exact filtered_node_cons 18 (7::tail) [] 0 0 0 1 9 3 [(4,1,1)] (fun _ => []) saved_edges_2
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 3 (7::tail) [] 0 0 1 1 0 []
        exact filtered_prepend_normal 4 3 (7::tail) [] 0 0 1 1 0 [] (by decide) (empty_node_1 tail)),(by intro edge hEdge; cases hEdge)⟩)

theorem empty_node_3 (tail : List Nat) :
    FilteredNodeCoverage (12::18::7::tail) [] 0 1 0 0 3 1 [] := by
  exact filtered_node_cons 12 (18::7::tail) [] 0 1 0 0 3 1 [(4,0,0),(4,0,1)] (fun _ => []) saved_edges_3
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 1 (18::7::tail) [] 0 0 0 0 8 []
        exact filtered_prepend_normal 4 1 (18::7::tail) [] 0 0 0 0 8 [] (by decide) (empty_node_0 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 4 1 (18::7::tail) [] 0 0 0 1 9 []
        exact filtered_prepend_normal 4 1 (18::7::tail) [] 0 0 0 1 9 [] (by decide) (empty_node_2 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem empty_node_4 (tail : List Nat) :
    FilteredNodeCoverage (18::7::tail) [] 0 1 1 0 7 7 [] := by
  exact filtered_node_cons 18 (7::tail) [] 0 1 1 0 7 7 [] (fun _ => []) saved_edges_4
    (by intro edge hEdge; cases hEdge)

theorem empty_node_5 (tail : List Nat) :
    FilteredNodeCoverage (18::7::tail) [] 0 1 1 1 8 7 [] := by
  exact filtered_node_cons 18 (7::tail) [] 0 1 1 1 8 7 [] (fun _ => []) saved_edges_5
    (by intro edge hEdge; cases hEdge)

theorem empty_node_6 (tail : List Nat) :
    FilteredNodeCoverage (12::18::7::tail) [] 0 1 0 1 4 1 [] := by
  exact filtered_node_cons 12 (18::7::tail) [] 0 1 0 1 4 1 [(8,1,0),(8,1,1)] (fun _ => []) saved_edges_6
    (List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 (18::7::tail) [] 0 1 1 0 7 []
        exact filtered_prepend_normal 8 1 (18::7::tail) [] 0 1 1 0 7 [] (by decide) (empty_node_4 tail)),(List.forall_mem_cons.mpr ⟨(by
        change FilteredPrependCoverage 8 1 (18::7::tail) [] 0 1 1 1 8 []
        exact filtered_prepend_normal 8 1 (18::7::tail) [] 0 1 1 1 8 [] (by decide) (empty_node_5 tail)),(by intro edge hEdge; cases hEdge)⟩)⟩)

theorem closing_twelve_eighteen_seven_terminal_cover (tail : List Nat) :
    ClosingTerminalCover (12::18::7::tail) [] [] := by
  exact closing_terminal_cover_of_filtered_roots (12::18::7::tail) [] [] []
    (empty_node_3 tail) (empty_node_6 tail)

theorem closing_twelve_eighteen_seven_actual_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (tail : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hLength : (12::18::7::tail).length=10)
    (hTake : (Q 1).take 10=(12::18::7::tail)) :
    False := by
  apply closing_tail_rejected_by_terminal_finite_check Q B (12::18::7::tail) n
    [] [] hWhole hLength hTake
  · change ClosingTerminalCover (12::18::7::tail.take 6) [] []
    exact closing_twelve_eighteen_seven_terminal_cover (tail.take 6)
  · exact closing_twelve_eighteen_seven_terminal_cover tail
  · unfold ClosingFinitePossible
    cases decide ((ClosingActualOneRow Q).2.1=0 ∧
      (ClosingActualOneRow Q).2.2=0) <;> rfl

theorem closing_saved_query26_actual_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=[12,18,7,14,10,9,9,5,1,0]) :
    False := by
  exact closing_twelve_eighteen_seven_actual_impossible Q B n [14,10,9,9,5,1,0]
    hWhole (by decide) hTake

theorem closing_saved_query27_actual_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=[12,18,7,9,10,14,9,5,1,0]) :
    False := by
  exact closing_twelve_eighteen_seven_actual_impossible Q B n [9,10,14,9,5,1,0]
    hWhole (by decide) hTake

end ClosingSavedTwelveEighteenSevenExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.saved_edges_0
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.saved_edges_1
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.saved_edges_2
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.saved_edges_3
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.saved_edges_4
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.saved_edges_5
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.saved_edges_6
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.empty_node_0
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.empty_node_1
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.empty_node_2
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.empty_node_3
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.empty_node_4
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.empty_node_5
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.empty_node_6
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.closing_twelve_eighteen_seven_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.closing_twelve_eighteen_seven_actual_impossible
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.closing_saved_query26_actual_impossible
#print axioms UniformCapLeftTailDynamics.ClosingSavedTwelveEighteenSevenExclusion.closing_saved_query27_actual_impossible
