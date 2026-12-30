import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths06

/-! Source-only partition of the existing d2dd6619 certificate.
Only declaration placement and required helper visibility change.
All original proof bodies, finite facts, and resource limits are literal. -/
/-! Native736 preventive proof-body adaptation: fixed typed child proofs,
explicit equality transport and complete cover applications replace dependent
rfl substitutions. No failure is claimed for these unattempted declarations.
All theorem statements, definitions, finite facts, imports, audits and limits remain literal. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighThreePrefixRows

theorem hi3_path_667 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,1,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,1,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,5,5,16,1,6,9]) (hi3_excluded_166 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,1,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,5,5,16,1,6,9]) (hi3_excluded_166 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,1,6]) hi3_step_404 hChildren

#print axioms hi3_path_667

theorem hi3_path_668 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,16,5,5,16,1,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1]) (6,0,1) := by
    exact hi3_path_667
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,1]) hi3_step_402 hChildren

#print axioms hi3_path_668

theorem hi3_path_669 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,5,16]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) (1,0,0) := by
    exact hi3_path_664
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) (1,0,1) := by
    exact hi3_path_668
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5,5,16]) hi3_step_399 hChildren

#print axioms hi3_path_669

theorem hi3_path_671 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,5,16,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,5,5,16,5,11,14]) (hi3_excluded_167 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,5,5,16,5,11]) hi3_step_407 hChildren

#print axioms hi3_path_671

theorem hi3_path_674 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,5,16,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,5,16,5,11,18]) (hi3_excluded_168 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,5,16,5,11,18]) (hi3_excluded_168 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,16,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5,11]) hi3_step_408 hChildren

#print axioms hi3_path_674

theorem hi3_path_675 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,5,5,16,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) (11,1,0) := by
    exact hi3_path_671
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) (11,1,1) := by
    exact hi3_path_674
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5]) hi3_step_406 hChildren

#print axioms hi3_path_675

theorem hi3_path_678 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,5,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16,5,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,5,16,5,16,8]) (hi3_excluded_169 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16,5,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,5,16,5,16,8]) (hi3_excluded_169 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5,16]) hi3_step_411 hChildren

#print axioms hi3_path_678

theorem hi3_path_679 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,16,5,5,16,5,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) (16,0,1) := by
    exact hi3_path_678
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5,16,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,5]) hi3_step_409 hChildren

#print axioms hi3_path_679

theorem hi3_path_680 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) (5,1,0) := by
    exact hi3_path_675
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) (5,1,1) := by
    exact hi3_path_679
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,5,5,16]) hi3_step_405 hChildren

#print axioms hi3_path_680

theorem hi3_path_681 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 1 [5,16,5,5]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5]) (16,0,0) := by
    exact hi3_path_669
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5]) (16,0,1) := by
    exact hi3_path_680
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 1 2
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,5]) hi3_step_432 hChildren

#print axioms hi3_path_681

theorem hi3_path_682 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 1 [5,16,5]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5]) (5,1,0) := by
    exact hi3_path_660
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5]) (5,1,1) := by
    exact hi3_path_681
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,5]) hi3_step_452 hChildren

#print axioms hi3_path_682

theorem hi3_path_683 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16]) := by
  have hChild0 : PrefixTransitionCover [4,5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16]) (5,0,0) := by
    exact hi3_path_640
  have hChild1 : PrefixTransitionCover [4,5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16]) (5,0,1) := by
    exact hi3_path_682
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [4,5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 1 0 1 3
    [(5,0,0),(5,0,1)] (hi3_outer_pred 1 [5,16]) hi3_step_450 hChildren

#print axioms hi3_path_683

theorem hi3_path_684 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5]) := by
  have hChild0 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5]) (16,0,0) := by
    exact hi3_path_598
  have hChild1 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5]) (16,0,1) := by
    exact hi3_path_683
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [5,4,5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,4,5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,4,5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5]) hi3_step_409 hChildren

#print axioms hi3_path_684

theorem hi3_path_685 :
    PrefixPortCover [10,6,5,4,5,6,6,12] [] 1 0 0 1 8
      (hi3_outer_pred 1 []) := by
  have hChild0 : PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 []) (5,1,0) := by
    exact hi3_path_513
  have hChild1 : PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 []) (5,1,1) := by
    exact hi3_path_684
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 []) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 []) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 []) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 [6,5,4,5,6,6,12] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 []) hi3_step_440 hChildren

#print axioms hi3_path_685

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
