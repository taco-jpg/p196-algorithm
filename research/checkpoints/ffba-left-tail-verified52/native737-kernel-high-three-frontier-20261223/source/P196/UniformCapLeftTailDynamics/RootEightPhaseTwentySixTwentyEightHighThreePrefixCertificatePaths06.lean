import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths05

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

theorem hi3_path_554 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 1 3
      (hi3_outer_pred 1 [5,16,0,11]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11]) (5,1,0) := by
    exact hi3_path_546
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11]) (5,1,1) := by
    exact hi3_path_553
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,0,11]) hi3_step_436 hChildren

#print axioms hi3_path_554

theorem hi3_path_555 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 1 0 2
      (hi3_outer_pred 1 [5,16,0]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) (11,0,0) := by
    exact hi3_path_534
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) (11,0,1) := by
    exact hi3_path_554
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0]) hi3_step_448 hChildren

#print axioms hi3_path_555

theorem hi3_path_558 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,15,11,1,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,0,15,11,1,1,9]) (hi3_excluded_135 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,16,0,15,11,1,1,14]) (hi3_excluded_134 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,0,15,11,1,1]) hi3_step_400 hChildren

#print axioms hi3_path_558

theorem hi3_path_559 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) (1,1,0) := by
    exact hi3_path_558
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,16,0,15,11,1,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,1]) hi3_step_380 hChildren

#print axioms hi3_path_559

theorem hi3_path_562 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,15,11,1,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,1,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,0,15,11,1,6,9]) (hi3_excluded_136 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,1,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,0,15,11,1,6,9]) (hi3_excluded_136 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,15,11,1,6]) hi3_step_404 hChildren

#print axioms hi3_path_562

theorem hi3_path_563 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,16,0,15,11,1,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) (6,0,1) := by
    exact hi3_path_562
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,15,11,1]) hi3_step_402 hChildren

#print axioms hi3_path_563

theorem hi3_path_564 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) (1,0,0) := by
    exact hi3_path_559
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) (1,0,1) := by
    exact hi3_path_563
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,15,11]) hi3_step_385 hChildren

#print axioms hi3_path_564

theorem hi3_path_566 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,15,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,0,15,11,5,11,14]) (hi3_excluded_137 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,0,15,11,5,11]) hi3_step_407 hChildren

#print axioms hi3_path_566

theorem hi3_path_569 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,15,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,15,11,5,11,18]) (hi3_excluded_138 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,15,11,5,11,18]) (hi3_excluded_138 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,5,11]) hi3_step_408 hChildren

#print axioms hi3_path_569

theorem hi3_path_570 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,15,11,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) (11,1,0) := by
    exact hi3_path_566
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) (11,1,1) := by
    exact hi3_path_569
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,5]) hi3_step_406 hChildren

#print axioms hi3_path_570

theorem hi3_path_573 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,15,11,5,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,11,5,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,15,11,5,16,8]) (hi3_excluded_139 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,11,5,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,15,11,5,16,8]) (hi3_excluded_139 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,11,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,11,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,11,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,15,11,5,16]) hi3_step_411 hChildren

#print axioms hi3_path_573

theorem hi3_path_574 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,11,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,16,0,15,11,5,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) (16,0,1) := by
    exact hi3_path_573
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,15,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,15,11,5]) hi3_step_409 hChildren

#print axioms hi3_path_574

theorem hi3_path_575 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) (5,1,0) := by
    exact hi3_path_570
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) (5,1,1) := by
    exact hi3_path_574
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,0,15,11]) hi3_step_390 hChildren

#print axioms hi3_path_575

theorem hi3_path_576 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 0 1
      (hi3_outer_pred 1 [5,16,0,15]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) (11,0,0) := by
    exact hi3_path_564
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) (11,0,1) := by
    exact hi3_path_575
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 0 1
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,15]) hi3_step_438 hChildren

#print axioms hi3_path_576

theorem hi3_path_578 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,0,15,15,11,1,4]) (hi3_excluded_140 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,0,15,15,11,1]) hi3_step_386 hChildren

#print axioms hi3_path_578

theorem hi3_path_581 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,0,15,15,11,1,9]) (hi3_excluded_141 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,0,15,15,11,1,9]) (hi3_excluded_141 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,15,15,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,15,15,11,1]) hi3_step_387 hChildren

#print axioms hi3_path_581

theorem hi3_path_582 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,15,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,11]) (1,0,0) := by
    exact hi3_path_578
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,11]) (1,0,1) := by
    exact hi3_path_581
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,15,15,11]) hi3_step_385 hChildren

#print axioms hi3_path_582

theorem hi3_path_583 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,15,15]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) (11,0,0) := by
    exact hi3_path_582
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) (11,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
        (hi3_outer_pred 1 [5,16,0,15,15,11]) (hi3_empty_816 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,15,15]) hi3_step_392 hChildren

#print axioms hi3_path_583

theorem hi3_path_586 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,15,15,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,16,0,15,15,15,11,4]) (hi3_excluded_142 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,0,15,15,15,11,9]) (hi3_excluded_144 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,0,15,15,15,11]) hi3_step_393 hChildren

#print axioms hi3_path_586

theorem hi3_path_589 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,15,15,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,15,15,15,11,8]) (hi3_excluded_143 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,15,15,15,11,8]) (hi3_excluded_143 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,15,15,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,15,15,15,11]) hi3_step_394 hChildren

#print axioms hi3_path_589

theorem hi3_path_590 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,15,15,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) (11,0,0) := by
    exact hi3_path_586
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) (11,0,1) := by
    exact hi3_path_589
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,15,15,15]) hi3_step_392 hChildren

#print axioms hi3_path_590

theorem hi3_path_593 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,15,15,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,15,15,15,15,18]) (hi3_excluded_145 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,15,15,15,15,18]) (hi3_excluded_145 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,15,15,15,15]) hi3_step_397 hChildren

#print axioms hi3_path_593

theorem hi3_path_594 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,15,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,16,0,15,15,15,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) (15,1,1) := by
    exact hi3_path_593
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,15,15,15]) hi3_step_395 hChildren

#print axioms hi3_path_594

theorem hi3_path_595 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,15,15]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) (15,1,0) := by
    exact hi3_path_590
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) (15,1,1) := by
    exact hi3_path_594
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,15,15]) hi3_step_395 hChildren

#print axioms hi3_path_595

theorem hi3_path_596 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 1 2
      (hi3_outer_pred 1 [5,16,0,15]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) (15,1,0) := by
    exact hi3_path_583
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) (15,1,1) := by
    exact hi3_path_595
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16,0,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,15]) hi3_step_439 hChildren

#print axioms hi3_path_596

theorem hi3_path_597 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 1 1 3
      (hi3_outer_pred 1 [5,16,0]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) (15,1,0) := by
    exact hi3_path_576
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) (15,1,1) := by
    exact hi3_path_596
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0]) hi3_step_449 hChildren

#print axioms hi3_path_597

theorem hi3_path_598 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16]) := by
  have hChild0 : PrefixTransitionCover [4,5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16]) (0,1,0) := by
    exact hi3_path_555
  have hChild1 : PrefixTransitionCover [4,5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,16]) (0,1,1) := by
    exact hi3_path_597
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,1,0),(0,1,1)] →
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
  exact prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 1 0 0 2
    [(0,1,0),(0,1,1)] (hi3_outer_pred 1 [5,16]) hi3_step_447 hChildren

#print axioms hi3_path_598

theorem hi3_path_601 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,1,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,16,5,1,1,11,11,4]) (hi3_excluded_146 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,5,1,1,11,11,9]) (hi3_excluded_148 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,5,1,1,11,11]) hi3_step_393 hChildren

#print axioms hi3_path_601

theorem hi3_path_604 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,1,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,1,1,11,11,8]) (hi3_excluded_147 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,1,1,11,11,8]) (hi3_excluded_147 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,1,1,11,11]) hi3_step_394 hChildren

#print axioms hi3_path_604

theorem hi3_path_605 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) (11,0,0) := by
    exact hi3_path_601
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) (11,0,1) := by
    exact hi3_path_604
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,5,1,1,11]) hi3_step_384 hChildren

#print axioms hi3_path_605

theorem hi3_path_608 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,1,1,11,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,11,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,1,1,11,15,18]) (hi3_excluded_149 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,11,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,1,1,11,15,18]) (hi3_excluded_149 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,1,1,11,15]) hi3_step_397 hChildren

#print axioms hi3_path_608

theorem hi3_path_609 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,16,5,1,1,11,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) (15,1,1) := by
    exact hi3_path_608
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,5,1,1,11]) hi3_step_391 hChildren

#print axioms hi3_path_609

theorem hi3_path_610 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) (11,1,0) := by
    exact hi3_path_605
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) (11,1,1) := by
    exact hi3_path_609
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,1,1]) hi3_step_414 hChildren

#print axioms hi3_path_610

theorem hi3_path_612 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,1,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,5,1,1,16,1,4]) (hi3_excluded_150 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,5,1,1,16,1]) hi3_step_386 hChildren

#print axioms hi3_path_612

theorem hi3_path_615 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,1,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,5,1,1,16,1,9]) (hi3_excluded_151 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,5,1,1,16,1,9]) (hi3_excluded_151 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,1,1,16,1]) hi3_step_387 hChildren

#print axioms hi3_path_615

theorem hi3_path_616 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,1,16]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,16]) (1,0,0) := by
    exact hi3_path_612
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,16]) (1,0,1) := by
    exact hi3_path_615
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5,1,1,16]) hi3_step_399 hChildren

#print axioms hi3_path_616

theorem hi3_path_617 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) (16,0,0) := by
    exact hi3_path_616
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) (16,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
        (hi3_outer_pred 1 [5,16,5,1,1,16]) (hi3_empty_821 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,1,1]) hi3_step_415 hChildren

#print axioms hi3_path_617

theorem hi3_path_618 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 0 2
      (hi3_outer_pred 1 [5,16,5,1]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) (1,1,0) := by
    exact hi3_path_610
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) (1,1,1) := by
    exact hi3_path_617
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,1]) hi3_step_428 hChildren

#print axioms hi3_path_618

theorem hi3_path_620 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,5,1,6,1,11,14]) (hi3_excluded_152 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,5,1,6,1,11]) hi3_step_407 hChildren

#print axioms hi3_path_620

theorem hi3_path_623 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,1,6,1,11,18]) (hi3_excluded_153 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,1,6,1,11,18]) (hi3_excluded_153 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,1,6,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,1,11]) hi3_step_408 hChildren

#print axioms hi3_path_623

theorem hi3_path_624 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) (11,1,0) := by
    exact hi3_path_620
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) (11,1,1) := by
    exact hi3_path_623
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,1]) hi3_step_414 hChildren

#print axioms hi3_path_624

theorem hi3_path_627 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6,1,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,6,1,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,1,6,1,16,8]) (hi3_excluded_154 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,6,1,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,1,6,1,16,8]) (hi3_excluded_154 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,6,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,6,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,1,6,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,1,16]) hi3_step_411 hChildren

#print axioms hi3_path_627

theorem hi3_path_628 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,1,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,16,5,1,6,1,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) (16,0,1) := by
    exact hi3_path_627
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,1,6,1]) hi3_step_415 hChildren

#print axioms hi3_path_628

theorem hi3_path_629 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) (1,1,0) := by
    exact hi3_path_624
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) (1,1,1) := by
    exact hi3_path_628
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,1,6]) hi3_step_417 hChildren

#print axioms hi3_path_629

theorem hi3_path_632 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,1,6,6,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,6,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,5,1,6,6,1,9]) (hi3_excluded_156 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,6,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,16,5,1,6,6,1,14]) (hi3_excluded_155 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,1,6,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,5,1,6,6,1]) hi3_step_400 hChildren

#print axioms hi3_path_632

theorem hi3_path_633 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,1,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) (1,1,0) := by
    exact hi3_path_632
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,16,5,1,6,6,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,1,6,6]) hi3_step_417 hChildren

#print axioms hi3_path_633

theorem hi3_path_636 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6,6,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,5,1,6,6,6,9]) (hi3_excluded_157 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,5,1,6,6,6,9]) (hi3_excluded_157 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,1,6,6,6]) hi3_step_404 hChildren

#print axioms hi3_path_636

theorem hi3_path_637 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,16,5,1,6,6,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) (6,0,1) := by
    exact hi3_path_636
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,1,6,6]) hi3_step_418 hChildren

#print axioms hi3_path_637

theorem hi3_path_638 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,1,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) (6,0,0) := by
    exact hi3_path_633
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) (6,0,1) := by
    exact hi3_path_637
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,1,6]) hi3_step_418 hChildren

#print axioms hi3_path_638

theorem hi3_path_639 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 1 3
      (hi3_outer_pred 1 [5,16,5,1]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) (6,0,0) := by
    exact hi3_path_629
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) (6,0,1) := by
    exact hi3_path_638
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,16,5,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,1]) hi3_step_429 hChildren

#print axioms hi3_path_639

theorem hi3_path_640 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 0 0 1
      (hi3_outer_pred 1 [5,16,5]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5]) (1,0,0) := by
    exact hi3_path_618
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5]) (1,0,1) := by
    exact hi3_path_639
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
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
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 0 0 1
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5]) hi3_step_451 hChildren

#print axioms hi3_path_640

theorem hi3_path_642 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,5,5,11,11,1,4]) (hi3_excluded_158 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,5,5,11,11,1]) hi3_step_386 hChildren

#print axioms hi3_path_642

theorem hi3_path_645 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,5,5,11,11,1,9]) (hi3_excluded_159 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,5,5,11,11,1,9]) (hi3_excluded_159 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,11,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,5,11,11,1]) hi3_step_387 hChildren

#print axioms hi3_path_645

theorem hi3_path_646 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,11]) (1,0,0) := by
    exact hi3_path_642
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,11]) (1,0,1) := by
    exact hi3_path_645
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5,5,11,11]) hi3_step_385 hChildren

#print axioms hi3_path_646

theorem hi3_path_647 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,5,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) (11,0,0) := by
    exact hi3_path_646
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) (11,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
        (hi3_outer_pred 1 [5,16,5,5,11,11]) (hi3_empty_816 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,5,5,11]) hi3_step_384 hChildren

#print axioms hi3_path_647

theorem hi3_path_650 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,11,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,16,5,5,11,15,11,4]) (hi3_excluded_160 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,5,5,11,15,11,9]) (hi3_excluded_162 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,5,5,11,15,11]) hi3_step_393 hChildren

#print axioms hi3_path_650

theorem hi3_path_653 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,11,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,5,11,15,11,8]) (hi3_excluded_161 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,5,11,15,11,8]) (hi3_excluded_161 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,5,11,15,11]) hi3_step_394 hChildren

#print axioms hi3_path_653

theorem hi3_path_654 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,5,5,11,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) (11,0,0) := by
    exact hi3_path_650
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) (11,0,1) := by
    exact hi3_path_653
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,5,5,11,15]) hi3_step_392 hChildren

#print axioms hi3_path_654

theorem hi3_path_657 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,5,11,15,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,5,5,11,15,15,18]) (hi3_excluded_163 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,5,5,11,15,15,18]) (hi3_excluded_163 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,5,11,15,15]) hi3_step_397 hChildren

#print axioms hi3_path_657

theorem hi3_path_658 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,5,11,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,16,5,5,11,15,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) (15,1,1) := by
    exact hi3_path_657
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,5,5,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,5,5,11,15]) hi3_step_395 hChildren

#print axioms hi3_path_658

theorem hi3_path_659 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,5,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) (15,1,0) := by
    exact hi3_path_654
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) (15,1,1) := by
    exact hi3_path_658
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,16,5,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,5,5,11]) hi3_step_391 hChildren

#print axioms hi3_path_659

theorem hi3_path_660 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 0 1
      (hi3_outer_pred 1 [5,16,5,5]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5]) (11,1,0) := by
    exact hi3_path_647
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,16,5,5]) (11,1,1) := by
    exact hi3_path_659
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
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
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 0 1
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,5]) hi3_step_431 hChildren

#print axioms hi3_path_660

theorem hi3_path_663 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,5,16,1,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,5,5,16,1,1,9]) (hi3_excluded_165 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,16,5,5,16,1,1,14]) (hi3_excluded_164 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,5,5,16,1,1]) hi3_step_400 hChildren

#print axioms hi3_path_663

theorem hi3_path_664 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,5,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1]) (1,1,0) := by
    exact hi3_path_663
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,5,5,16,1]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,16,5,5,16,1,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,1]) hi3_step_380 hChildren

#print axioms hi3_path_664

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
