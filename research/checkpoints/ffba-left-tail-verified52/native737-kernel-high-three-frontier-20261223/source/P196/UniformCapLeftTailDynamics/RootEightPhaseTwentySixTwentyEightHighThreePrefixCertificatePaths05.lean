import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateAllowed01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths04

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

theorem hi3_path_445 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,11,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,11,15,0,11,15,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15]) (15,1,1) := by
    exact hi3_path_444
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15]) hi3_step_395 hChildren

#print axioms hi3_path_445

theorem hi3_path_446 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11]) (15,1,0) := by
    exact hi3_path_441
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11]) (15,1,1) := by
    exact hi3_path_445
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,0,11]) hi3_step_391 hChildren

#print axioms hi3_path_446

theorem hi3_path_447 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 0 2
      (hi3_outer_pred 1 [5,11,15,0]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) (11,1,0) := by
    exact hi3_path_434
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) (11,1,1) := by
    exact hi3_path_446
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,0]) hi3_step_383 hChildren

#print axioms hi3_path_447

theorem hi3_path_450 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,1,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,15,0,16,1,1,9]) (hi3_excluded_106 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,11,15,0,16,1,1,14]) (hi3_excluded_105 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,15,0,16,1,1]) hi3_step_400 hChildren

#print axioms hi3_path_450

theorem hi3_path_451 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) (1,1,0) := by
    exact hi3_path_450
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,11,15,0,16,1,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,1]) hi3_step_380 hChildren

#print axioms hi3_path_451

theorem hi3_path_454 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,1,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,1,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,15,0,16,1,6,9]) (hi3_excluded_107 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,1,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,15,0,16,1,6,9]) (hi3_excluded_107 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,1,6]) hi3_step_404 hChildren

#print axioms hi3_path_454

theorem hi3_path_455 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,11,15,0,16,1,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) (6,0,1) := by
    exact hi3_path_454
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,1]) hi3_step_402 hChildren

#print axioms hi3_path_455

theorem hi3_path_456 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,0,16]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) (1,0,0) := by
    exact hi3_path_451
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) (1,0,1) := by
    exact hi3_path_455
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,0,16]) hi3_step_399 hChildren

#print axioms hi3_path_456

theorem hi3_path_458 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,15,0,16,5,11,14]) (hi3_excluded_108 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,15,0,16,5,11]) hi3_step_407 hChildren

#print axioms hi3_path_458

theorem hi3_path_461 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,0,16,5,11,18]) (hi3_excluded_109 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,0,16,5,11,18]) (hi3_excluded_109 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,16,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5,11]) hi3_step_408 hChildren

#print axioms hi3_path_461

theorem hi3_path_462 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,16,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) (11,1,0) := by
    exact hi3_path_458
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) (11,1,1) := by
    exact hi3_path_461
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5]) hi3_step_406 hChildren

#print axioms hi3_path_462

theorem hi3_path_465 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,5,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16,5,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,0,16,5,16,8]) (hi3_excluded_110 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16,5,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,0,16,5,16,8]) (hi3_excluded_110 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5,16]) hi3_step_411 hChildren

#print axioms hi3_path_465

theorem hi3_path_466 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,11,15,0,16,5,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) (16,0,1) := by
    exact hi3_path_465
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,0,16,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,5]) hi3_step_409 hChildren

#print axioms hi3_path_466

theorem hi3_path_467 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) (5,1,0) := by
    exact hi3_path_462
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) (5,1,1) := by
    exact hi3_path_466
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,15,0,16]) hi3_step_405 hChildren

#print axioms hi3_path_467

theorem hi3_path_468 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 1 3
      (hi3_outer_pred 1 [5,11,15,0]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) (16,0,0) := by
    exact hi3_path_456
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) (16,0,1) := by
    exact hi3_path_467
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,0]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,0]) hi3_step_398 hChildren

#print axioms hi3_path_468

theorem hi3_path_469 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 1 [5,11,15]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) (0,1,0) := by
    exact hi3_path_447
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) (0,1,1) := by
    exact hi3_path_468
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 0 0 1
    [(0,1,0),(0,1,1)] (hi3_outer_pred 1 [5,11,15]) hi3_step_445 hChildren

#print axioms hi3_path_469

theorem hi3_path_472 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,11,15,5,1,11,11,4]) (hi3_excluded_111 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,15,5,1,11,11,9]) (hi3_excluded_113 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,15,5,1,11,11]) hi3_step_393 hChildren

#print axioms hi3_path_472

theorem hi3_path_475 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,5,1,11,11,8]) (hi3_excluded_112 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,5,1,11,11,8]) (hi3_excluded_112 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11,11]) hi3_step_394 hChildren

#print axioms hi3_path_475

theorem hi3_path_476 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) (11,0,0) := by
    exact hi3_path_472
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) (11,0,1) := by
    exact hi3_path_475
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,11]) hi3_step_384 hChildren

#print axioms hi3_path_476

theorem hi3_path_479 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,5,1,11,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,11,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,5,1,11,15,18]) (hi3_excluded_114 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,11,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,5,1,11,15,18]) (hi3_excluded_114 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11,15]) hi3_step_397 hChildren

#print axioms hi3_path_479

theorem hi3_path_480 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,11,15,5,1,11,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) (15,1,1) := by
    exact hi3_path_479
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11]) hi3_step_391 hChildren

#print axioms hi3_path_480

theorem hi3_path_481 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) (11,1,0) := by
    exact hi3_path_476
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) (11,1,1) := by
    exact hi3_path_480
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,5,1]) hi3_step_414 hChildren

#print axioms hi3_path_481

theorem hi3_path_483 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,15,5,1,16,1,4]) (hi3_excluded_115 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,15,5,1,16,1]) hi3_step_386 hChildren

#print axioms hi3_path_483

theorem hi3_path_486 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,15,5,1,16,1,9]) (hi3_excluded_116 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,15,5,1,16,1,9]) (hi3_excluded_116 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,16,1]) hi3_step_387 hChildren

#print axioms hi3_path_486

theorem hi3_path_487 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,1,16]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,16]) (1,0,0) := by
    exact hi3_path_483
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,16]) (1,0,1) := by
    exact hi3_path_486
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,16]) hi3_step_399 hChildren

#print axioms hi3_path_487

theorem hi3_path_488 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) (16,0,0) := by
    exact hi3_path_487
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) (16,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
        (hi3_outer_pred 1 [5,11,15,5,1,16]) (hi3_empty_821 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,5,1]) hi3_step_415 hChildren

#print axioms hi3_path_488

theorem hi3_path_489 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 0 1
      (hi3_outer_pred 1 [5,11,15,5]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) (1,1,0) := by
    exact hi3_path_481
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) (1,1,1) := by
    exact hi3_path_488
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 0 1
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5]) hi3_step_413 hChildren

#print axioms hi3_path_489

theorem hi3_path_491 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,15,5,6,1,11,14]) (hi3_excluded_117 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,15,5,6,1,11]) hi3_step_407 hChildren

#print axioms hi3_path_491

theorem hi3_path_494 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,5,6,1,11,18]) (hi3_excluded_118 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,5,6,1,11,18]) (hi3_excluded_118 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,5,6,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1,11]) hi3_step_408 hChildren

#print axioms hi3_path_494

theorem hi3_path_495 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) (11,1,0) := by
    exact hi3_path_491
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) (11,1,1) := by
    exact hi3_path_494
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1]) hi3_step_414 hChildren

#print axioms hi3_path_495

theorem hi3_path_498 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,1,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,6,1,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,5,6,1,16,8]) (hi3_excluded_119 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,6,1,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,5,6,1,16,8]) (hi3_excluded_119 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,6,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,6,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,5,6,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1,16]) hi3_step_411 hChildren

#print axioms hi3_path_498

theorem hi3_path_499 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,11,15,5,6,1,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) (16,0,1) := by
    exact hi3_path_498
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,1]) hi3_step_415 hChildren

#print axioms hi3_path_499

theorem hi3_path_500 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) (1,1,0) := by
    exact hi3_path_495
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) (1,1,1) := by
    exact hi3_path_499
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5,6]) hi3_step_417 hChildren

#print axioms hi3_path_500

theorem hi3_path_503 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,6,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,6,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,15,5,6,6,1,9]) (hi3_excluded_121 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,6,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,11,15,5,6,6,1,14]) (hi3_excluded_120 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,5,6,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,15,5,6,6,1]) hi3_step_400 hChildren

#print axioms hi3_path_503

theorem hi3_path_504 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) (1,1,0) := by
    exact hi3_path_503
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,11,15,5,6,6,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,6]) hi3_step_417 hChildren

#print axioms hi3_path_504

theorem hi3_path_507 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,6,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,15,5,6,6,6,9]) hi3_allowed_143
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,15,5,6,6,6,9]) hi3_allowed_143
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,6,6]) hi3_step_404 hChildren

#print axioms hi3_path_507

theorem hi3_path_508 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,11,15,5,6,6,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) (6,0,1) := by
    exact hi3_path_507
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,6]) hi3_step_418 hChildren

#print axioms hi3_path_508

theorem hi3_path_509 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) (6,0,0) := by
    exact hi3_path_504
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) (6,0,1) := by
    exact hi3_path_508
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5,6]) hi3_step_418 hChildren

#print axioms hi3_path_509

theorem hi3_path_510 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 1 [5,11,15,5]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) (6,0,0) := by
    exact hi3_path_500
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) (6,0,1) := by
    exact hi3_path_509
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 1 [5,11,15,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 1 2
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5]) hi3_step_416 hChildren

#print axioms hi3_path_510

theorem hi3_path_511 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 1 [5,11,15]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) (5,0,0) := by
    exact hi3_path_489
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) (5,0,1) := by
    exact hi3_path_510
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 0 1 2
    [(5,0,0),(5,0,1)] (hi3_outer_pred 1 [5,11,15]) hi3_step_446 hChildren

#print axioms hi3_path_511

theorem hi3_path_512 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11]) := by
  have hChild0 : PrefixTransitionCover [4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11]) (15,0,0) := by
    exact hi3_path_469
  have hChild1 : PrefixTransitionCover [4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11]) (15,0,1) := by
    exact hi3_path_511
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 0 1 1 4
    [(15,0,0),(15,0,1)] (hi3_outer_pred 1 [5,11]) hi3_step_444 hChildren

#print axioms hi3_path_512

theorem hi3_path_513 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5]) := by
  have hChild0 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5]) (11,1,0) := by
    exact hi3_path_427
  have hChild1 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 1 (hi3_outer_pred 1 [5]) (11,1,1) := by
    exact hi3_path_512
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5]) hi3_step_406 hChildren

#print axioms hi3_path_513

theorem hi3_path_515 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,0,11,1,1,11,14]) (hi3_excluded_122 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,0,11,1,1,11]) hi3_step_407 hChildren

#print axioms hi3_path_515

theorem hi3_path_518 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,11,1,1,11,18]) (hi3_excluded_123 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,11,1,1,11,18]) (hi3_excluded_123 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1,11]) hi3_step_408 hChildren

#print axioms hi3_path_518

theorem hi3_path_519 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) (11,1,0) := by
    exact hi3_path_515
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) (11,1,1) := by
    exact hi3_path_518
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1]) hi3_step_414 hChildren

#print axioms hi3_path_519

theorem hi3_path_522 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,1,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,1,1,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,11,1,1,16,8]) (hi3_excluded_124 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,1,1,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,11,1,1,16,8]) (hi3_excluded_124 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,1,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,1,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,1,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1,16]) hi3_step_411 hChildren

#print axioms hi3_path_522

theorem hi3_path_523 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,16,0,11,1,1,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) (16,0,1) := by
    exact hi3_path_522
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,1]) hi3_step_415 hChildren

#print axioms hi3_path_523

theorem hi3_path_524 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) (1,1,0) := by
    exact hi3_path_519
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) (1,1,1) := by
    exact hi3_path_523
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,11,1]) hi3_step_380 hChildren

#print axioms hi3_path_524

theorem hi3_path_527 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,6,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,6,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,0,11,1,6,1,9]) (hi3_excluded_126 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,6,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,16,0,11,1,6,1,14]) (hi3_excluded_125 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,0,11,1,6,1]) hi3_step_400 hChildren

#print axioms hi3_path_527

theorem hi3_path_528 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,1,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) (1,1,0) := by
    exact hi3_path_527
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,16,0,11,1,6,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,6]) hi3_step_417 hChildren

#print axioms hi3_path_528

theorem hi3_path_531 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,6,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,0,11,1,6,6,9]) (hi3_excluded_127 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,0,11,1,6,6,9]) (hi3_excluded_127 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,6,6]) hi3_step_404 hChildren

#print axioms hi3_path_531

theorem hi3_path_532 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,16,0,11,1,6,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) (6,0,1) := by
    exact hi3_path_531
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,6]) hi3_step_418 hChildren

#print axioms hi3_path_532

theorem hi3_path_533 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) (6,0,0) := by
    exact hi3_path_528
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) (6,0,1) := by
    exact hi3_path_532
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,11,1]) hi3_step_402 hChildren

#print axioms hi3_path_533

theorem hi3_path_534 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 0 2
      (hi3_outer_pred 1 [5,16,0,11]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11]) (1,0,0) := by
    exact hi3_path_524
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11]) (1,0,1) := by
    exact hi3_path_533
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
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
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,11]) hi3_step_435 hChildren

#print axioms hi3_path_534

theorem hi3_path_537 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,16,0,11,5,11,11,4]) (hi3_excluded_128 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,16,0,11,5,11,11,9]) (hi3_excluded_130 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,0,11,5,11,11]) hi3_step_393 hChildren

#print axioms hi3_path_537

theorem hi3_path_540 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,11,5,11,11,8]) (hi3_excluded_129 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,11,5,11,11,8]) (hi3_excluded_129 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11,11]) hi3_step_394 hChildren

#print axioms hi3_path_540

theorem hi3_path_541 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) (11,0,0) := by
    exact hi3_path_537
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) (11,0,1) := by
    exact hi3_path_540
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,11]) hi3_step_384 hChildren

#print axioms hi3_path_541

theorem hi3_path_544 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,11,5,11,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,11,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,16,0,11,5,11,15,18]) (hi3_excluded_131 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,11,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,16,0,11,5,11,15,18]) (hi3_excluded_131 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11,15]) hi3_step_397 hChildren

#print axioms hi3_path_544

theorem hi3_path_545 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,16,0,11,5,11,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) (15,1,1) := by
    exact hi3_path_544
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,16,0,11,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11]) hi3_step_391 hChildren

#print axioms hi3_path_545

theorem hi3_path_546 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,11,5]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) (11,1,0) := by
    exact hi3_path_541
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) (11,1,1) := by
    exact hi3_path_545
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,11,5]) hi3_step_406 hChildren

#print axioms hi3_path_546

theorem hi3_path_548 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,16,0,11,5,16,1,4]) (hi3_excluded_132 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,0,11,5,16,1]) hi3_step_386 hChildren

#print axioms hi3_path_548

theorem hi3_path_551 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,16,0,11,5,16,1,9]) (hi3_excluded_133 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,16,0,11,5,16,1,9]) (hi3_excluded_133 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,16,0,11,5,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,16,1]) hi3_step_387 hChildren

#print axioms hi3_path_551

theorem hi3_path_552 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,5,16]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,16]) (1,0,0) := by
    exact hi3_path_548
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,16]) (1,0,1) := by
    exact hi3_path_551
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,16,0,11,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,16]) hi3_step_399 hChildren

#print axioms hi3_path_552

theorem hi3_path_553 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,11,5]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) (16,0,0) := by
    exact hi3_path_552
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) (16,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
        (hi3_outer_pred 1 [5,16,0,11,5,16]) (hi3_empty_821 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,16,0,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,11,5]) hi3_step_409 hChildren

#print axioms hi3_path_553

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
