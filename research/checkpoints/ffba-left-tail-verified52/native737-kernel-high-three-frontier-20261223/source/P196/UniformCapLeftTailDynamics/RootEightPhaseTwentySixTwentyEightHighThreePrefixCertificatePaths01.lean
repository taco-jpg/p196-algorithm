import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateAllowed01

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

theorem hi3_path_1 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,11,0,11,11,1,4]) (hi3_excluded_0 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,11,0,11,11,1]) hi3_step_386 hChildren

#print axioms hi3_path_1

theorem hi3_path_4 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,0,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,11,0,11,11,1,9]) (hi3_excluded_1 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,11,0,11,11,1,9]) (hi3_excluded_1 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,11,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,0,11,11,1]) hi3_step_387 hChildren

#print axioms hi3_path_4

theorem hi3_path_5 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,11,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,11]) (1,0,0) := by
    exact hi3_path_1
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,11]) (1,0,1) := by
    exact hi3_path_4
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,11,0,11,11]) hi3_step_385 hChildren

#print axioms hi3_path_5

theorem hi3_path_6 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,0,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) (11,0,0) := by
    exact hi3_path_5
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) (11,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
        (hi3_outer_pred 0 [1,1,11,0,11,11]) (hi3_empty_816 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,11,0,11]) hi3_step_384 hChildren

#print axioms hi3_path_6

theorem hi3_path_9 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,11,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 0 [1,1,11,0,11,15,11,4]) (hi3_excluded_2 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,11,0,11,15,11,9]) (hi3_excluded_4 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,11,0,11,15,11]) hi3_step_393 hChildren

#print axioms hi3_path_9

theorem hi3_path_12 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,0,11,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,0,11,15,11,8]) (hi3_excluded_3 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,0,11,15,11,8]) (hi3_excluded_3 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,0,11,15,11]) hi3_step_394 hChildren

#print axioms hi3_path_12

theorem hi3_path_13 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,11,0,11,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) (11,0,0) := by
    exact hi3_path_9
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) (11,0,1) := by
    exact hi3_path_12
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,11,0,11,15]) hi3_step_392 hChildren

#print axioms hi3_path_13

theorem hi3_path_16 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,0,11,15,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,0,11,15,15,18]) (hi3_excluded_5 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,0,11,15,15,18]) (hi3_excluded_5 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,0,11,15,15]) hi3_step_397 hChildren

#print axioms hi3_path_16

theorem hi3_path_17 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,0,11,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 0 [1,1,11,0,11,15,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) (15,1,1) := by
    exact hi3_path_16
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,11,0,11,15]) hi3_step_395 hChildren

#print axioms hi3_path_17

theorem hi3_path_18 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,0,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) (15,1,0) := by
    exact hi3_path_13
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) (15,1,1) := by
    exact hi3_path_17
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,11,0,11]) hi3_step_391 hChildren

#print axioms hi3_path_18

theorem hi3_path_19 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 0 2
      (hi3_outer_pred 0 [1,1,11,0]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) (11,1,0) := by
    exact hi3_path_6
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) (11,1,1) := by
    exact hi3_path_18
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,0]) hi3_step_383 hChildren

#print axioms hi3_path_19

theorem hi3_path_22 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,0,16,1,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,11,0,16,1,1,9]) (hi3_excluded_7 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 0 [1,1,11,0,16,1,1,14]) (hi3_excluded_6 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,11,0,16,1,1]) hi3_step_400 hChildren

#print axioms hi3_path_22

theorem hi3_path_23 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,0,16,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) (1,1,0) := by
    exact hi3_path_22
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 0 [1,1,11,0,16,1,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,1]) hi3_step_380 hChildren

#print axioms hi3_path_23

theorem hi3_path_26 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,0,16,1,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,1,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,11,0,16,1,6,9]) (hi3_excluded_8 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,1,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,11,0,16,1,6,9]) (hi3_excluded_8 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,0,16,1,6]) hi3_step_404 hChildren

#print axioms hi3_path_26

theorem hi3_path_27 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,0,16,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 0 [1,1,11,0,16,1,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) (6,0,1) := by
    exact hi3_path_26
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,0,16,1]) hi3_step_402 hChildren

#print axioms hi3_path_27

theorem hi3_path_28 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,0,16]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) (1,0,0) := by
    exact hi3_path_23
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) (1,0,1) := by
    exact hi3_path_27
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,11,0,16]) hi3_step_399 hChildren

#print axioms hi3_path_28

theorem hi3_path_30 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,0,16,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,11,0,16,5,11,14]) (hi3_excluded_9 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,11,0,16,5,11]) hi3_step_407 hChildren

#print axioms hi3_path_30

theorem hi3_path_33 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,0,16,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,0,16,5,11,18]) (hi3_excluded_10 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,0,16,5,11,18]) (hi3_excluded_10 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,0,16,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,5,11]) hi3_step_408 hChildren

#print axioms hi3_path_33

theorem hi3_path_34 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,1,11,0,16,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) (11,1,0) := by
    exact hi3_path_30
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) (11,1,1) := by
    exact hi3_path_33
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,5]) hi3_step_406 hChildren

#print axioms hi3_path_34

theorem hi3_path_37 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,0,16,5,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16,5,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,0,16,5,16,8]) (hi3_excluded_11 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16,5,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,0,16,5,16,8]) (hi3_excluded_11 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,0,16,5,16]) hi3_step_411 hChildren

#print axioms hi3_path_37

theorem hi3_path_38 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,0,16,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 0 [1,1,11,0,16,5,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) (16,0,1) := by
    exact hi3_path_37
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,0,16,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,0,16,5]) hi3_step_409 hChildren

#print axioms hi3_path_38

theorem hi3_path_39 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,0,16]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) (5,1,0) := by
    exact hi3_path_34
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) (5,1,1) := by
    exact hi3_path_38
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,11,0,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,1,11,0,16]) hi3_step_405 hChildren

#print axioms hi3_path_39

theorem hi3_path_40 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 1 3
      (hi3_outer_pred 0 [1,1,11,0]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) (16,0,0) := by
    exact hi3_path_28
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) (16,0,1) := by
    exact hi3_path_39
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,0]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,0]) hi3_step_398 hChildren

#print axioms hi3_path_40

theorem hi3_path_41 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 0 0 2
      (hi3_outer_pred 0 [1,1,11]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) (0,1,0) := by
    exact hi3_path_19
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) (0,1,1) := by
    exact hi3_path_40
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 0 0 2
    [(0,1,0),(0,1,1)] (hi3_outer_pred 0 [1,1,11]) hi3_step_382 hChildren

#print axioms hi3_path_41

theorem hi3_path_44 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,5,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 0 [1,1,11,5,1,11,11,4]) (hi3_excluded_12 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,11,5,1,11,11,9]) (hi3_excluded_14 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,11,5,1,11,11]) hi3_step_393 hChildren

#print axioms hi3_path_44

theorem hi3_path_47 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,5,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,5,1,11,11,8]) (hi3_excluded_13 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,5,1,11,11,8]) (hi3_excluded_13 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,5,1,11,11]) hi3_step_394 hChildren

#print axioms hi3_path_47

theorem hi3_path_48 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) (11,0,0) := by
    exact hi3_path_44
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) (11,0,1) := by
    exact hi3_path_47
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,11,5,1,11]) hi3_step_384 hChildren

#print axioms hi3_path_48

theorem hi3_path_51 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,11,5,1,11,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,11,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,5,1,11,15,18]) (hi3_excluded_15 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,11,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,5,1,11,15,18]) (hi3_excluded_15 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,5,1,11,15]) hi3_step_397 hChildren

#print axioms hi3_path_51

theorem hi3_path_52 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 0 [1,1,11,5,1,11,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) (15,1,1) := by
    exact hi3_path_51
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,11,5,1,11]) hi3_step_391 hChildren

#print axioms hi3_path_52

theorem hi3_path_53 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) (11,1,0) := by
    exact hi3_path_48
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) (11,1,1) := by
    exact hi3_path_52
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,5,1]) hi3_step_414 hChildren

#print axioms hi3_path_53

theorem hi3_path_55 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,11,5,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,11,5,1,16,1,4]) (hi3_excluded_16 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,11,5,1,16,1]) hi3_step_386 hChildren

#print axioms hi3_path_55

theorem hi3_path_58 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,11,5,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,11,5,1,16,1,9]) (hi3_excluded_17 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,11,5,1,16,1,9]) (hi3_excluded_17 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,5,1,16,1]) hi3_step_387 hChildren

#print axioms hi3_path_58

theorem hi3_path_59 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,1,16]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,16]) (1,0,0) := by
    exact hi3_path_55
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,16]) (1,0,1) := by
    exact hi3_path_58
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,11,5,1,16]) hi3_step_399 hChildren

#print axioms hi3_path_59

theorem hi3_path_60 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) (16,0,0) := by
    exact hi3_path_59
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) (16,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
        (hi3_outer_pred 0 [1,1,11,5,1,16]) (hi3_empty_821 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,5,1]) hi3_step_415 hChildren

#print axioms hi3_path_60

theorem hi3_path_61 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 0 1
      (hi3_outer_pred 0 [1,1,11,5]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) (1,1,0) := by
    exact hi3_path_53
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) (1,1,1) := by
    exact hi3_path_60
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 0 1
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,5]) hi3_step_413 hChildren

#print axioms hi3_path_61

theorem hi3_path_63 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,11,5,6,1,11,14]) (hi3_excluded_18 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,11,5,6,1,11]) hi3_step_407 hChildren

#print axioms hi3_path_63

theorem hi3_path_66 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,5,6,1,11,18]) (hi3_excluded_19 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,5,6,1,11,18]) (hi3_excluded_19 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,11,5,6,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,1,11]) hi3_step_408 hChildren

#print axioms hi3_path_66

theorem hi3_path_67 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) (11,1,0) := by
    exact hi3_path_63
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) (11,1,1) := by
    exact hi3_path_66
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,1]) hi3_step_414 hChildren

#print axioms hi3_path_67

theorem hi3_path_70 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6,1,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,6,1,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,11,5,6,1,16,8]) hi3_allowed_20
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,6,1,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,11,5,6,1,16,8]) hi3_allowed_20
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,6,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,6,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,11,5,6,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,1,16]) hi3_step_411 hChildren

#print axioms hi3_path_70

theorem hi3_path_71 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,11,5,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 0 [1,1,11,5,6,1,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) (16,0,1) := by
    exact hi3_path_70
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,11,5,6,1]) hi3_step_415 hChildren

#print axioms hi3_path_71

theorem hi3_path_72 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) (1,1,0) := by
    exact hi3_path_67
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) (1,1,1) := by
    exact hi3_path_71
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,5,6]) hi3_step_417 hChildren

#print axioms hi3_path_72

theorem hi3_path_75 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,11,5,6,6,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,6,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,11,5,6,6,1,9]) (hi3_excluded_21 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,6,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 0 [1,1,11,5,6,6,1,14]) (hi3_excluded_20 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,11,5,6,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,11,5,6,6,1]) hi3_step_400 hChildren

#print axioms hi3_path_75

theorem hi3_path_76 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,11,5,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) (1,1,0) := by
    exact hi3_path_75
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 0 [1,1,11,5,6,6,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,11,5,6,6]) hi3_step_417 hChildren

#print axioms hi3_path_76

theorem hi3_path_79 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6,6,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,11,5,6,6,6,9]) hi3_allowed_23
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,11,5,6,6,6,9]) hi3_allowed_23
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,11,5,6,6,6]) hi3_step_404 hChildren

#print axioms hi3_path_79

theorem hi3_path_80 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 0 [1,1,11,5,6,6,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) (6,0,1) := by
    exact hi3_path_79
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,5,6,6]) hi3_step_418 hChildren

#print axioms hi3_path_80

theorem hi3_path_81 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,11,5,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) (6,0,0) := by
    exact hi3_path_76
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) (6,0,1) := by
    exact hi3_path_80
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,5,6]) hi3_step_418 hChildren

#print axioms hi3_path_81

theorem hi3_path_82 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 0 [1,1,11,5]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) (6,0,0) := by
    exact hi3_path_72
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) (6,0,1) := by
    exact hi3_path_81
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 1 (hi3_outer_pred 0 [1,1,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 1 2
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,11,5]) hi3_step_416 hChildren

#print axioms hi3_path_82

theorem hi3_path_83 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 0 1 3
      (hi3_outer_pred 0 [1,1,11]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) (5,0,0) := by
    exact hi3_path_61
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) (5,0,1) := by
    exact hi3_path_82
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 0 1 3
    [(5,0,0),(5,0,1)] (hi3_outer_pred 0 [1,1,11]) hi3_step_412 hChildren

#print axioms hi3_path_83

theorem hi3_path_84 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1]) := by
  have hChild0 : PrefixTransitionCover [4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1]) (11,0,0) := by
    exact hi3_path_41
  have hChild1 : PrefixTransitionCover [4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1]) (11,0,1) := by
    exact hi3_path_83
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1]) hi3_step_381 hChildren

#print axioms hi3_path_84

theorem hi3_path_87 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,10,11,1,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,15,10,11,1,1,9]) (hi3_excluded_23 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 0 [1,1,15,10,11,1,1,14]) (hi3_excluded_22 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,15,10,11,1,1]) hi3_step_400 hChildren

#print axioms hi3_path_87

theorem hi3_path_88 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,11,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) (1,1,0) := by
    exact hi3_path_87
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 0 [1,1,15,10,11,1,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,1]) hi3_step_380 hChildren

#print axioms hi3_path_88

theorem hi3_path_91 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,10,11,1,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,1,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,15,10,11,1,6,9]) (hi3_excluded_24 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,1,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,15,10,11,1,6,9]) (hi3_excluded_24 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,10,11,1,6]) hi3_step_404 hChildren

#print axioms hi3_path_91

theorem hi3_path_92 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,11,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 0 [1,1,15,10,11,1,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) (6,0,1) := by
    exact hi3_path_91
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,15,10,11,1]) hi3_step_402 hChildren

#print axioms hi3_path_92

theorem hi3_path_93 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) (1,0,0) := by
    exact hi3_path_88
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) (1,0,1) := by
    exact hi3_path_92
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,10,11]) hi3_step_385 hChildren

#print axioms hi3_path_93

theorem hi3_path_95 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,10,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,15,10,11,5,11,14]) (hi3_excluded_25 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,15,10,11,5,11]) hi3_step_407 hChildren

#print axioms hi3_path_95

theorem hi3_path_98 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,10,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,10,11,5,11,18]) (hi3_excluded_26 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,10,11,5,11,18]) (hi3_excluded_26 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,5,11]) hi3_step_408 hChildren

#print axioms hi3_path_98

theorem hi3_path_99 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,10,11,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) (11,1,0) := by
    exact hi3_path_95
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) (11,1,1) := by
    exact hi3_path_98
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,5]) hi3_step_406 hChildren

#print axioms hi3_path_99

theorem hi3_path_102 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,10,11,5,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,11,5,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,10,11,5,16,8]) hi3_allowed_29
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,11,5,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,10,11,5,16,8]) hi3_allowed_29
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,11,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,11,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,11,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,10,11,5,16]) hi3_step_411 hChildren

#print axioms hi3_path_102

theorem hi3_path_103 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,11,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 0 [1,1,15,10,11,5,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) (16,0,1) := by
    exact hi3_path_102
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,10,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,15,10,11,5]) hi3_step_409 hChildren

#print axioms hi3_path_103

theorem hi3_path_104 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) (5,1,0) := by
    exact hi3_path_99
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) (5,1,1) := by
    exact hi3_path_103
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,1,15,10,11]) hi3_step_390 hChildren

#print axioms hi3_path_104

theorem hi3_path_105 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 0 [1,1,15,10]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10]) (11,0,0) := by
    exact hi3_path_93
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10]) (11,0,1) := by
    exact hi3_path_104
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,10]) hi3_step_421 hChildren

#print axioms hi3_path_105

theorem hi3_path_107 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,15,10,15,11,1,4]) (hi3_excluded_27 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,15,10,15,11,1]) hi3_step_386 hChildren

#print axioms hi3_path_107

theorem hi3_path_110 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,15,10,15,11,1,9]) (hi3_excluded_28 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,15,10,15,11,1,9]) (hi3_excluded_28 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,10,15,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,10,15,11,1]) hi3_step_387 hChildren

#print axioms hi3_path_110

theorem hi3_path_111 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,15,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,11]) (1,0,0) := by
    exact hi3_path_107
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,11]) (1,0,1) := by
    exact hi3_path_110
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,10,15,11]) hi3_step_385 hChildren

#print axioms hi3_path_111

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
