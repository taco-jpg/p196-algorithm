import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateAllowed01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths01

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

theorem hi3_path_112 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,10,15]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) (11,0,0) := by
    exact hi3_path_111
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) (11,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
        (hi3_outer_pred 0 [1,1,15,10,15,11]) (hi3_empty_816 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,10,15]) hi3_step_392 hChildren

#print axioms hi3_path_112

theorem hi3_path_115 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,10,15,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 0 [1,1,15,10,15,15,11,4]) (hi3_excluded_29 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,15,10,15,15,11,9]) (hi3_excluded_31 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,15,10,15,15,11]) hi3_step_393 hChildren

#print axioms hi3_path_115

theorem hi3_path_118 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,10,15,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,10,15,15,11,8]) (hi3_excluded_30 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,10,15,15,11,8]) (hi3_excluded_30 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,10,15,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,10,15,15,11]) hi3_step_394 hChildren

#print axioms hi3_path_118

theorem hi3_path_119 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,10,15,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) (11,0,0) := by
    exact hi3_path_115
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) (11,0,1) := by
    exact hi3_path_118
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,10,15,15]) hi3_step_392 hChildren

#print axioms hi3_path_119

theorem hi3_path_122 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,15,15,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,10,15,15,15,18]) (hi3_excluded_32 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,10,15,15,15,18]) (hi3_excluded_32 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,10,15,15,15]) hi3_step_397 hChildren

#print axioms hi3_path_122

theorem hi3_path_123 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,15,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 0 [1,1,15,10,15,15,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) (15,1,1) := by
    exact hi3_path_122
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,10,15,15]) hi3_step_395 hChildren

#print axioms hi3_path_123

theorem hi3_path_124 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,10,15]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) (15,1,0) := by
    exact hi3_path_119
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) (15,1,1) := by
    exact hi3_path_123
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,10,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,10,15]) hi3_step_395 hChildren

#print axioms hi3_path_124

theorem hi3_path_125 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 0 [1,1,15,10]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10]) (15,1,0) := by
    exact hi3_path_112
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 0 [1,1,15,10]) (15,1,1) := by
    exact hi3_path_124
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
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
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,10]) hi3_step_422 hChildren

#print axioms hi3_path_125

theorem hi3_path_126 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 1 0 1
      (hi3_outer_pred 0 [1,1,15]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) (10,1,0) := by
    exact hi3_path_105
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) (10,1,1) := by
    exact hi3_path_125
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 1 0 1
    [(10,1,0),(10,1,1)] (hi3_outer_pred 0 [1,1,15]) hi3_step_420 hChildren

#print axioms hi3_path_126

theorem hi3_path_128 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,15,15,1,1,11,14]) (hi3_excluded_33 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,1,15,15,1,1,11]) hi3_step_407 hChildren

#print axioms hi3_path_128

theorem hi3_path_131 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,15,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,15,1,1,11,18]) (hi3_excluded_34 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,15,1,1,11,18]) (hi3_excluded_34 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,1,11]) hi3_step_408 hChildren

#print axioms hi3_path_131

theorem hi3_path_132 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,1,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) (11,1,0) := by
    exact hi3_path_128
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) (11,1,1) := by
    exact hi3_path_131
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,1]) hi3_step_414 hChildren

#print axioms hi3_path_132

theorem hi3_path_135 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,15,1,1,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,1,1,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,15,1,1,16,8]) hi3_allowed_38
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,1,1,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,15,1,1,16,8]) hi3_allowed_38
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,1,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,1,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,1,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,1,16]) hi3_step_411 hChildren

#print axioms hi3_path_135

theorem hi3_path_136 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,15,1,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 0 [1,1,15,15,1,1,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) (16,0,1) := by
    exact hi3_path_135
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,15,15,1,1]) hi3_step_415 hChildren

#print axioms hi3_path_136

theorem hi3_path_137 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,15,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) (1,1,0) := by
    exact hi3_path_132
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) (1,1,1) := by
    exact hi3_path_136
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,15,15,1]) hi3_step_380 hChildren

#print axioms hi3_path_137

theorem hi3_path_140 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,1,6,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,6,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,15,15,1,6,1,9]) (hi3_excluded_36 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,6,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 0 [1,1,15,15,1,6,1,14]) (hi3_excluded_35 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,1,15,15,1,6,1]) hi3_step_400 hChildren

#print axioms hi3_path_140

theorem hi3_path_141 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,15,1,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) (1,1,0) := by
    exact hi3_path_140
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 0 [1,1,15,15,1,6,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,1,15,15,1,6]) hi3_step_417 hChildren

#print axioms hi3_path_141

theorem hi3_path_144 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,15,1,6,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,15,15,1,6,6,9]) hi3_allowed_41
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,15,15,1,6,6,9]) hi3_allowed_41
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,15,1,6,6]) hi3_step_404 hChildren

#print axioms hi3_path_144

theorem hi3_path_145 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,1,15,15,1,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 0 [1,1,15,15,1,6,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) (6,0,1) := by
    exact hi3_path_144
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,15,15,1,6]) hi3_step_418 hChildren

#print axioms hi3_path_145

theorem hi3_path_146 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,15,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) (6,0,0) := by
    exact hi3_path_141
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) (6,0,1) := by
    exact hi3_path_145
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,1,15,15,1]) hi3_step_402 hChildren

#print axioms hi3_path_146

theorem hi3_path_147 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 0 [1,1,15,15]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) (1,0,0) := by
    exact hi3_path_137
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) (1,0,1) := by
    exact hi3_path_146
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 0 1
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,15]) hi3_step_424 hChildren

#print axioms hi3_path_147

theorem hi3_path_150 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,15,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 0 [1,1,15,15,5,11,11,4]) (hi3_excluded_37 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,1,15,15,5,11,11,9]) hi3_allowed_43
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,1,15,15,5,11,11]) hi3_step_393 hChildren

#print axioms hi3_path_150

theorem hi3_path_153 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,15,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,15,5,11,11,8]) hi3_allowed_44
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,15,5,11,11,8]) hi3_allowed_44
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,1,15,15,5,11,11]) hi3_step_394 hChildren

#print axioms hi3_path_153

theorem hi3_path_154 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,1,15,15,5,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) (11,0,0) := by
    exact hi3_path_150
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) (11,0,1) := by
    exact hi3_path_153
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,1,15,15,5,11]) hi3_step_384 hChildren

#print axioms hi3_path_154

theorem hi3_path_157 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,15,5,11,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,11,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,1,15,15,5,11,15,18]) (hi3_excluded_38 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,11,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,1,15,15,5,11,15,18]) (hi3_excluded_38 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,1,15,15,5,11,15]) hi3_step_397 hChildren

#print axioms hi3_path_157

theorem hi3_path_158 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,1,15,15,5,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 0 [1,1,15,15,5,11,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) (15,1,1) := by
    exact hi3_path_157
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,1,15,15,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1,15,15,5,11]) hi3_step_391 hChildren

#print axioms hi3_path_158

theorem hi3_path_159 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,1,15,15,5]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) (11,1,0) := by
    exact hi3_path_154
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) (11,1,1) := by
    exact hi3_path_158
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,1,15,15,5]) hi3_step_406 hChildren

#print axioms hi3_path_159

theorem hi3_path_161 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,1,15,15,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,1,15,15,5,16,1,4]) (hi3_excluded_39 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,1,15,15,5,16,1]) hi3_step_386 hChildren

#print axioms hi3_path_161

theorem hi3_path_164 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,1,15,15,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,1,15,15,5,16,1,9]) (hi3_excluded_40 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,1,15,15,5,16,1,9]) (hi3_excluded_40 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,1,15,15,5,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,1,15,15,5,16,1]) hi3_step_387 hChildren

#print axioms hi3_path_164

theorem hi3_path_165 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,1,15,15,5,16]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,16]) (1,0,0) := by
    exact hi3_path_161
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,16]) (1,0,1) := by
    exact hi3_path_164
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,1,15,15,5,16]) hi3_step_399 hChildren

#print axioms hi3_path_165

theorem hi3_path_166 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,1,15,15,5]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) (16,0,0) := by
    exact hi3_path_165
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) (16,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
        (hi3_outer_pred 0 [1,1,15,15,5,16]) (hi3_empty_821 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,1,15,15,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,1,15,15,5]) hi3_step_409 hChildren

#print axioms hi3_path_166

theorem hi3_path_167 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 0 [1,1,15,15]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) (5,1,0) := by
    exact hi3_path_159
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) (5,1,1) := by
    exact hi3_path_166
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,1,15,15]) hi3_step_425 hChildren

#print axioms hi3_path_167

theorem hi3_path_168 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 1 1 2
      (hi3_outer_pred 0 [1,1,15]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) (15,0,0) := by
    exact hi3_path_147
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) (15,0,1) := by
    exact hi3_path_167
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 1 (hi3_outer_pred 0 [1,1,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 1 1 2
    [(15,0,0),(15,0,1)] (hi3_outer_pred 0 [1,1,15]) hi3_step_423 hChildren

#print axioms hi3_path_168

theorem hi3_path_169 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,1]) := by
  have hChild0 : PrefixTransitionCover [4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1]) (15,1,0) := by
    exact hi3_path_126
  have hChild1 : PrefixTransitionCover [4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,1]) (15,1,1) := by
    exact hi3_path_168
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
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
  exact prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,1]) hi3_step_419 hChildren

#print axioms hi3_path_169

theorem hi3_path_170 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1]) := by
  have hChild0 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1]) (1,1,0) := by
    exact hi3_path_84
  have hChild1 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1]) (1,1,1) := by
    exact hi3_path_169
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [5,4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1]) hi3_step_380 hChildren

#print axioms hi3_path_170

theorem hi3_path_173 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,1,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 0 [1,6,1,1,1,11,11,4]) (hi3_excluded_41 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,6,1,1,1,11,11,9]) (hi3_excluded_43 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,1,1,1,11,11]) hi3_step_393 hChildren

#print axioms hi3_path_173

theorem hi3_path_176 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,1,1,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,6,1,1,1,11,11,8]) (hi3_excluded_42 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,6,1,1,1,11,11,8]) (hi3_excluded_42 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,1,1,11,11]) hi3_step_394 hChildren

#print axioms hi3_path_176

theorem hi3_path_177 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) (11,0,0) := by
    exact hi3_path_173
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) (11,0,1) := by
    exact hi3_path_176
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,1,1,1,11]) hi3_step_384 hChildren

#print axioms hi3_path_177

theorem hi3_path_180 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,1,1,11,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,11,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,6,1,1,1,11,15,18]) (hi3_excluded_44 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,11,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,6,1,1,1,11,15,18]) (hi3_excluded_44 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,1,1,11,15]) hi3_step_397 hChildren

#print axioms hi3_path_180

theorem hi3_path_181 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 0 [1,6,1,1,1,11,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) (15,1,1) := by
    exact hi3_path_180
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,1,1,1,11]) hi3_step_391 hChildren

#print axioms hi3_path_181

theorem hi3_path_182 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) (11,1,0) := by
    exact hi3_path_177
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) (11,1,1) := by
    exact hi3_path_181
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,1,1]) hi3_step_414 hChildren

#print axioms hi3_path_182

theorem hi3_path_184 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,1,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,6,1,1,1,16,1,4]) (hi3_excluded_45 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,1,1,1,16,1]) hi3_step_386 hChildren

#print axioms hi3_path_184

theorem hi3_path_187 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,1,1,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,6,1,1,1,16,1,9]) (hi3_excluded_46 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,6,1,1,1,16,1,9]) (hi3_excluded_46 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,1,1,16,1]) hi3_step_387 hChildren

#print axioms hi3_path_187

theorem hi3_path_188 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,1,16]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,16]) (1,0,0) := by
    exact hi3_path_184
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,16]) (1,0,1) := by
    exact hi3_path_187
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1,1,1,16]) hi3_step_399 hChildren

#print axioms hi3_path_188

theorem hi3_path_189 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) (16,0,0) := by
    exact hi3_path_188
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) (16,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
        (hi3_outer_pred 0 [1,6,1,1,1,16]) (hi3_empty_821 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,1,1]) hi3_step_415 hChildren

#print axioms hi3_path_189

theorem hi3_path_190 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 0 2
      (hi3_outer_pred 0 [1,6,1,1]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) (1,1,0) := by
    exact hi3_path_182
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) (1,1,1) := by
    exact hi3_path_189
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,1]) hi3_step_428 hChildren

#print axioms hi3_path_190

theorem hi3_path_192 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,6,1,1,6,1,11,14]) (hi3_excluded_47 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,1,1,6,1,11]) hi3_step_407 hChildren

#print axioms hi3_path_192

theorem hi3_path_195 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,6,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 0 [1,6,1,1,6,1,11,18]) (hi3_excluded_48 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 0 [1,6,1,1,6,1,11,18]) (hi3_excluded_48 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,1,6,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,1,11]) hi3_step_408 hChildren

#print axioms hi3_path_195

theorem hi3_path_196 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) (11,1,0) := by
    exact hi3_path_192
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) (11,1,1) := by
    exact hi3_path_195
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,1]) hi3_step_414 hChildren

#print axioms hi3_path_196

theorem hi3_path_199 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6,1,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,6,1,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 0 [1,6,1,1,6,1,16,8]) (hi3_excluded_49 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,6,1,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 0 [1,6,1,1,6,1,16,8]) (hi3_excluded_49 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,6,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,6,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 0 [1,6,1,1,6,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,1,16]) hi3_step_411 hChildren

#print axioms hi3_path_199

theorem hi3_path_200 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,1,6,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 0 [1,6,1,1,6,1,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) (16,0,1) := by
    exact hi3_path_199
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,1,6,1]) hi3_step_415 hChildren

#print axioms hi3_path_200

theorem hi3_path_201 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) (1,1,0) := by
    exact hi3_path_196
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) (1,1,1) := by
    exact hi3_path_200
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,1,6]) hi3_step_417 hChildren

#print axioms hi3_path_201

theorem hi3_path_204 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,1,6,6,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,6,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,6,1,1,6,6,1,9]) (hi3_excluded_51 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,6,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 0 [1,6,1,1,6,6,1,14]) (hi3_excluded_50 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,1,6,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,1,1,6,6,1]) hi3_step_400 hChildren

#print axioms hi3_path_204

theorem hi3_path_205 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,1,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) (1,1,0) := by
    exact hi3_path_204
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 0 [1,6,1,1,6,6,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,1,6,6]) hi3_step_417 hChildren

#print axioms hi3_path_205

theorem hi3_path_208 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6,6,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,6,1,1,6,6,6,9]) (hi3_excluded_52 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,6,1,1,6,6,6,9]) (hi3_excluded_52 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,1,6,6,6]) hi3_step_404 hChildren

#print axioms hi3_path_208

theorem hi3_path_209 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 0 [1,6,1,1,6,6,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) (6,0,1) := by
    exact hi3_path_208
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,1,6,6]) hi3_step_418 hChildren

#print axioms hi3_path_209

theorem hi3_path_210 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,1,6]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) (6,0,0) := by
    exact hi3_path_205
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) (6,0,1) := by
    exact hi3_path_209
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 0 [1,6,1,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,1,6]) hi3_step_418 hChildren

#print axioms hi3_path_210

theorem hi3_path_211 :
    PrefixPortCover [5,6,6,12] [] 0 0 0 1 3
      (hi3_outer_pred 0 [1,6,1,1]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) (6,0,0) := by
    exact hi3_path_201
  have hChild1 : PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) (6,0,1) := by
    exact hi3_path_210
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,1]) hi3_step_429 hChildren

#print axioms hi3_path_211

theorem hi3_path_212 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 0 0 2
      (hi3_outer_pred 0 [1,6,1]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1]) (1,0,0) := by
    exact hi3_path_190
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1]) (1,0,1) := by
    exact hi3_path_211
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1]) hi3_step_427 hChildren

#print axioms hi3_path_212

theorem hi3_path_214 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 0 [1,6,1,5,11,11,1,4]) (hi3_excluded_53 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,1,5,11,11,1]) hi3_step_386 hChildren

#print axioms hi3_path_214

theorem hi3_path_217 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,5,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 0 [1,6,1,5,11,11,1,9]) (hi3_excluded_54 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 0 [1,6,1,5,11,11,1,9]) (hi3_excluded_54 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 0 [1,6,1,5,11,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,5,11,11,1]) hi3_step_387 hChildren

#print axioms hi3_path_217

theorem hi3_path_218 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,11]) (1,0,0) := by
    exact hi3_path_214
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,11]) (1,0,1) := by
    exact hi3_path_217
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1,5,11,11]) hi3_step_385 hChildren

#print axioms hi3_path_218

theorem hi3_path_219 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,5,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11]) (11,0,0) := by
    exact hi3_path_218
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11]) (11,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
        (hi3_outer_pred 0 [1,6,1,5,11,11]) (hi3_empty_816 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,1,5,11]) hi3_step_384 hChildren

#print axioms hi3_path_219

theorem hi3_path_222 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,11,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,15,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 0 [1,6,1,5,11,15,11,4]) (hi3_excluded_55 (highThreePredecessorRows 0))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,15,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 0 [1,6,1,5,11,15,11,9]) (hi3_excluded_57 (highThreePredecessorRows 0))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 0 [1,6,1,5,11,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,1,5,11,15,11]) hi3_step_393 hChildren

#print axioms hi3_path_222

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
