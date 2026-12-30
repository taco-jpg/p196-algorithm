import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateAllowed01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths03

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

theorem hi3_path_336 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15,15]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 0 [1,6,5,15,15,15,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15,15]) (15,1,1) := by
    exact hi3_path_335
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15,15,15]) hi3_step_395 hChildren

#print axioms hi3_path_336

theorem hi3_path_337 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15]) (15,1,0) := by
    exact hi3_path_332
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15]) (15,1,1) := by
    exact hi3_path_336
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15,15]) hi3_step_395 hChildren

#print axioms hi3_path_337

theorem hi3_path_338 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 1 2
      (hi3_outer_pred 0 [1,6,5,15]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15]) (15,1,0) := by
    exact hi3_path_325
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15]) (15,1,1) := by
    exact hi3_path_337
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 0 [1,6,5,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15]) hi3_step_439 hChildren

#print axioms hi3_path_338

theorem hi3_path_339 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 0 [1,6,5]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6,5]) (15,1,0) := by
    exact hi3_path_318
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6,5]) (15,1,1) := by
    exact hi3_path_338
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5]) hi3_step_437 hChildren

#print axioms hi3_path_339

theorem hi3_path_340 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6]) := by
  have hChild0 : PrefixTransitionCover [4,5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6]) (5,1,0) := by
    exact hi3_path_297
  have hChild1 : PrefixTransitionCover [4,5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6]) (5,1,1) := by
    exact hi3_path_339
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [4,5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [4,5,6,6,12] [] 0 1 (hi3_outer_pred 0 [1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6]) hi3_step_433 hChildren

#print axioms hi3_path_340

theorem hi3_path_341 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1]) := by
  have hChild0 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1]) (6,0,0) := by
    exact hi3_path_255
  have hChild1 : PrefixTransitionCover [5,4,5,6,6,12] [] 0 0 (hi3_outer_pred 0 [1]) (6,0,1) := by
    exact hi3_path_340
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1]) hi3_step_402 hChildren

#print axioms hi3_path_341

theorem hi3_path_342 :
    PrefixPortCover [10,6,5,4,5,6,6,12] [] 1 0 0 0 7
      (hi3_outer_pred 0 []) := by
  have hChild0 : PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 0 []) (1,0,0) := by
    exact hi3_path_170
  have hChild1 : PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 0 []) (1,0,1) := by
    exact hi3_path_341
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 0 []) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 0 []) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,5,4,5,6,6,12] [] 1 0 (hi3_outer_pred 0 []) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 [6,5,4,5,6,6,12] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 []) hi3_step_379 hChildren

#print axioms hi3_path_342

theorem hi3_path_345 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,1,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,10,10,11,1,1,9]) (hi3_excluded_86 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,11,10,10,11,1,1,14]) (hi3_excluded_85 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,10,10,11,1,1]) hi3_step_400 hChildren

#print axioms hi3_path_345

theorem hi3_path_346 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) (1,1,0) := by
    exact hi3_path_345
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,11,10,10,11,1,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,1]) hi3_step_380 hChildren

#print axioms hi3_path_346

theorem hi3_path_349 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,1,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,1,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,10,10,11,1,6,9]) (hi3_excluded_87 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,1,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,10,10,11,1,6,9]) (hi3_excluded_87 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,1,6]) hi3_step_404 hChildren

#print axioms hi3_path_349

theorem hi3_path_350 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,11,10,10,11,1,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) (6,0,1) := by
    exact hi3_path_349
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,1]) hi3_step_402 hChildren

#print axioms hi3_path_350

theorem hi3_path_351 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) (1,0,0) := by
    exact hi3_path_346
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) (1,0,1) := by
    exact hi3_path_350
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,10,11]) hi3_step_385 hChildren

#print axioms hi3_path_351

theorem hi3_path_353 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,10,10,11,5,11,14]) (hi3_excluded_88 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,10,10,11,5,11]) hi3_step_407 hChildren

#print axioms hi3_path_353

theorem hi3_path_356 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,5,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,10,11,5,11,18]) (hi3_excluded_89 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,10,11,5,11,18]) (hi3_excluded_89 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5,11]) hi3_step_408 hChildren

#print axioms hi3_path_356

theorem hi3_path_357 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,11,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) (11,1,0) := by
    exact hi3_path_353
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) (11,1,1) := by
    exact hi3_path_356
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5]) hi3_step_406 hChildren

#print axioms hi3_path_357

theorem hi3_path_360 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,5,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,11,5,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,10,11,5,16,8]) hi3_allowed_101
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,11,5,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,10,11,5,16,8]) hi3_allowed_101
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,11,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,11,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,11,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5,16]) hi3_step_411 hChildren

#print axioms hi3_path_360

theorem hi3_path_361 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,5]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,11,10,10,11,5,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) (16,0,1) := by
    exact hi3_path_360
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,10,11,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,5]) hi3_step_409 hChildren

#print axioms hi3_path_361

theorem hi3_path_362 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) (5,1,0) := by
    exact hi3_path_357
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) (5,1,1) := by
    exact hi3_path_361
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,10,10,11]) hi3_step_390 hChildren

#print axioms hi3_path_362

theorem hi3_path_363 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 1 [5,11,10,10]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) (11,0,0) := by
    exact hi3_path_351
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) (11,0,1) := by
    exact hi3_path_362
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10]) hi3_step_421 hChildren

#print axioms hi3_path_363

theorem hi3_path_365 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,10,10,15,11,1,4]) (hi3_excluded_90 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,10,10,15,11,1]) hi3_step_386 hChildren

#print axioms hi3_path_365

theorem hi3_path_368 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,10,10,15,11,1,9]) hi3_allowed_103
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,10,10,15,11,1,9]) hi3_allowed_103
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,10,15,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,11,1]) hi3_step_387 hChildren

#print axioms hi3_path_368

theorem hi3_path_369 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,11]) (1,0,0) := by
    exact hi3_path_365
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,11]) (1,0,1) := by
    exact hi3_path_368
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,11]) hi3_step_385 hChildren

#print axioms hi3_path_369

theorem hi3_path_370 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) (11,0,0) := by
    exact hi3_path_369
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) (11,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
        (hi3_outer_pred 1 [5,11,10,10,15,11]) (hi3_empty_816 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10,15]) hi3_step_392 hChildren

#print axioms hi3_path_370

theorem hi3_path_373 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,11,10,10,15,15,11,4]) hi3_allowed_104
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,10,10,15,15,11,9]) hi3_allowed_105
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,10,10,15,15,11]) hi3_step_393 hChildren

#print axioms hi3_path_373

theorem hi3_path_376 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,10,15,15,11,8]) hi3_allowed_106
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,10,15,15,11,8]) hi3_allowed_106
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,10,15,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15,11]) hi3_step_394 hChildren

#print axioms hi3_path_376

theorem hi3_path_377 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) (11,0,0) := by
    exact hi3_path_373
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) (11,0,1) := by
    exact hi3_path_376
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,15]) hi3_step_392 hChildren

#print axioms hi3_path_377

theorem hi3_path_380 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15,15,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,10,15,15,15,18]) hi3_allowed_107
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,10,15,15,15,18]) hi3_allowed_107
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15,15]) hi3_step_397 hChildren

#print axioms hi3_path_380

theorem hi3_path_381 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,11,10,10,15,15,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) (15,1,1) := by
    exact hi3_path_380
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15]) hi3_step_395 hChildren

#print axioms hi3_path_381

theorem hi3_path_382 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) (15,1,0) := by
    exact hi3_path_377
  have hChild1 : PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) (15,1,1) := by
    exact hi3_path_381
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,10,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10,15]) hi3_step_395 hChildren

#print axioms hi3_path_382

theorem hi3_path_383 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 1 [5,11,10,10]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) (15,1,0) := by
    exact hi3_path_370
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) (15,1,1) := by
    exact hi3_path_382
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10,10]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10]) hi3_step_422 hChildren

#print axioms hi3_path_383

theorem hi3_path_384 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 1 [5,11,10]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) (10,1,0) := by
    exact hi3_path_363
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) (10,1,1) := by
    exact hi3_path_383
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 1 0 2
    [(10,1,0),(10,1,1)] (hi3_outer_pred 1 [5,11,10]) hi3_step_442 hChildren

#print axioms hi3_path_384

theorem hi3_path_386 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) (14,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,10,15,1,1,11,14]) (hi3_excluded_91 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,10,15,1,1,11]) hi3_step_407 hChildren

#print axioms hi3_path_386

theorem hi3_path_389 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,1,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,15,1,1,11,18]) (hi3_excluded_92 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,15,1,1,11,18]) (hi3_excluded_92 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,1,1,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1,11]) hi3_step_408 hChildren

#print axioms hi3_path_389

theorem hi3_path_390 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) (11,1,0) := by
    exact hi3_path_386
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) (11,1,1) := by
    exact hi3_path_389
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1]) hi3_step_414 hChildren

#print axioms hi3_path_390

theorem hi3_path_393 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,1,16]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,1,1,16]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,15,1,1,16,8]) hi3_allowed_110
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,1,1,16]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,15,1,1,16,8]) hi3_allowed_110
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,1,1,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,1,1,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,1,1,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1,16]) hi3_step_411 hChildren

#print axioms hi3_path_393

theorem hi3_path_394 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,1]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) (16,0,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 0 0 2
        (hi3_outer_pred 1 [5,11,10,15,1,1,16]) (hi3_empty_820 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) (16,0,1) := by
    exact hi3_path_393
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,1]) hi3_step_415 hChildren

#print axioms hi3_path_394

theorem hi3_path_395 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) (1,1,0) := by
    exact hi3_path_390
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) (1,1,1) := by
    exact hi3_path_394
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,15,1]) hi3_step_380 hChildren

#print axioms hi3_path_395

theorem hi3_path_398 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,6,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,6,1]) (9,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,10,15,1,6,1,9]) (hi3_excluded_94 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,6,1]) (14,1,0) := by
    exact prefix_nil_cover [] 1 0 1 0 9
        (hi3_outer_pred 1 [5,11,10,15,1,6,1,14]) (hi3_excluded_93 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,6,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,6,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1,6,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,10,15,1,6,1]) hi3_step_400 hChildren

#print axioms hi3_path_398

theorem hi3_path_399 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,1,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) (1,1,0) := by
    exact hi3_path_398
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) (1,1,1) := by
    exact hi3_cover_false_elim [12] [] 0 0 1 1 4
        (hi3_outer_pred 1 [5,11,10,15,1,6,1]) (hi3_empty_818 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,6]) hi3_step_417 hChildren

#print axioms hi3_path_399

theorem hi3_path_402 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,6,6]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6,6]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,10,15,1,6,6,9]) hi3_allowed_113
  have hChild1 : PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6,6]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,10,15,1,6,6,9]) hi3_allowed_113
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,6,6]) hi3_step_404 hChildren

#print axioms hi3_path_402

theorem hi3_path_403 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,6]) := by
  have hChild0 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) (6,0,0) := by
    exact hi3_cover_false_elim [12] [] 0 1 0 0 2
        (hi3_outer_pred 1 [5,11,10,15,1,6,6]) (hi3_empty_819 [])
  have hChild1 : PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) (6,0,1) := by
    exact hi3_path_402
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,1,6]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,6]) hi3_step_418 hChildren

#print axioms hi3_path_403

theorem hi3_path_404 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,1]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) (6,0,0) := by
    exact hi3_path_399
  have hChild1 : PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) (6,0,1) := by
    exact hi3_path_403
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,15,1]) hi3_step_402 hChildren

#print axioms hi3_path_404

theorem hi3_path_405 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 1 [5,11,10,15]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) (1,0,0) := by
    exact hi3_path_395
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) (1,0,1) := by
    exact hi3_path_404
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 0 1
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,15]) hi3_step_424 hChildren

#print axioms hi3_path_405

theorem hi3_path_408 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,11,10,15,5,11,11,4]) (hi3_excluded_95 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,10,15,5,11,11,9]) hi3_allowed_115
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,10,15,5,11,11]) hi3_step_393 hChildren

#print axioms hi3_path_408

theorem hi3_path_411 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,11,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,15,5,11,11,8]) hi3_allowed_116
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,15,5,11,11,8]) hi3_allowed_116
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11,11]) hi3_step_394 hChildren

#print axioms hi3_path_411

theorem hi3_path_412 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) (11,0,0) := by
    exact hi3_path_408
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) (11,0,1) := by
    exact hi3_path_411
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,11]) hi3_step_384 hChildren

#print axioms hi3_path_412

theorem hi3_path_415 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,15,5,11,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,11,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,10,15,5,11,15,18]) (hi3_excluded_96 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,11,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,10,15,5,11,15,18]) (hi3_excluded_96 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,11,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,11,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,11,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11,15]) hi3_step_397 hChildren

#print axioms hi3_path_415

theorem hi3_path_416 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) (15,1,0) := by
    exact hi3_cover_false_elim [12] [] 1 1 1 0 2
        (hi3_outer_pred 1 [5,11,10,15,5,11,15]) (hi3_empty_817 [])
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) (15,1,1) := by
    exact hi3_path_415
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,10,15,5,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11]) hi3_step_391 hChildren

#print axioms hi3_path_416

theorem hi3_path_417 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,15,5]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) (11,1,0) := by
    exact hi3_path_412
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) (11,1,1) := by
    exact hi3_path_416
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,15,5]) hi3_step_406 hChildren

#print axioms hi3_path_417

theorem hi3_path_419 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,10,15,5,16,1,4]) (hi3_excluded_97 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,10,15,5,16,1]) hi3_step_386 hChildren

#print axioms hi3_path_419

theorem hi3_path_422 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,16,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,10,15,5,16,1,9]) (hi3_excluded_98 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,10,15,5,16,1,9]) (hi3_excluded_98 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,10,15,5,16,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,16,1]) hi3_step_387 hChildren

#print axioms hi3_path_422

theorem hi3_path_423 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,5,16]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,16]) (1,0,0) := by
    exact hi3_path_419
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,16]) (1,0,1) := by
    exact hi3_path_422
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,16]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,16]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15,5,16]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,16]) hi3_step_399 hChildren

#print axioms hi3_path_423

theorem hi3_path_424 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,15,5]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) (16,0,0) := by
    exact hi3_path_423
  have hChild1 : PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) (16,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
        (hi3_outer_pred 1 [5,11,10,15,5,16]) (hi3_empty_821 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,12] [] 0 1 (hi3_outer_pred 1 [5,11,10,15,5]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,15,5]) hi3_step_409 hChildren

#print axioms hi3_path_424

theorem hi3_path_425 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 1 [5,11,10,15]) := by
  have hChild0 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) (5,1,0) := by
    exact hi3_path_417
  have hChild1 : PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) (5,1,1) := by
    exact hi3_path_424
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [6,6,12] [] 1 1 (hi3_outer_pred 1 [5,11,10,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,10,15]) hi3_step_425 hChildren

#print axioms hi3_path_425

theorem hi3_path_426 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 1 [5,11,10]) := by
  have hChild0 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) (15,0,0) := by
    exact hi3_path_405
  have hChild1 : PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) (15,0,1) := by
    exact hi3_path_425
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11,10]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 1 1 3
    [(15,0,0),(15,0,1)] (hi3_outer_pred 1 [5,11,10]) hi3_step_443 hChildren

#print axioms hi3_path_426

theorem hi3_path_427 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11]) := by
  have hChild0 : PrefixTransitionCover [4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11]) (10,1,0) := by
    exact hi3_path_384
  have hChild1 : PrefixTransitionCover [4,5,6,6,12] [] 1 0 (hi3_outer_pred 1 [5,11]) (10,1,1) := by
    exact hi3_path_426
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,1,0),(10,1,1)] →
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
  exact prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 0 1 0 3
    [(10,1,0),(10,1,1)] (hi3_outer_pred 1 [5,11]) hi3_step_441 hChildren

#print axioms hi3_path_427

theorem hi3_path_429 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) (4,1,0) := by
    exact prefix_nil_cover [] 0 0 1 0 9
        (hi3_outer_pred 1 [5,11,15,0,11,11,1,4]) (hi3_excluded_99 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,15,0,11,11,1]) hi3_step_386 hChildren

#print axioms hi3_path_429

theorem hi3_path_432 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,11,1]) := by
  have hChild0 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) (9,0,0) := by
    exact prefix_nil_cover [] 0 1 0 0 8
        (hi3_outer_pred 1 [5,11,15,0,11,11,1,9]) (hi3_excluded_100 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) (9,0,1) := by
    exact prefix_nil_cover [] 0 1 0 1 9
        (hi3_outer_pred 1 [5,11,15,0,11,11,1,9]) (hi3_excluded_100 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 0 0 (hi3_outer_pred 1 [5,11,15,0,11,11,1]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,11,1]) hi3_step_387 hChildren

#print axioms hi3_path_432

theorem hi3_path_433 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,11]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,11]) (1,0,0) := by
    exact hi3_path_429
  have hChild1 : PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,11]) (1,0,1) := by
    exact hi3_path_432
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,11]) hi3_step_385 hChildren

#print axioms hi3_path_433

theorem hi3_path_434 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,11]) := by
  have hChild0 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11]) (11,0,0) := by
    exact hi3_path_433
  have hChild1 : PrefixTransitionCover [6,12] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11]) (11,0,1) := by
    exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
        (hi3_outer_pred 1 [5,11,15,0,11,11]) (hi3_empty_816 [])
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,0,11]) hi3_step_384 hChildren

#print axioms hi3_path_434

theorem hi3_path_437 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) (4,0,0) := by
    exact prefix_nil_cover [] 0 0 0 0 9
        (hi3_outer_pred 1 [5,11,15,0,11,15,11,4]) (hi3_excluded_101 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) (9,0,0) := by
    exact prefix_nil_cover [] 1 0 0 0 9
        (hi3_outer_pred 1 [5,11,15,0,11,15,11,9]) (hi3_excluded_103 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,15,0,11,15,11]) hi3_step_393 hChildren

#print axioms hi3_path_437

theorem hi3_path_440 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,15,11]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) (8,1,0) := by
    exact prefix_nil_cover [] 0 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,0,11,15,11,8]) (hi3_excluded_102 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) (8,1,1) := by
    exact prefix_nil_cover [] 0 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,0,11,15,11,8]) (hi3_excluded_102 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 0 (hi3_outer_pred 1 [5,11,15,0,11,15,11]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15,11]) hi3_step_394 hChildren

#print axioms hi3_path_440

theorem hi3_path_441 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,11,15]) := by
  have hChild0 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15]) (11,0,0) := by
    exact hi3_path_437
  have hChild1 : PrefixTransitionCover [12] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15]) (11,0,1) := by
    exact hi3_path_440
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,15]) hi3_step_392 hChildren

#print axioms hi3_path_441

theorem hi3_path_444 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,11,15,15]) := by
  have hChild0 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15,15]) (18,1,0) := by
    exact prefix_nil_cover [] 1 1 1 0 8
        (hi3_outer_pred 1 [5,11,15,0,11,15,15,18]) (hi3_excluded_104 (highThreePredecessorRows 1))
  have hChild1 : PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15,15]) (18,1,1) := by
    exact prefix_nil_cover [] 1 1 1 1 9
        (hi3_outer_pred 1 [5,11,15,0,11,15,15,18]) (hi3_excluded_104 (highThreePredecessorRows 1))
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15,15]) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15,15]) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover [] [] 1 1 (hi3_outer_pred 1 [5,11,15,0,11,15,15]) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15,15]) hi3_step_397 hChildren

#print axioms hi3_path_444

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
