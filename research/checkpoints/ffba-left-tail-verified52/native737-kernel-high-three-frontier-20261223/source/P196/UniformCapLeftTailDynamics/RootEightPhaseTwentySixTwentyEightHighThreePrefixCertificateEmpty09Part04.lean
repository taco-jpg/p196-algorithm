import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty08

/-! Source-only partition of the existing d2dd6619 certificate.
Only declaration placement and required helper visibility change.
This successor caps each source at eight unchanged empty-cover bodies.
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

theorem hi3_empty_536 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 1 6
    [] (fun _ => False) hi3_step_295 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_536

theorem hi3_empty_537 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_535 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_536 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 hChildren

#print axioms hi3_empty_537

theorem hi3_empty_538 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) (9,1,0) := by
    exact hi3_empty_357 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) (9,1,1) := by
    exact hi3_empty_358 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(9,1,1)] →
      PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 0 4
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_296 hChildren

#print axioms hi3_empty_538

theorem hi3_empty_539 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) (14,0,1) := by
    exact hi3_empty_364 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,1)] →
      PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 1 5
    [(14,0,1)] (fun _ => False) hi3_step_297 hChildren

#print axioms hi3_empty_539

theorem hi3_empty_540 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11]++tail) [] 1 1 (fun _ => False) (16,1,0) := by
    exact hi3_empty_538 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11]++tail) [] 1 1 (fun _ => False) (16,1,1) := by
    exact hi3_empty_539 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover ([5,11]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 hChildren

#print axioms hi3_empty_540

theorem hi3_empty_541 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11]++tail) [] 0 0 (fun _ => False) (17,1,0) := by
    exact hi3_empty_537 ([11]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11]++tail) [] 0 0 (fun _ => False) (17,1,1) := by
    exact hi3_empty_540 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover ([11,5,11]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 hChildren

#print axioms hi3_empty_541

theorem hi3_empty_542 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,11,5,11]++tail) [] 1 0 (fun _ => False) (1,1,0) := by
    exact hi3_empty_534 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,11,5,11]++tail) [] 1 0 (fun _ => False) (1,1,1) := by
    exact hi3_empty_541 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover ([10,11,5,11]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,5,11]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,5,11]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 hChildren

#print axioms hi3_empty_542

theorem hi3_empty_543 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (10,0,0) := by
    exact hi3_empty_0 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (10,0,1) := by
    exact hi3_empty_1 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 0 1 0 5
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_298 hChildren

#print axioms hi3_empty_543


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
