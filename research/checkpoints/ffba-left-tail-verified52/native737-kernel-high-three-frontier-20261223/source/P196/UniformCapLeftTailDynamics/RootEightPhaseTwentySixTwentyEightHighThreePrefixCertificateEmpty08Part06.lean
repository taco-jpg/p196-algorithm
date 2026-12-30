import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty08Part05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07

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

theorem hi3_empty_488 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (16,1,0) := by
    exact hi3_empty_470 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (16,1,1) := by
    exact hi3_empty_471 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 1 7
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_266 hChildren

#print axioms hi3_empty_488

theorem hi3_empty_489 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) (12,1,0) := by
    exact hi3_empty_487 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) (12,1,1) := by
    exact hi3_empty_488 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 hChildren

#print axioms hi3_empty_489

theorem hi3_empty_490 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (2,0,0) := by
    exact hi3_empty_460 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (2,0,1) := by
    exact hi3_empty_461 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_268 hChildren

#print axioms hi3_empty_490

theorem hi3_empty_491 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (6,1,0) := by
    exact hi3_empty_463 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (6,1,1) := by
    exact hi3_empty_464 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_269 hChildren

#print axioms hi3_empty_491

theorem hi3_empty_492 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) (17,0,0) := by
    exact hi3_empty_490 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) (17,0,1) := by
    exact hi3_empty_491 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 hChildren

#print axioms hi3_empty_492

theorem hi3_empty_493 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,11,1]++tail) [] 1 1 (fun _ => False) (11,1,0) := by
    exact hi3_empty_489 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,11,1]++tail) [] 1 1 (fun _ => False) (11,1,1) := by
    exact hi3_empty_492 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover ([10,11,1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 hChildren

#print axioms hi3_empty_493

theorem hi3_empty_494 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (12,1,0) := by
    exact hi3_empty_350 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (12,1,1) := by
    exact hi3_empty_351 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_272 hChildren

#print axioms hi3_empty_494

theorem hi3_empty_495 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (17,0,0) := by
    exact hi3_empty_353 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (17,0,1) := by
    exact hi3_empty_354 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_273 hChildren

#print axioms hi3_empty_495


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
