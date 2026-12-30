import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part06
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

theorem hi3_empty_560 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11]++tail) [] 1 0 (fun _ => False) (17,0,0) := by
    exact hi3_empty_558 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11]++tail) [] 1 0 (fun _ => False) (17,0,1) := by
    exact hi3_empty_559 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([11,5,11]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 hChildren

#print axioms hi3_empty_560

theorem hi3_empty_561 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,11,5,11]++tail) [] 1 1 (fun _ => False) (11,1,0) := by
    exact hi3_empty_557 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,11,5,11]++tail) [] 1 1 (fun _ => False) (11,1,1) := by
    exact hi3_empty_560 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover ([10,11,5,11]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,5,11]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,5,11]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 hChildren

#print axioms hi3_empty_561

theorem hi3_empty_562 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) (12,1,0) := by
    exact hi3_empty_359 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) (12,1,1) := by
    exact hi3_empty_360 ([11]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_272 hChildren

#print axioms hi3_empty_562

theorem hi3_empty_563 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) (17,0,0) := by
    exact hi3_empty_362 ([11]++tail)
  have hChild1 : PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) (17,0,1) := by
    exact hi3_empty_365 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_273 hChildren

#print axioms hi3_empty_563

theorem hi3_empty_564 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) (2,1,0) := by
    exact hi3_empty_562 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) (2,1,1) := by
    exact hi3_empty_563 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 hChildren

#print axioms hi3_empty_564

theorem hi3_empty_565 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) (2,1,0) := by
    exact hi3_empty_543 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) (2,1,1) := by
    exact hi3_empty_544 ([11]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 hChildren

#print axioms hi3_empty_565

theorem hi3_empty_566 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) (7,0,0) := by
    exact hi3_empty_546 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) (7,0,1) := by
    exact hi3_empty_547 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 hChildren

#print axioms hi3_empty_566

theorem hi3_empty_567 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) (7,0,0) := by
    exact hi3_empty_565 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) (7,0,1) := by
    exact hi3_empty_566 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 hChildren

#print axioms hi3_empty_567


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
