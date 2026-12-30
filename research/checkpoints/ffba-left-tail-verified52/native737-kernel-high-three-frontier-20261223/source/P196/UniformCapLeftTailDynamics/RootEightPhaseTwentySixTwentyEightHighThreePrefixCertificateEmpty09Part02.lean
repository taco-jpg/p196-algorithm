import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part01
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

theorem hi3_empty_520 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1]++tail) [] 0 1 (fun _ => False) (17,0,0) := by
    exact hi3_empty_518 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,1]++tail) [] 0 1 (fun _ => False) (17,0,1) := by
    exact hi3_empty_519 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([11,1]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 hChildren

#print axioms hi3_empty_520

theorem hi3_empty_521 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,11,1]++tail) [] 1 1 (fun _ => False) (6,1,0) := by
    exact hi3_empty_517 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,11,1]++tail) [] 1 1 (fun _ => False) (6,1,1) := by
    exact hi3_empty_520 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,1,0),(6,1,1)] →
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
  exact prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 hChildren

#print axioms hi3_empty_521

theorem hi3_empty_522 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,10,11,1]++tail) [] 0 1 (fun _ => False) (17,0,0) := by
    exact hi3_empty_514 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,10,11,1]++tail) [] 0 1 (fun _ => False) (17,0,1) := by
    exact hi3_empty_521 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([10,10,11,1]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,11,1]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,11,1]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 hChildren

#print axioms hi3_empty_522

theorem hi3_empty_523 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,10,10,11,1]++tail) [] 0 0 (fun _ => False) (7,1,0) := by
    exact hi3_empty_507 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,10,10,11,1]++tail) [] 0 0 (fun _ => False) (7,1,1) := by
    exact hi3_empty_522 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover ([11,10,10,11,1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,10,11,1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,10,11,1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,10,10,11,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 hChildren

#print axioms hi3_empty_523

theorem hi3_empty_524 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 0 0
    [] (fun _ => False) hi3_step_286 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_524

theorem hi3_empty_525 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 1 1
    [] (fun _ => False) hi3_step_287 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_525

theorem hi3_empty_526 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (0,0,0) := by
    exact hi3_empty_524 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (0,0,1) := by
    exact hi3_empty_525 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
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
  exact prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 0 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_288 hChildren

#print axioms hi3_empty_526

theorem hi3_empty_527 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 1 6
    [] (fun _ => False) hi3_step_289 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_527


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
