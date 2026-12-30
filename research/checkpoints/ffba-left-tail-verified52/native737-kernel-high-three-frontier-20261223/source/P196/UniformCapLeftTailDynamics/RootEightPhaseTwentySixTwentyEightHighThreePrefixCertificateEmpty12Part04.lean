import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty12Part03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty11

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

theorem hi3_empty_728 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 1 1 0 8
    [] (fun _ => False) hi3_step_343 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_728

theorem hi3_empty_729 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 1 1 1 9
    [] (fun _ => False) hi3_step_344 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_729

theorem hi3_empty_730 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) (8,1,0) := by
    exact hi3_empty_728 ([]++tail)
  have hChild1 : PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) (8,1,1) := by
    exact hi3_empty_729 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 hChildren

#print axioms hi3_empty_730

theorem hi3_empty_731 (tail : List Nat) :
    PrefixPortCover ([11,15,0]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) (13,0,0) := by
    exact hi3_empty_727 ([]++tail)
  have hChild1 : PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) (13,0,1) := by
    exact hi3_empty_730 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([15,0]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 hChildren

#print axioms hi3_empty_731

theorem hi3_empty_732 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 1 1 0 8
    [] (fun _ => False) hi3_step_345 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_732

theorem hi3_empty_733 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 1 1 1 9
    [] (fun _ => False) hi3_step_346 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_733

theorem hi3_empty_734 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([0]++tail) [] 1 1 (fun _ => False) (18,1,0) := by
    exact hi3_empty_732 ([]++tail)
  have hChild1 : PrefixTransitionCover ([0]++tail) [] 1 1 (fun _ => False) (18,1,1) := by
    exact hi3_empty_733 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover ([0]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 hChildren

#print axioms hi3_empty_734

theorem hi3_empty_735 (tail : List Nat) :
    PrefixPortCover ([11,15,0]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) (17,1,0) := by
    exact hi3_empty_618 ([0]++tail)
  have hChild1 : PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) (17,1,1) := by
    exact hi3_empty_734 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,0]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([15,0]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 hChildren

#print axioms hi3_empty_735


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
