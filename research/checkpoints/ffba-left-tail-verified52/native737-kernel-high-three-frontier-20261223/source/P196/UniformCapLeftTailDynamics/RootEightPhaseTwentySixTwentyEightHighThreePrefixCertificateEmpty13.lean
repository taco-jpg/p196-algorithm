import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13Part06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty12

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

theorem hi3_empty_816 (tail : List Nat) :
    PrefixPortCover ([6,12]++tail) [] 1 0 0 1 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([12]++tail) [] 1 0 (fun _ => False) (5,1,0) := by
    exact hi3_empty_814 ([]++tail)
  have hChild1 : PrefixTransitionCover ([12]++tail) [] 1 0 (fun _ => False) (5,1,1) := by
    exact hi3_empty_815 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([12]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([12]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([12]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([12]++tail) [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_390 hChildren

#print axioms hi3_empty_816

theorem hi3_empty_817 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 1 1 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 1 1 1 0 2
    [] (fun _ => False) hi3_step_396 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_817

theorem hi3_empty_818 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 0 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 0 1 1 4
    [] (fun _ => False) hi3_step_401 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_818

theorem hi3_empty_819 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 0 0 2
    [] (fun _ => False) hi3_step_403 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_819

theorem hi3_empty_820 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 1 1 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 1 1 0 0 2
    [] (fun _ => False) hi3_step_410 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_820

theorem hi3_empty_821 (tail : List Nat) :
    PrefixPortCover ([6,12]++tail) [] 1 1 0 1 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([12]++tail) [] 1 1 (fun _ => False) (5,1,0) := by
    exact hi3_empty_814 ([]++tail)
  have hChild1 : PrefixTransitionCover ([12]++tail) [] 1 1 (fun _ => False) (5,1,1) := by
    exact hi3_empty_815 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([12]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([12]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([12]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([12]++tail) [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_405 hChildren

#print axioms hi3_empty_821

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
