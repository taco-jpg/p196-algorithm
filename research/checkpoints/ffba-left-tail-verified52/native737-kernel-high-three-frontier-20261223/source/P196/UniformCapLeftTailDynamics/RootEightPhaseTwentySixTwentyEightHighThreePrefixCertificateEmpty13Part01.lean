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

theorem hi3_empty_768 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 0 0
    [] (fun _ => False) hi3_step_360 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_768

theorem hi3_empty_769 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 1 1
    [] (fun _ => False) hi3_step_361 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_769

theorem hi3_empty_770 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (5,0,0) := by
    exact hi3_empty_768 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (5,0,1) := by
    exact hi3_empty_769 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,0,0),(5,0,1)] →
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
  exact prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 0 0 1 1
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_362 hChildren

#print axioms hi3_empty_770

theorem hi3_empty_771 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11,14]++tail) [] 0 1 (fun _ => False) (0,0,0) := by
    exact hi3_empty_767 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,11,14]++tail) [] 0 1 (fun _ => False) (0,0,1) := by
    exact hi3_empty_770 ([14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([1,11,14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 hChildren

#print axioms hi3_empty_771

theorem hi3_empty_772 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 0 0
    [] (fun _ => False) hi3_step_364 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_772

theorem hi3_empty_773 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 1 1
    [] (fun _ => False) hi3_step_365 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_773

theorem hi3_empty_774 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 0 1 (fun _ => False) (15,0,0) := by
    exact hi3_empty_772 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 0 1 (fun _ => False) (15,0,1) := by
    exact hi3_empty_773 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover ([11]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 1 1 1 0
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_366 hChildren

#print axioms hi3_empty_774

theorem hi3_empty_775 (tail : List Nat) :
    PrefixPortCover ([6,1,11]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11]++tail) [] 0 1 (fun _ => False) (4,1,1) := by
    exact hi3_empty_774 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([1,11]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([1,11]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 6 ([1,11]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 hChildren

#print axioms hi3_empty_775


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
