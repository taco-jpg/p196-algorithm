import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06Part05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps09
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05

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

theorem hi3_empty_360 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 1 1 6
    [] (fun _ => False) hi3_step_207 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_360

theorem hi3_empty_361 (tail : List Nat) :
    PrefixPortCover ([6,5,11]++tail) [] 0 0 1 0 1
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
  exact prefix_cons_cover_of_edges 6 ([5,11]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 hChildren

#print axioms hi3_empty_361

theorem hi3_empty_362 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_208 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_362

theorem hi3_empty_363 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 1 0
    [] (fun _ => False) hi3_step_209 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_363

theorem hi3_empty_364 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 1 0
    [] (fun _ => False) hi3_step_210 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_364

theorem hi3_empty_365 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) (4,0,1) := by
    exact hi3_empty_363 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 1 1 (fun _ => False) (9,0,1) := by
    exact hi3_empty_364 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,1),(9,0,1)] →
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
  exact prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 0 1 5
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_211 hChildren

#print axioms hi3_empty_365

theorem hi3_empty_366 (tail : List Nat) :
    PrefixPortCover ([6,5,11]++tail) [] 0 0 1 1 2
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
  exact prefix_cons_cover_of_edges 6 ([5,11]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 hChildren

#print axioms hi3_empty_366

theorem hi3_empty_367 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,5,11]++tail) [] 0 0 (fun _ => False) (0,1,0) := by
    exact hi3_empty_361 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,5,11]++tail) [] 0 0 (fun _ => False) (0,1,1) := by
    exact hi3_empty_366 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover ([6,5,11]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,5,11]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,5,11]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([6,5,11]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 hChildren

#print axioms hi3_empty_367


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
