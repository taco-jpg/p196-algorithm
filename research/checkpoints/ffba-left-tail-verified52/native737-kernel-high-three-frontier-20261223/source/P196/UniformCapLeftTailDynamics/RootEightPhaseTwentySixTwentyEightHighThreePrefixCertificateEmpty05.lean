import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05Part07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04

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

theorem hi3_empty_312 (tail : List Nat) :
    PrefixPortCover ([15,5,11,11,4]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,11,4]++tail) [] 1 0 (fun _ => False) (4,0,1) := by
    exact hi3_empty_311 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,11,4]++tail) [] 1 0 (fun _ => False) (9,0,1) := by
    exact hi3_empty_294 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover ([5,11,11,4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,11,4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,11,4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([5,11,11,4]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 hChildren

#print axioms hi3_empty_312

theorem hi3_empty_313 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,11,4]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,5,11,11,4]++tail) [] 1 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_225 ([5,11,11,4]++tail)
  have hChild1 : PrefixTransitionCover ([15,5,11,11,4]++tail) [] 1 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_312 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([15,5,11,11,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,5,11,11,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,5,11,11,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([15,5,11,11,4]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 hChildren

#print axioms hi3_empty_313

theorem hi3_empty_314 (tail : List Nat) :
    PrefixPortCover ([1,15,15,5,11,11,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,15,5,11,11,4]++tail) [] 0 1 (fun _ => False) (9,1,0) := by
    exact hi3_empty_296 ([]++tail)
  have hChild1 : PrefixTransitionCover ([15,15,5,11,11,4]++tail) [] 0 1 (fun _ => False) (14,1,0) := by
    exact hi3_empty_313 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover ([15,15,5,11,11,4]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,15,5,11,11,4]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,15,5,11,11,4]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([15,15,5,11,11,4]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 hChildren

#print axioms hi3_empty_314

theorem hi3_empty_315 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,15,15,5,11,11,4]++tail) [] 0 0 (fun _ => False) (5,1,0) := by
    exact hi3_empty_314 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,15,15,5,11,11,4]++tail) [] 0 0 (fun _ => False) (5,1,1) := by
    exact hi3_empty_12 ([15,15,5,11,11,4]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([1,15,15,5,11,11,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,15,15,5,11,11,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,15,15,5,11,11,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([1,15,15,5,11,11,4]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 hChildren

#print axioms hi3_empty_315

theorem hi3_empty_316 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_185 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_316

theorem hi3_empty_317 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_186 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_317

theorem hi3_empty_318 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_187 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_318

theorem hi3_empty_319 (tail : List Nat) :
    PrefixPortCover ([15,18]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([18]++tail) [] 0 0 (fun _ => False) (9,1,1) := by
    exact hi3_empty_317 ([]++tail)
  have hChild1 : PrefixTransitionCover ([18]++tail) [] 0 0 (fun _ => False) (14,1,1) := by
    exact hi3_empty_318 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,1),(14,1,1)] →
      PrefixTransitionCover ([18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([18]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([18]++tail) [] 0 0 1 1 6
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_188 hChildren

#print axioms hi3_empty_319

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
