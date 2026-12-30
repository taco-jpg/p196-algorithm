import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07Part04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps09
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06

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

theorem hi3_empty_416 (tail : List Nat) :
    PrefixPortCover ([11,15,18]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,18]++tail) [] 1 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_225 ([18]++tail)
  have hChild1 : PrefixTransitionCover ([15,18]++tail) [] 1 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_415 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([15,18]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,18]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,18]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([15,18]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 hChildren

#print axioms hi3_empty_416

theorem hi3_empty_417 (tail : List Nat) :
    PrefixPortCover ([11,15]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15]++tail) [] 1 1 (fun _ => False) (16,1,0) := by
    exact hi3_empty_230 ([]++tail)
  have hChild1 : PrefixTransitionCover ([15]++tail) [] 1 1 (fun _ => False) (16,1,1) := by
    exact hi3_empty_231 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover ([15]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([15]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 hChildren

#print axioms hi3_empty_417

theorem hi3_empty_418 (tail : List Nat) :
    PrefixPortCover ([5,11,15,18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,15,18]++tail) [] 0 0 (fun _ => False) (17,1,0) := by
    exact hi3_empty_416 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,15,18]++tail) [] 0 0 (fun _ => False) (17,1,1) := by
    exact hi3_empty_417 ([18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover ([11,15,18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,15,18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,15,18]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,15,18]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 hChildren

#print axioms hi3_empty_418

theorem hi3_empty_419 (tail : List Nat) :
    PrefixPortCover ([11,5,11,15,18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,15,18]++tail) [] 0 0 (fun _ => False) (4,1,1) := by
    exact hi3_empty_418 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([5,11,15,18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([5,11,15,18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 11 ([5,11,15,18]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 hChildren

#print axioms hi3_empty_419

theorem hi3_empty_420 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,15,18]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 0 (fun _ => False) (0,0,0) := by
    exact hi3_empty_368 ([5,11,15,18]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 0 (fun _ => False) (0,0,1) := by
    exact hi3_empty_419 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,5,11,15,18]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 hChildren

#print axioms hi3_empty_420

theorem hi3_empty_421 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,15,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,5,11,15,18]++tail) [] 0 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_420 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,5,11,15,18]++tail) [] 0 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_374 ([5,11,15,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([5,11,5,11,15,18]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,5,11,15,18]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,5,11,15,18]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([5,11,5,11,15,18]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 hChildren

#print axioms hi3_empty_421

theorem hi3_empty_422 (tail : List Nat) :
    PrefixPortCover ([11,5,11,15,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,15,18]++tail) [] 1 0 (fun _ => False) (4,0,1) := by
    exact hi3_empty_333 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,15,18]++tail) [] 1 0 (fun _ => False) (9,0,1) := by
    exact hi3_empty_324 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover ([5,11,15,18]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,15,18]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,15,18]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11,15,18]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 hChildren

#print axioms hi3_empty_422

theorem hi3_empty_423 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,15,18]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 1 (fun _ => False) (10,0,0) := by
    exact hi3_empty_376 ([5,11,15,18]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 1 (fun _ => False) (10,0,1) := by
    exact hi3_empty_422 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,15,18]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,5,11,15,18]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 hChildren

#print axioms hi3_empty_423


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
