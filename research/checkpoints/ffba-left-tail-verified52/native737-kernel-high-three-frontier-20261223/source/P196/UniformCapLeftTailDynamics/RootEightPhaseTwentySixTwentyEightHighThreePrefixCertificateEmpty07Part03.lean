import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07Part02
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

theorem hi3_empty_400 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) (2,1,0) := by
    exact hi3_empty_304 ([]++tail)
  have hChild1 : PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) (2,1,1) := by
    exact hi3_empty_305 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 hChildren

#print axioms hi3_empty_400

theorem hi3_empty_401 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) (7,0,0) := by
    exact hi3_empty_307 ([]++tail)
  have hChild1 : PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) (7,0,1) := by
    exact hi3_empty_308 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 hChildren

#print axioms hi3_empty_401

theorem hi3_empty_402 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_400 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_401 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 hChildren

#print axioms hi3_empty_402

theorem hi3_empty_403 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) (12,1,0) := by
    exact hi3_empty_297 ([]++tail)
  have hChild1 : PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) (12,1,1) := by
    exact hi3_empty_298 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_101 hChildren

#print axioms hi3_empty_403

theorem hi3_empty_404 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) (17,0,0) := by
    exact hi3_empty_300 ([]++tail)
  have hChild1 : PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) (17,0,1) := by
    exact hi3_empty_301 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 hChildren

#print axioms hi3_empty_404

theorem hi3_empty_405 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) (16,1,0) := by
    exact hi3_empty_403 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) (16,1,1) := by
    exact hi3_empty_404 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 hChildren

#print axioms hi3_empty_405

theorem hi3_empty_406 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,11,4]++tail) [] 0 0 (fun _ => False) (17,1,0) := by
    exact hi3_empty_402 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,11,4]++tail) [] 0 0 (fun _ => False) (17,1,1) := by
    exact hi3_empty_405 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover ([11,11,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,11,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,11,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 hChildren

#print axioms hi3_empty_406

theorem hi3_empty_407 (tail : List Nat) :
    PrefixPortCover ([11,5,11,11,4]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,11,4]++tail) [] 0 0 (fun _ => False) (4,1,1) := by
    exact hi3_empty_406 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([5,11,11,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([5,11,11,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 11 ([5,11,11,4]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 hChildren

#print axioms hi3_empty_407


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
