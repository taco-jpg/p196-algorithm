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

theorem hi3_empty_384 (tail : List Nat) :
    PrefixPortCover ([1,1,11,18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11,18]++tail) [] 0 0 (fun _ => False) (15,1,0) := by
    exact hi3_empty_89 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,11,18]++tail) [] 0 0 (fun _ => False) (15,1,1) := by
    exact hi3_empty_58 ([11,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover ([1,11,18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,18]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([1,11,18]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 hChildren

#print axioms hi3_empty_384

theorem hi3_empty_385 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,1,11,18]++tail) [] 0 0 (fun _ => False) (4,1,1) := by
    exact hi3_empty_384 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([1,1,11,18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([1,1,11,18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 11 ([1,1,11,18]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 hChildren

#print axioms hi3_empty_385

theorem hi3_empty_386 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,18]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 0 (fun _ => False) (0,0,0) := by
    exact hi3_empty_368 ([1,1,11,18]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 0 (fun _ => False) (0,0,1) := by
    exact hi3_empty_385 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,1,1,11,18]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 hChildren

#print axioms hi3_empty_386

theorem hi3_empty_387 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_386 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_374 ([1,1,11,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([5,11,1,1,11,18]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 hChildren

#print axioms hi3_empty_387

theorem hi3_empty_388 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,1,11,18]++tail) [] 1 0 (fun _ => False) (4,0,1) := by
    exact hi3_empty_267 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,1,11,18]++tail) [] 1 0 (fun _ => False) (9,0,1) := by
    exact hi3_empty_264 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover ([1,1,11,18]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1,1,11,18]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 hChildren

#print axioms hi3_empty_388

theorem hi3_empty_389 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,18]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 1 (fun _ => False) (10,0,0) := by
    exact hi3_empty_376 ([1,1,11,18]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 1 (fun _ => False) (10,0,1) := by
    exact hi3_empty_388 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,1,11,18]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,1,1,11,18]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 hChildren

#print axioms hi3_empty_389

theorem hi3_empty_390 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,18]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) (16,1,0) := by
    exact hi3_empty_389 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) (16,1,1) := by
    exact hi3_empty_381 ([1,1,11,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,1,1,11,18]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([5,11,1,1,11,18]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 hChildren

#print axioms hi3_empty_390

theorem hi3_empty_391 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,5,11,1,1,11,18]++tail) [] 0 0 (fun _ => False) (5,1,0) := by
    exact hi3_empty_387 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,5,11,1,1,11,18]++tail) [] 0 0 (fun _ => False) (5,1,1) := by
    exact hi3_empty_390 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([6,5,11,1,1,11,18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,5,11,1,1,11,18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,5,11,1,1,11,18]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([6,5,11,1,1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 hChildren

#print axioms hi3_empty_391


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
