import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07Part05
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

theorem hi3_empty_424 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,15,18]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,5,11,15,18]++tail) [] 0 1 (fun _ => False) (16,1,0) := by
    exact hi3_empty_423 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,5,11,15,18]++tail) [] 0 1 (fun _ => False) (16,1,1) := by
    exact hi3_empty_381 ([5,11,15,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([5,11,5,11,15,18]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 hChildren

#print axioms hi3_empty_424

theorem hi3_empty_425 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,5,11,5,11,15,18]++tail) [] 0 0 (fun _ => False) (5,1,0) := by
    exact hi3_empty_421 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,5,11,5,11,15,18]++tail) [] 0 0 (fun _ => False) (5,1,1) := by
    exact hi3_empty_424 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([6,5,11,5,11,15,18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,5,11,5,11,15,18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,5,11,5,11,15,18]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([6,5,11,5,11,15,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 hChildren

#print axioms hi3_empty_425

theorem hi3_empty_426 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_229 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_426

theorem hi3_empty_427 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_230 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_427

theorem hi3_empty_428 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) (17,1,0) := by
    exact hi3_empty_426 ([]++tail)
  have hChild1 : PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) (17,1,1) := by
    exact hi3_empty_427 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 hChildren

#print axioms hi3_empty_428

theorem hi3_empty_429 (tail : List Nat) :
    PrefixPortCover ([11,5,16]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,16]++tail) [] 0 0 (fun _ => False) (4,1,1) := by
    exact hi3_empty_428 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([5,16]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([5,16]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 11 ([5,16]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 hChildren

#print axioms hi3_empty_429

theorem hi3_empty_430 (tail : List Nat) :
    PrefixPortCover ([5,11,5,16]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,16]++tail) [] 1 0 (fun _ => False) (0,0,0) := by
    exact hi3_empty_368 ([5,16]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,16]++tail) [] 1 0 (fun _ => False) (0,0,1) := by
    exact hi3_empty_429 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([11,5,16]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,16]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,16]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,5,16]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 hChildren

#print axioms hi3_empty_430

theorem hi3_empty_431 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,16]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,5,16]++tail) [] 0 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_430 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,5,16]++tail) [] 0 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_374 ([5,16]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([5,11,5,16]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,5,16]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,5,16]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([5,11,5,16]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 hChildren

#print axioms hi3_empty_431


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
