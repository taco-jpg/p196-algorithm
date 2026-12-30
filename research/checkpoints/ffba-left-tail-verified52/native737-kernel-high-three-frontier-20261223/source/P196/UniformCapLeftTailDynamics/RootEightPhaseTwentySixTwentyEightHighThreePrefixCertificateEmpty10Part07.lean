import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10Part06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09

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

theorem hi3_empty_624 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) (17,1,0) := by
    exact hi3_empty_618 ([11,1,4]++tail)
  have hChild1 : PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) (17,1,1) := by
    exact hi3_empty_623 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 hChildren

#print axioms hi3_empty_624

theorem hi3_empty_625 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) (1,1,0) := by
    exact hi3_empty_617 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) (1,1,1) := by
    exact hi3_empty_624 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 hChildren

#print axioms hi3_empty_625

theorem hi3_empty_626 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (11,0,0) := by
    exact hi3_empty_54 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (11,0,1) := by
    exact hi3_empty_55 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 9
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_314 hChildren

#print axioms hi3_empty_626

theorem hi3_empty_627 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) (4,1,0) := by
    exact hi3_empty_626 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 0 0 0 0 6
    [(4,1,0)] (fun _ => False) hi3_step_315 hChildren

#print axioms hi3_empty_627

theorem hi3_empty_628 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 0 8
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (1,0,0) := by
    exact hi3_empty_61 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (1,0,1) := by
    exact hi3_empty_62 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 0 8
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_316 hChildren

#print axioms hi3_empty_628

theorem hi3_empty_629 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 1 0 9
    [] (fun _ => False) hi3_step_317 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_629

theorem hi3_empty_630 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 1 0 9
    [] (fun _ => False) hi3_step_318 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_630

theorem hi3_empty_631 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([4]++tail) [] 0 1 (fun _ => False) (9,1,0) := by
    exact hi3_empty_629 ([]++tail)
  have hChild1 : PrefixTransitionCover ([4]++tail) [] 0 1 (fun _ => False) (14,1,0) := by
    exact hi3_empty_630 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover ([4]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([4]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 hChildren

#print axioms hi3_empty_631


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
