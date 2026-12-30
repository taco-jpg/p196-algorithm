import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty11Part01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10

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

theorem hi3_empty_648 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) (9,1,0) := by
    exact hi3_empty_626 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) (14,1,0) := by
    exact hi3_empty_647 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 0 0 1 0 6
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_328 hChildren

#print axioms hi3_empty_648

theorem hi3_empty_649 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_329 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_649

theorem hi3_empty_650 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11,1]++tail) [] 1 1 (fun _ => False) (2,1,0) := by
    exact hi3_empty_648 ([]++tail)
  have hChild1 : PrefixTransitionCover ([15,11,1]++tail) [] 1 1 (fun _ => False) (2,1,1) := by
    exact hi3_empty_649 ([11,1]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([15,11,1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11,1]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 hChildren

#print axioms hi3_empty_650

theorem hi3_empty_651 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_330 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_651

theorem hi3_empty_652 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,4]++tail) [] 0 1 (fun _ => False) (9,0,0) := by
    exact hi3_empty_628 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,4]++tail) [] 0 1 (fun _ => False) (9,0,1) := by
    exact hi3_empty_632 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover ([11,1,4]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 0 1 0 1 6
    [(9,0,0),(9,0,1)] (fun _ => False) hi3_step_331 hChildren

#print axioms hi3_empty_652

theorem hi3_empty_653 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11,1,4]++tail) [] 1 1 (fun _ => False) (7,0,0) := by
    exact hi3_empty_651 ([11,1,4]++tail)
  have hChild1 : PrefixTransitionCover ([15,11,1,4]++tail) [] 1 1 (fun _ => False) (7,0,1) := by
    exact hi3_empty_652 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover ([15,11,1,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 hChildren

#print axioms hi3_empty_653

theorem hi3_empty_654 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) (16,0,0) := by
    exact hi3_empty_650 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) (16,0,1) := by
    exact hi3_empty_653 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 hChildren

#print axioms hi3_empty_654

theorem hi3_empty_655 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11,1,4]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) (17,1,0) := by
    exact hi3_empty_646 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) (17,1,1) := by
    exact hi3_empty_654 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([10,10,15,11,1,4]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 hChildren

#print axioms hi3_empty_655


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
