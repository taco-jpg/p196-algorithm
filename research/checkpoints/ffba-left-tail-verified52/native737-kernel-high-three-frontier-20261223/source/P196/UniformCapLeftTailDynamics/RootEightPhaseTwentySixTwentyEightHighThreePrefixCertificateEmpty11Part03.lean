import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty11Part02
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

theorem hi3_empty_656 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,15,11,1,4]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) (2,1,0) := by
    exact hi3_empty_639 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) (2,1,1) := by
    exact hi3_empty_655 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([11,10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,10,10,15,11,1,4]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 hChildren

#print axioms hi3_empty_656

theorem hi3_empty_657 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) (12,0,0) := by
    exact hi3_empty_237 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) (12,0,1) := by
    exact hi3_empty_240 ([11]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 hChildren

#print axioms hi3_empty_657

theorem hi3_empty_658 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11]++tail) [] 1 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_225 ([11]++tail)
  have hChild1 : PrefixTransitionCover ([15,11]++tail) [] 1 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_228 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([15,11]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 hChildren

#print axioms hi3_empty_658

theorem hi3_empty_659 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 1 1 5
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
  exact prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 hChildren

#print axioms hi3_empty_659

theorem hi3_empty_660 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) (16,1,0) := by
    exact hi3_empty_658 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) (16,1,1) := by
    exact hi3_empty_659 ([11]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 hChildren

#print axioms hi3_empty_660

theorem hi3_empty_661 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,10,15,11]++tail) [] 0 1 (fun _ => False) (12,1,0) := by
    exact hi3_empty_657 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,10,15,11]++tail) [] 0 1 (fun _ => False) (12,1,1) := by
    exact hi3_empty_660 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([10,10,15,11]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,15,11]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,15,11]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([10,10,15,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 hChildren

#print axioms hi3_empty_661

theorem hi3_empty_662 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_332 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_662

theorem hi3_empty_663 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (9,1,1) := by
    exact hi3_empty_235 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (14,1,1) := by
    exact hi3_empty_662 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,1),(14,1,1)] →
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
  exact prefix_cons_cover_of_edges 15 ([11]++tail) [] 0 0 1 1 6
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_188 hChildren

#print axioms hi3_empty_663


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
