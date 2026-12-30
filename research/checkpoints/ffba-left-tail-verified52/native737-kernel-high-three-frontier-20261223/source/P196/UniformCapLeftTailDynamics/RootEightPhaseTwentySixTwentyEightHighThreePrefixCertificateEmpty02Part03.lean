import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02Part02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01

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

theorem hi3_empty_80 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11,18]++tail) [] 1 0 (fun _ => False) (15,0,0) := by
    exact hi3_empty_79 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,11,18]++tail) [] 1 0 (fun _ => False) (15,0,1) := by
    exact hi3_empty_40 ([11,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover ([1,11,18]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 hChildren

#print axioms hi3_empty_80

theorem hi3_empty_81 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) (11,1,0) := by
    exact hi3_empty_32 ([11,18]++tail)
  have hChild1 : PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) (11,1,1) := by
    exact hi3_empty_80 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 hChildren

#print axioms hi3_empty_81

theorem hi3_empty_82 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_62 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_82

theorem hi3_empty_83 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_63 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_83

theorem hi3_empty_84 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([18]++tail) [] 0 1 (fun _ => False) (10,1,0) := by
    exact hi3_empty_82 ([]++tail)
  have hChild1 : PrefixTransitionCover ([18]++tail) [] 0 1 (fun _ => False) (10,1,1) := by
    exact hi3_empty_83 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover ([18]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([18]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([18]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 hChildren

#print axioms hi3_empty_84

theorem hi3_empty_85 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,18]++tail) [] 0 1 (fun _ => False) (4,1,0) := by
    exact hi3_empty_84 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover ([11,18]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([11,18]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) hi3_step_43 hChildren

#print axioms hi3_empty_85

theorem hi3_empty_86 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11,18]++tail) [] 1 1 (fun _ => False) (5,0,0) := by
    exact hi3_empty_85 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,11,18]++tail) [] 1 1 (fun _ => False) (5,0,1) := by
    exact hi3_empty_50 ([11,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover ([1,11,18]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,18]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,18]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 hChildren

#print axioms hi3_empty_86

theorem hi3_empty_87 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) (16,0,0) := by
    exact hi3_empty_45 ([11,18]++tail)
  have hChild1 : PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) (16,0,1) := by
    exact hi3_empty_86 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1,11,18]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 hChildren

#print axioms hi3_empty_87


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
