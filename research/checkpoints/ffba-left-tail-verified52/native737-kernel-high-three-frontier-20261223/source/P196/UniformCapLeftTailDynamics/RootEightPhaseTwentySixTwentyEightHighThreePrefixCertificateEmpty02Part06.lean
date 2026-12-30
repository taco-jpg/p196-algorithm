import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02Part05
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

theorem hi3_empty_104 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (1,1,0) := by
    exact hi3_empty_21 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (1,1,1) := by
    exact hi3_empty_22 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_68 hChildren

#print axioms hi3_empty_104

theorem hi3_empty_105 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (6,0,0) := by
    exact hi3_empty_24 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (6,0,1) := by
    exact hi3_empty_25 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_69 hChildren

#print axioms hi3_empty_105

theorem hi3_empty_106 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1]++tail) [] 1 0 (fun _ => False) (15,0,0) := by
    exact hi3_empty_104 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,1]++tail) [] 1 0 (fun _ => False) (15,0,1) := by
    exact hi3_empty_105 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover ([6,1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 hChildren

#print axioms hi3_empty_106

theorem hi3_empty_107 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) (11,1,0) := by
    exact hi3_empty_103 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) (11,1,1) := by
    exact hi3_empty_106 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 hChildren

#print axioms hi3_empty_107

theorem hi3_empty_108 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 4
    [] (fun _ => False) hi3_step_70 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_108

theorem hi3_empty_109 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 5
    [] (fun _ => False) hi3_step_71 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_109

theorem hi3_empty_110 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (12,0,0) := by
    exact hi3_empty_108 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (12,0,1) := by
    exact hi3_empty_109 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 2
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_72 hChildren

#print axioms hi3_empty_110

theorem hi3_empty_111 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 0 3
    [] (fun _ => False) hi3_step_73 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_111


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
