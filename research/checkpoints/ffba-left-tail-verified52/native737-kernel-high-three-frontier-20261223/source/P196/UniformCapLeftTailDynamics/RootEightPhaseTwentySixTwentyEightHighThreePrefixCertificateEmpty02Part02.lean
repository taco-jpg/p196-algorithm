import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02Part01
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

theorem hi3_empty_72 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,6,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11,5,6,1,11,14]++tail) [] 0 0 (fun _ => False) (5,1,0) := by
    exact hi3_empty_71 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,11,5,6,1,11,14]++tail) [] 0 0 (fun _ => False) (5,1,1) := by
    exact hi3_empty_12 ([11,5,6,1,11,14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([1,11,5,6,1,11,14]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,5,6,1,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,5,6,1,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([1,11,5,6,1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 hChildren

#print axioms hi3_empty_72

theorem hi3_empty_73 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_58 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_73

theorem hi3_empty_74 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_59 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_74

theorem hi3_empty_75 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([18]++tail) [] 0 1 (fun _ => False) (0,1,0) := by
    exact hi3_empty_73 ([]++tail)
  have hChild1 : PrefixTransitionCover ([18]++tail) [] 0 1 (fun _ => False) (0,1,1) := by
    exact hi3_empty_74 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,1,0),(0,1,1)] →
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
  exact prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 1 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_31 hChildren

#print axioms hi3_empty_75

theorem hi3_empty_76 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_60 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_76

theorem hi3_empty_77 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_61 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_77

theorem hi3_empty_78 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([18]++tail) [] 1 1 (fun _ => False) (0,0,0) := by
    exact hi3_empty_76 ([]++tail)
  have hChild1 : PrefixTransitionCover ([18]++tail) [] 1 1 (fun _ => False) (0,0,1) := by
    exact hi3_empty_77 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([18]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([18]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([18]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([18]++tail) [] 1 1 0 0 9
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_34 hChildren

#print axioms hi3_empty_78

theorem hi3_empty_79 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,18]++tail) [] 1 1 (fun _ => False) (4,0,0) := by
    exact hi3_empty_75 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,18]++tail) [] 1 1 (fun _ => False) (9,0,0) := by
    exact hi3_empty_78 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover ([11,18]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,18]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,18]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 hChildren

#print axioms hi3_empty_79


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
