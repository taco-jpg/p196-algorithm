import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01Part04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03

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

theorem hi3_empty_32 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (10,1,0) := by
    exact hi3_empty_30 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (10,1,1) := by
    exact hi3_empty_31 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 1 0 4
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_28 hChildren

#print axioms hi3_empty_32

theorem hi3_empty_33 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_29 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_33

theorem hi3_empty_34 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_30 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_34

theorem hi3_empty_35 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([14]++tail) [] 0 1 (fun _ => False) (0,1,0) := by
    exact hi3_empty_33 ([]++tail)
  have hChild1 : PrefixTransitionCover ([14]++tail) [] 0 1 (fun _ => False) (0,1,1) := by
    exact hi3_empty_34 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover ([14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([14]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 1 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_31 hChildren

#print axioms hi3_empty_35

theorem hi3_empty_36 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_32 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_36

theorem hi3_empty_37 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_33 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_37

theorem hi3_empty_38 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([14]++tail) [] 1 1 (fun _ => False) (0,0,0) := by
    exact hi3_empty_36 ([]++tail)
  have hChild1 : PrefixTransitionCover ([14]++tail) [] 1 1 (fun _ => False) (0,0,1) := by
    exact hi3_empty_37 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([14]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([14]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([14]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([14]++tail) [] 1 1 0 0 9
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_34 hChildren

#print axioms hi3_empty_38

theorem hi3_empty_39 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,14]++tail) [] 1 1 (fun _ => False) (4,0,0) := by
    exact hi3_empty_35 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,14]++tail) [] 1 1 (fun _ => False) (9,0,0) := by
    exact hi3_empty_38 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover ([11,14]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,14]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,14]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 hChildren

#print axioms hi3_empty_39


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
