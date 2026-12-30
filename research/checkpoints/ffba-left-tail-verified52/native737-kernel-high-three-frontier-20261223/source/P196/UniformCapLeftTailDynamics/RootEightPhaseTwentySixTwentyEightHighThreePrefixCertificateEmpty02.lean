import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02Part07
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

theorem hi3_empty_120 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (6,1,0) := by
    exact hi3_empty_118 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (6,1,1) := by
    exact hi3_empty_119 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,1,0),(6,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 1 2
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_81 hChildren

#print axioms hi3_empty_120

theorem hi3_empty_121 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1]++tail) [] 1 1 (fun _ => False) (5,0,0) := by
    exact hi3_empty_117 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,1]++tail) [] 1 1 (fun _ => False) (5,0,1) := by
    exact hi3_empty_120 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover ([6,1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 hChildren

#print axioms hi3_empty_121

theorem hi3_empty_122 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) (16,0,0) := by
    exact hi3_empty_114 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) (16,0,1) := by
    exact hi3_empty_121 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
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
  exact prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 hChildren

#print axioms hi3_empty_122

theorem hi3_empty_123 (tail : List Nat) :
    PrefixPortCover ([11,5,6,6,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,6,6,1]++tail) [] 0 1 (fun _ => False) (10,1,0) := by
    exact hi3_empty_107 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,6,6,1]++tail) [] 0 1 (fun _ => False) (10,1,1) := by
    exact hi3_empty_122 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover ([5,6,6,1]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,6,6,1]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,6,6,1]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,6,6,1]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 hChildren

#print axioms hi3_empty_123

theorem hi3_empty_124 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 0 0 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (1,1,0) := by
    exact hi3_empty_21 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (1,1,1) := by
    exact hi3_empty_22 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 0 0 2
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_82 hChildren

#print axioms hi3_empty_124

theorem hi3_empty_125 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 0 1 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (6,0,0) := by
    exact hi3_empty_24 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 0 (fun _ => False) (6,0,1) := by
    exact hi3_empty_25 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 0 1 3
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_83 hChildren

#print axioms hi3_empty_125

theorem hi3_empty_126 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1]++tail) [] 0 0 (fun _ => False) (11,0,0) := by
    exact hi3_empty_124 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,1]++tail) [] 0 0 (fun _ => False) (11,0,1) := by
    exact hi3_empty_125 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover ([6,1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 0 1 0 4
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_48 hChildren

#print axioms hi3_empty_126

theorem hi3_empty_127 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (11,1,0) := by
    exact hi3_empty_14 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (11,1,1) := by
    exact hi3_empty_15 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_84 hChildren

#print axioms hi3_empty_127

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
