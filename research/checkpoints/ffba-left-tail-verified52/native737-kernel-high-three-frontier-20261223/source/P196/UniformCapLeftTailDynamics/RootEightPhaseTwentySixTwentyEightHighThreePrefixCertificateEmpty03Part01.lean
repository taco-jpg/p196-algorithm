import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02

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

theorem hi3_empty_128 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 1 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (16,0,0) := by
    exact hi3_empty_17 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (16,0,1) := by
    exact hi3_empty_18 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,0,0),(16,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_85 hChildren

#print axioms hi3_empty_128

theorem hi3_empty_129 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1]++tail) [] 0 0 (fun _ => False) (15,1,0) := by
    exact hi3_empty_127 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,1]++tail) [] 0 0 (fun _ => False) (15,1,1) := by
    exact hi3_empty_128 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 hChildren

#print axioms hi3_empty_129

theorem hi3_empty_130 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) (1,1,0) := by
    exact hi3_empty_126 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,6,1]++tail) [] 1 0 (fun _ => False) (1,1,1) := by
    exact hi3_empty_129 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,1,0),(1,1,1)] →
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
  exact prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 hChildren

#print axioms hi3_empty_130

theorem hi3_empty_131 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 0 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (2,0,0) := by
    exact hi3_empty_115 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (2,0,1) := by
    exact hi3_empty_116 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,0,0),(2,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 0 2
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_86 hChildren

#print axioms hi3_empty_131

theorem hi3_empty_132 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 1 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (6,1,0) := by
    exact hi3_empty_118 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (6,1,1) := by
    exact hi3_empty_119 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,1,0),(6,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 1 3
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_87 hChildren

#print axioms hi3_empty_132

theorem hi3_empty_133 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1]++tail) [] 0 1 (fun _ => False) (1,0,0) := by
    exact hi3_empty_131 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,1]++tail) [] 0 1 (fun _ => False) (1,0,1) := by
    exact hi3_empty_132 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover ([6,1]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 0 3
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_54 hChildren

#print axioms hi3_empty_133

theorem hi3_empty_134 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_108 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_109 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 hChildren

#print axioms hi3_empty_134

theorem hi3_empty_135 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (16,1,0) := by
    exact hi3_empty_111 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 1 (fun _ => False) (16,1,1) := by
    exact hi3_empty_112 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(16,1,0),(16,1,1)] →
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
  exact prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 hChildren

#print axioms hi3_empty_135


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
