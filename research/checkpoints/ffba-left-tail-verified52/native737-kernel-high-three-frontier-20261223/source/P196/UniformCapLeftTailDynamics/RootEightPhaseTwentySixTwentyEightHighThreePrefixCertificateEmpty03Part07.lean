import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03Part06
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

theorem hi3_empty_176 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,15,10,11,1]++tail) [] 0 0 (fun _ => False) (5,1,0) := by
    exact hi3_empty_175 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,15,10,11,1]++tail) [] 0 0 (fun _ => False) (5,1,1) := by
    exact hi3_empty_12 ([15,10,11,1]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([1,15,10,11,1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,15,10,11,1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,15,10,11,1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([1,15,10,11,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 hChildren

#print axioms hi3_empty_176

theorem hi3_empty_177 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_122 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_177

theorem hi3_empty_178 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_123 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_178

theorem hi3_empty_179 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5]++tail) [] 1 0 (fun _ => False) (2,1,0) := by
    exact hi3_empty_177 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5]++tail) [] 1 0 (fun _ => False) (2,1,1) := by
    exact hi3_empty_178 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([5]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 hChildren

#print axioms hi3_empty_179

theorem hi3_empty_180 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) (4,1,0) := by
    exact hi3_empty_48 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0)] →
      PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 0 1 0 0 5
    [(4,1,0)] (fun _ => False) hi3_step_124 hChildren

#print axioms hi3_empty_180

theorem hi3_empty_181 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_125 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_181

theorem hi3_empty_182 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) (7,0,0) := by
    exact hi3_empty_180 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) (7,0,1) := by
    exact hi3_empty_181 ([11,14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 hChildren

#print axioms hi3_empty_182

theorem hi3_empty_183 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11,14]++tail) [] 1 0 (fun _ => False) (12,0,0) := by
    exact hi3_empty_179 ([11,14]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11,14]++tail) [] 1 0 (fun _ => False) (12,0,1) := by
    exact hi3_empty_182 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([11,5,11,14]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 hChildren

#print axioms hi3_empty_183


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
