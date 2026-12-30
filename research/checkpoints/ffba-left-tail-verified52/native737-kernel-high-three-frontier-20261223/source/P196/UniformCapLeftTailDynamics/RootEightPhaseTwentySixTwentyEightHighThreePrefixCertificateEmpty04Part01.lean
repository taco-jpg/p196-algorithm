import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03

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

theorem hi3_empty_192 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_130 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_192

theorem hi3_empty_193 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_131 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_193

theorem hi3_empty_194 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5]++tail) [] 0 0 (fun _ => False) (3,0,0) := by
    exact hi3_empty_192 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5]++tail) [] 0 0 (fun _ => False) (3,0,1) := by
    exact hi3_empty_193 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover ([5]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 0 0 0 5
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_109 hChildren

#print axioms hi3_empty_194

theorem hi3_empty_195 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) (9,1,0) := by
    exact hi3_empty_48 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) (14,1,0) := by
    exact hi3_empty_66 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,14]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_132 hChildren

#print axioms hi3_empty_195

theorem hi3_empty_196 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_133 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_196

theorem hi3_empty_197 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,14]++tail) [] 0 0 (fun _ => False) (7,1,0) := by
    exact hi3_empty_195 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,14]++tail) [] 0 0 (fun _ => False) (7,1,1) := by
    exact hi3_empty_196 ([11,14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover ([5,11,14]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 hChildren

#print axioms hi3_empty_197

theorem hi3_empty_198 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11,14]++tail) [] 1 0 (fun _ => False) (2,0,0) := by
    exact hi3_empty_194 ([11,14]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11,14]++tail) [] 1 0 (fun _ => False) (2,0,1) := by
    exact hi3_empty_197 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,0,0),(2,0,1)] →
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
  exact prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 hChildren

#print axioms hi3_empty_198

theorem hi3_empty_199 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_134 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_199


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
