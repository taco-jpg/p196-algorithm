import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04Part04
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

theorem hi3_empty_224 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,5,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,15,10,11,5,11,18]++tail) [] 0 0 (fun _ => False) (5,1,0) := by
    exact hi3_empty_223 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,15,10,11,5,11,18]++tail) [] 0 0 (fun _ => False) (5,1,1) := by
    exact hi3_empty_12 ([15,10,11,5,11,18]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([1,15,10,11,5,11,18]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,15,10,11,5,11,18]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,15,10,11,5,11,18]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([1,15,10,11,5,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 hChildren

#print axioms hi3_empty_224

theorem hi3_empty_225 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_138 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_225

theorem hi3_empty_226 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 1 0
    [] (fun _ => False) hi3_step_139 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_226

theorem hi3_empty_227 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 1 0
    [] (fun _ => False) hi3_step_140 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_227

theorem hi3_empty_228 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 1 0 (fun _ => False) (4,0,1) := by
    exact hi3_empty_226 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 1 0 (fun _ => False) (9,0,1) := by
    exact hi3_empty_227 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover ([11]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([11]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 hChildren

#print axioms hi3_empty_228

theorem hi3_empty_229 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11]++tail) [] 1 0 (fun _ => False) (12,0,0) := by
    exact hi3_empty_225 ([11]++tail)
  have hChild1 : PrefixTransitionCover ([15,11]++tail) [] 1 0 (fun _ => False) (12,0,1) := by
    exact hi3_empty_228 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([15,11]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 hChildren

#print axioms hi3_empty_229

theorem hi3_empty_230 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 4
    [] (fun _ => False) hi3_step_142 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_230

theorem hi3_empty_231 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 1 5
    [] (fun _ => False) hi3_step_143 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_231


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
