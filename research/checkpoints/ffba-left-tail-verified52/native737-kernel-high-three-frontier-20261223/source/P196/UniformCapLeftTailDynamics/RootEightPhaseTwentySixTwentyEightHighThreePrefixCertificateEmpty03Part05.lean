import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03Part04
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

theorem hi3_empty_160 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_107 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_160

theorem hi3_empty_161 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_108 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_161

theorem hi3_empty_162 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (3,0,0) := by
    exact hi3_empty_160 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (3,0,1) := by
    exact hi3_empty_161 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(3,0,0),(3,0,1)] →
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
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 5
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_109 hChildren

#print axioms hi3_empty_162

theorem hi3_empty_163 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_110 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_163

theorem hi3_empty_164 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_111 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_164

theorem hi3_empty_165 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (7,1,0) := by
    exact hi3_empty_163 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 0 0 (fun _ => False) (7,1,1) := by
    exact hi3_empty_164 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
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
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 hChildren

#print axioms hi3_empty_165

theorem hi3_empty_166 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) (2,0,0) := by
    exact hi3_empty_162 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) (2,0,1) := by
    exact hi3_empty_165 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 hChildren

#print axioms hi3_empty_166

theorem hi3_empty_167 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_114 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_167


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
