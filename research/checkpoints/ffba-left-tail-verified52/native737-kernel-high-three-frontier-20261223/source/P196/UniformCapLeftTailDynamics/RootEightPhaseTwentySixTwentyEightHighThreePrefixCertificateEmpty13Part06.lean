import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13Part05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty12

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

theorem hi3_empty_808 (tail : List Nat) :
    PrefixPortCover ([15,5,6,6,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,6,6,1]++tail) [] 1 0 (fun _ => False) (14,0,1) := by
    exact hi3_empty_807 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,1)] →
      PrefixTransitionCover ([5,6,6,1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([5,6,6,1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 15 ([5,6,6,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 hChildren

#print axioms hi3_empty_808

theorem hi3_empty_809 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,6,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,5,6,6,1]++tail) [] 0 1 (fun _ => False) (12,1,0) := by
    exact hi3_empty_255 ([5,6,6,1]++tail)
  have hChild1 : PrefixTransitionCover ([15,5,6,6,1]++tail) [] 0 1 (fun _ => False) (12,1,1) := by
    exact hi3_empty_808 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([15,5,6,6,1]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,5,6,6,1]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,5,6,6,1]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([15,5,6,6,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 hChildren

#print axioms hi3_empty_809

theorem hi3_empty_810 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,15,5,6,6,1]++tail) [] 0 0 (fun _ => False) (7,1,0) := by
    exact hi3_empty_809 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,15,5,6,6,1]++tail) [] 0 0 (fun _ => False) (7,1,1) := by
    exact hi3_empty_332 ([5,6,6,1]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover ([11,15,5,6,6,1]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,15,5,6,6,1]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,15,5,6,6,1]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,15,5,6,6,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 hChildren

#print axioms hi3_empty_810

theorem hi3_empty_811 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_377 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_811

theorem hi3_empty_812 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_378 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_812

theorem hi3_empty_813 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) (2,1,0) := by
    exact hi3_empty_811 ([]++tail)
  have hChild1 : PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) (2,1,1) := by
    exact hi3_empty_812 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 hChildren

#print axioms hi3_empty_813

theorem hi3_empty_814 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 1 0 2
    [] (fun _ => False) hi3_step_388 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_814

theorem hi3_empty_815 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 1 1 3
    [] (fun _ => False) hi3_step_389 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_815


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
