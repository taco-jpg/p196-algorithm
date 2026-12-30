import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03

/-! Source-only partition of the existing d2dd6619 certificate.
Only declaration placement and required helper visibility change.
This successor caps each source at eight unchanged empty-cover bodies.
All original proof bodies, finite facts, and resource limits are literal. -/

/-! Native736 proof-only successor: three measured equality-substitution failures
use typed child facts, explicit Eq.mpr transport and full application.
All eight theorem statements, named audits, imports and resource limits remain literal. -/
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

theorem hi3_empty_0 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 0 0
    [] (fun _ => False) hi3_step_0 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_0

theorem hi3_empty_1 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 1 1
    [] (fun _ => False) hi3_step_1 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_1

theorem hi3_empty_2 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (10,0,0) :=
    hi3_empty_0 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) (10,0,1) :=
    hi3_empty_1 ([]++tail)
  have hChildren : ∀ edge, edge∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 0 1 0 1
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_2 hChildren

#print axioms hi3_empty_2

theorem hi3_empty_3 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_3 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_3

theorem hi3_empty_4 (tail : List Nat) :
    PrefixPortCover ([1,1,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11]++tail) [] 0 0 (fun _ => False) (0,1,0) :=
    hi3_empty_2 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,11]++tail) [] 0 0 (fun _ => False) (0,1,1) :=
    hi3_empty_3 ([11]++tail)
  have hChildren : ∀ edge, edge∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover ([1,11]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([1,11]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 hChildren

#print axioms hi3_empty_4

theorem hi3_empty_5 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_5 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_5

theorem hi3_empty_6 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_6 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_6

theorem hi3_empty_7 (tail : List Nat) :
    PrefixPortCover ([11,0]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([0]++tail) [] 0 1 (fun _ => False) (10,1,0) :=
    hi3_empty_5 ([]++tail)
  have hChild1 : PrefixTransitionCover ([0]++tail) [] 0 1 (fun _ => False) (10,1,1) :=
    hi3_empty_6 ([]++tail)
  have hChildren : ∀ edge, edge∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover ([0]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([0]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 hChildren

#print axioms hi3_empty_7


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
