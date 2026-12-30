import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13Part03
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

theorem hi3_empty_792 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) (5,0,0) := by
    exact hi3_empty_790 ([]++tail)
  have hChild1 : PrefixTransitionCover ([16]++tail) [] 0 0 (fun _ => False) (5,0,1) := by
    exact hi3_empty_791 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,0,0),(5,0,1)] →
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
  exact prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 0 0 1 1
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_362 hChildren

#print axioms hi3_empty_792

theorem hi3_empty_793 (tail : List Nat) :
    PrefixPortCover ([6,1,16]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) (0,0,0) := by
    exact hi3_empty_789 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) (0,0,1) := by
    exact hi3_empty_792 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([1,16]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 hChildren

#print axioms hi3_empty_793

theorem hi3_empty_794 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 0 0 0
    [] (fun _ => False) hi3_step_372 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_794

theorem hi3_empty_795 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 0 1 1
    [] (fun _ => False) hi3_step_373 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_795

theorem hi3_empty_796 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([16]++tail) [] 0 1 (fun _ => False) (15,0,0) := by
    exact hi3_empty_794 ([]++tail)
  have hChild1 : PrefixTransitionCover ([16]++tail) [] 0 1 (fun _ => False) (15,0,1) := by
    exact hi3_empty_795 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover ([16]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([16]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([16]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 1 1 1 0
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_366 hChildren

#print axioms hi3_empty_796

theorem hi3_empty_797 (tail : List Nat) :
    PrefixPortCover ([6,1,16]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) (4,1,1) := by
    exact hi3_empty_796 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([1,16]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 6 ([1,16]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 hChildren

#print axioms hi3_empty_797

theorem hi3_empty_798 (tail : List Nat) :
    PrefixPortCover ([5,6,1,16]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([6,1,16]++tail) [] 1 0 (fun _ => False) (7,0,0) := by
    exact hi3_empty_793 ([]++tail)
  have hChild1 : PrefixTransitionCover ([6,1,16]++tail) [] 1 0 (fun _ => False) (7,0,1) := by
    exact hi3_empty_797 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover ([6,1,16]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1,16]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([6,1,16]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([6,1,16]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 hChildren

#print axioms hi3_empty_798

theorem hi3_empty_799 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,16]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,6,1,16]++tail) [] 1 0 (fun _ => False) (14,0,1) := by
    exact hi3_empty_798 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,1)] →
      PrefixTransitionCover ([5,6,1,16]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([5,6,1,16]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 15 ([5,6,1,16]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 hChildren

#print axioms hi3_empty_799


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
