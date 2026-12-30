import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10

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

theorem hi3_empty_640 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) (14,0,0) := by
    exact hi3_empty_610 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(14,0,0)] →
      PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([11,1]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 1 0 1 0 6
    [(14,0,0)] (fun _ => False) hi3_step_323 hChildren

#print axioms hi3_empty_640

theorem hi3_empty_641 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,4]++tail) [] 1 0 (fun _ => False) (18,1,0) := by
    exact hi3_empty_619 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,4]++tail) [] 1 0 (fun _ => False) (18,1,1) := by
    exact hi3_empty_622 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover ([11,1,4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 0 1 1 7
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_324 hChildren

#print axioms hi3_empty_641

theorem hi3_empty_642 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) (12,1,0) := by
    exact hi3_empty_640 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) (12,1,1) := by
    exact hi3_empty_641 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 hChildren

#print axioms hi3_empty_642

theorem hi3_empty_643 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_325 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_643

theorem hi3_empty_644 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,4]++tail) [] 1 1 (fun _ => False) (8,1,0) := by
    exact hi3_empty_612 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,4]++tail) [] 1 1 (fun _ => False) (8,1,1) := by
    exact hi3_empty_615 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover ([11,1,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 1 0 1 6
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_326 hChildren

#print axioms hi3_empty_644

theorem hi3_empty_645 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) (17,0,0) := by
    exact hi3_empty_643 ([11,1,4]++tail)
  have hChild1 : PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) (17,0,1) := by
    exact hi3_empty_644 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 hChildren

#print axioms hi3_empty_645

theorem hi3_empty_646 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) (11,1,0) := by
    exact hi3_empty_642 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) (11,1,1) := by
    exact hi3_empty_645 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 hChildren

#print axioms hi3_empty_646

theorem hi3_empty_647 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 9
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
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_327 hChildren

#print axioms hi3_empty_647


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
