import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty12Part02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty11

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

theorem hi3_empty_720 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) (12,1,0) := by
    exact hi3_empty_719 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) (12,1,1) := by
    exact hi3_empty_232 ([5,16]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([10,15,5,16]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 hChildren

#print axioms hi3_empty_720

theorem hi3_empty_721 (tail : List Nat) :
    PrefixPortCover ([15,5,16]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,16]++tail) [] 0 0 (fun _ => False) (4,1,1) := by
    exact hi3_empty_428 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([5,16]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([5,16]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 15 ([5,16]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 hChildren

#print axioms hi3_empty_721

theorem hi3_empty_722 (tail : List Nat) :
    PrefixPortCover ([10,15,5,16]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,5,16]++tail) [] 1 1 (fun _ => False) (2,0,0) := by
    exact hi3_empty_234 ([5,16]++tail)
  have hChild1 : PrefixTransitionCover ([15,5,16]++tail) [] 1 1 (fun _ => False) (2,0,1) := by
    exact hi3_empty_721 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover ([15,5,16]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,5,16]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,5,16]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,5,16]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 hChildren

#print axioms hi3_empty_722

theorem hi3_empty_723 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,16]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) (17,0,0) := by
    exact hi3_empty_722 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) (17,0,1) := by
    exact hi3_empty_692 ([5,16]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,5,16]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([10,15,5,16]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 hChildren

#print axioms hi3_empty_723

theorem hi3_empty_724 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,10,15,5,16]++tail) [] 0 0 (fun _ => False) (7,1,0) := by
    exact hi3_empty_720 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,10,15,5,16]++tail) [] 0 0 (fun _ => False) (7,1,1) := by
    exact hi3_empty_723 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover ([11,10,15,5,16]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,15,5,16]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,15,5,16]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,10,15,5,16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 hChildren

#print axioms hi3_empty_724

theorem hi3_empty_725 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 0 0 0 9
    [] (fun _ => False) hi3_step_341 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_725

theorem hi3_empty_726 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 0 9
    [] (fun _ => False) hi3_step_342 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_726

theorem hi3_empty_727 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) (4,0,0) := by
    exact hi3_empty_725 ([]++tail)
  have hChild1 : PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) (9,0,0) := by
    exact hi3_empty_726 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([0]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 hChildren

#print axioms hi3_empty_727


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
