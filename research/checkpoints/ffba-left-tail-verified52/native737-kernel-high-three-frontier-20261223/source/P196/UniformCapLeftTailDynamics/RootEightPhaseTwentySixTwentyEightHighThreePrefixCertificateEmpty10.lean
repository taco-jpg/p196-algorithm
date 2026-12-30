import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10Part07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09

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

theorem hi3_empty_632 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 0 1 0 1 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,4]++tail) [] 0 1 (fun _ => False) (5,1,0) := by
    exact hi3_empty_631 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,4]++tail) [] 0 1 (fun _ => False) (5,1,1) := by
    exact hi3_empty_12 ([4]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover ([1,4]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,4]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,4]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 0 1 0 1 9
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_319 hChildren

#print axioms hi3_empty_632

theorem hi3_empty_633 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,4]++tail) [] 0 0 (fun _ => False) (9,0,0) := by
    exact hi3_empty_628 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,4]++tail) [] 0 0 (fun _ => False) (9,0,1) := by
    exact hi3_empty_632 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover ([11,1,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 0 0 0 1 7
    [(9,0,0),(9,0,1)] (fun _ => False) hi3_step_320 hChildren

#print axioms hi3_empty_633

theorem hi3_empty_634 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11,1,4]++tail) [] 0 1 (fun _ => False) (3,0,0) := by
    exact hi3_empty_627 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([15,11,1,4]++tail) [] 0 1 (fun _ => False) (3,0,1) := by
    exact hi3_empty_633 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover ([15,11,1,4]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 hChildren

#print axioms hi3_empty_634

theorem hi3_empty_635 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_321 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_635

theorem hi3_empty_636 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_322 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_636

theorem hi3_empty_637 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15]++tail) [] 0 1 (fun _ => False) (7,1,0) := by
    exact hi3_empty_635 ([]++tail)
  have hChild1 : PrefixTransitionCover ([15]++tail) [] 0 1 (fun _ => False) (7,1,1) := by
    exact hi3_empty_636 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover ([15]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 hChildren

#print axioms hi3_empty_637

theorem hi3_empty_638 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) (6,0,0) := by
    exact hi3_empty_634 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) (6,0,1) := by
    exact hi3_empty_637 ([11,1,4]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,15,11,1,4]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 hChildren

#print axioms hi3_empty_638

theorem hi3_empty_639 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11,1,4]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) (13,0,0) := by
    exact hi3_empty_625 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) (13,0,1) := by
    exact hi3_empty_638 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([10,10,15,11,1,4]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 hChildren

#print axioms hi3_empty_639

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
