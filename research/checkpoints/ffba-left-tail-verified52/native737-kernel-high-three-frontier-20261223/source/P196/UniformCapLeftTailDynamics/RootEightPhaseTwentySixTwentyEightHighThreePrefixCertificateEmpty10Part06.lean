import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10Part05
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

theorem hi3_empty_616 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,4]++tail) [] 1 0 (fun _ => False) (8,1,0) := by
    exact hi3_empty_612 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,4]++tail) [] 1 0 (fun _ => False) (8,1,1) := by
    exact hi3_empty_615 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(8,1,0),(8,1,1)] →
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
  exact prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 hChildren

#print axioms hi3_empty_616

theorem hi3_empty_617 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) (13,0,0) := by
    exact hi3_empty_611 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) (13,0,1) := by
    exact hi3_empty_616 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([15,11,1,4]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 hChildren

#print axioms hi3_empty_617

theorem hi3_empty_618 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_309 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_618

theorem hi3_empty_619 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (10,1,0) := by
    exact hi3_empty_30 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) (10,1,1) := by
    exact hi3_empty_31 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 0 8
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_310 hChildren

#print axioms hi3_empty_619

theorem hi3_empty_620 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 0 9
    [] (fun _ => False) hi3_step_311 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_620

theorem hi3_empty_621 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) (4,0,0) := by
    exact hi3_empty_620 ([]++tail)
  have hChild1 : PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) (9,0,0) := by
    exact hi3_empty_613 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([4]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 hChildren

#print axioms hi3_empty_621

theorem hi3_empty_622 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,4]++tail) [] 1 1 (fun _ => False) (15,0,0) := by
    exact hi3_empty_621 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,4]++tail) [] 1 1 (fun _ => False) (15,0,1) := by
    exact hi3_empty_40 ([4]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover ([1,4]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,4]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,4]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 1 1 1 1 9
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_312 hChildren

#print axioms hi3_empty_622

theorem hi3_empty_623 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,4]++tail) [] 1 1 (fun _ => False) (18,1,0) := by
    exact hi3_empty_619 ([4]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,4]++tail) [] 1 1 (fun _ => False) (18,1,1) := by
    exact hi3_empty_622 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(18,1,0),(18,1,1)] →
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
  exact prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 hChildren

#print axioms hi3_empty_623


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
