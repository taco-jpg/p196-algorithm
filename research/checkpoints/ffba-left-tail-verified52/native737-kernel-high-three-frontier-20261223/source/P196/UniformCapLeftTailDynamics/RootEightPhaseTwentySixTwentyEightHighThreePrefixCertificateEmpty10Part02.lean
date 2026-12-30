import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10Part01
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

theorem hi3_empty_584 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) (17,0,0) := by
    exact hi3_empty_187 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) (17,0,1) := by
    exact hi3_empty_188 ([11,14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 hChildren

#print axioms hi3_empty_584

theorem hi3_empty_585 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) (12,1,0) := by
    exact hi3_empty_583 ([11,14]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) (12,1,1) := by
    exact hi3_empty_584 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 hChildren

#print axioms hi3_empty_585

theorem hi3_empty_586 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) (2,1,0) := by
    exact hi3_empty_177 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) (2,1,1) := by
    exact hi3_empty_178 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 hChildren

#print axioms hi3_empty_586

theorem hi3_empty_587 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,14]++tail) [] 1 1 (fun _ => False) (7,0,0) := by
    exact hi3_empty_180 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,14]++tail) [] 1 1 (fun _ => False) (7,0,1) := by
    exact hi3_empty_181 ([11,14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover ([5,11,14]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,14]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 hChildren

#print axioms hi3_empty_587

theorem hi3_empty_588 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) (17,0,0) := by
    exact hi3_empty_586 ([11,14]++tail)
  have hChild1 : PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) (17,0,1) := by
    exact hi3_empty_587 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,5,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 hChildren

#print axioms hi3_empty_588

theorem hi3_empty_589 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,11,5,11,14]++tail) [] 1 1 (fun _ => False) (6,1,0) := by
    exact hi3_empty_585 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,11,5,11,14]++tail) [] 1 1 (fun _ => False) (6,1,1) := by
    exact hi3_empty_588 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover ([10,11,5,11,14]++tail) [] 1 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,5,11,14]++tail) [] 1 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,11,5,11,14]++tail) [] 1 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 hChildren

#print axioms hi3_empty_589

theorem hi3_empty_590 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,14]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([10,10,11,5,11,14]++tail) [] 0 1 (fun _ => False) (17,0,0) := by
    exact hi3_empty_582 ([]++tail)
  have hChild1 : PrefixTransitionCover ([10,10,11,5,11,14]++tail) [] 0 1 (fun _ => False) (17,0,1) := by
    exact hi3_empty_589 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover ([10,10,11,5,11,14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,11,5,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([10,10,11,5,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 11 ([10,10,11,5,11,14]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 hChildren

#print axioms hi3_empty_590

theorem hi3_empty_591 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,10,10,11,5,11,14]++tail) [] 0 0 (fun _ => False) (7,1,0) := by
    exact hi3_empty_575 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11,10,10,11,5,11,14]++tail) [] 0 0 (fun _ => False) (7,1,1) := by
    exact hi3_empty_590 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover ([11,10,10,11,5,11,14]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,10,11,5,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,10,10,11,5,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11,14]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 hChildren

#print axioms hi3_empty_591


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
