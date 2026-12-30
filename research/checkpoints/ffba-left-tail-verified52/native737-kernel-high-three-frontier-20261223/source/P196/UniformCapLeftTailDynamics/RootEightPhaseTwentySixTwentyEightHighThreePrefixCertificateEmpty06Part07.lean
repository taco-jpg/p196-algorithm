import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06Part06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps09
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05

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

theorem hi3_empty_368 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_212 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_368

theorem hi3_empty_369 (tail : List Nat) :
    PrefixPortCover ([1,1,11,14]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,11,14]++tail) [] 0 0 (fun _ => False) (15,1,0) := by
    exact hi3_empty_57 ([]++tail)
  have hChild1 : PrefixTransitionCover ([1,11,14]++tail) [] 0 0 (fun _ => False) (15,1,1) := by
    exact hi3_empty_58 ([11,14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover ([1,11,14]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([1,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 1 ([1,11,14]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 hChildren

#print axioms hi3_empty_369

theorem hi3_empty_370 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,14]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([1,1,11,14]++tail) [] 0 0 (fun _ => False) (4,1,1) := by
    exact hi3_empty_369 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,1)] →
      PrefixTransitionCover ([1,1,11,14]++tail) [] 0 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0
    exact Eq.mpr
      (congrArg (fun e : PrefixTransition =>
        PrefixTransitionCover ([1,1,11,14]++tail) [] 0 0 (fun _ => False) e) hEdge0) hChild0
  exact prefix_cons_cover_of_edges 11 ([1,1,11,14]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 hChildren

#print axioms hi3_empty_370

theorem hi3_empty_371 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,14]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11,1,1,11,14]++tail) [] 1 0 (fun _ => False) (0,0,0) := by
    exact hi3_empty_368 ([1,1,11,14]++tail)
  have hChild1 : PrefixTransitionCover ([11,1,1,11,14]++tail) [] 1 0 (fun _ => False) (0,0,1) := by
    exact hi3_empty_370 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover ([11,1,1,11,14]++tail) [] 1 0 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,1,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([11,1,1,11,14]++tail) [] 1 0 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 5 ([11,1,1,11,14]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 hChildren

#print axioms hi3_empty_371

theorem hi3_empty_372 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 0 0
    [] (fun _ => False) hi3_step_216 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_372

theorem hi3_empty_373 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 1 1
    [] (fun _ => False) hi3_step_217 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_373

theorem hi3_empty_374 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([11]++tail) [] 1 0 (fun _ => False) (4,1,0) := by
    exact hi3_empty_372 ([]++tail)
  have hChild1 : PrefixTransitionCover ([11]++tail) [] 1 0 (fun _ => False) (4,1,1) := by
    exact hi3_empty_373 ([]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(4,1,0),(4,1,1)] →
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
  exact prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 0 0 1 5
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_218 hChildren

#print axioms hi3_empty_374

theorem hi3_empty_375 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  have hChild0 : PrefixTransitionCover ([5,11,1,1,11,14]++tail) [] 0 1 (fun _ => False) (12,0,0) := by
    exact hi3_empty_371 ([]++tail)
  have hChild1 : PrefixTransitionCover ([5,11,1,1,11,14]++tail) [] 0 1 (fun _ => False) (12,0,1) := by
    exact hi3_empty_374 ([1,1,11,14]++tail)
  have hChildren : ∀ edge : PrefixTransition, edge∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover ([5,11,1,1,11,14]++tail) [] 0 1 (fun _ => False) edge := by
    intro edge hedge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with hEdge0 | hEdge1
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,1,1,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge0) hChild0
    · exact Eq.mpr
        (congrArg (fun e : PrefixTransition =>
          PrefixTransitionCover ([5,11,1,1,11,14]++tail) [] 0 1 (fun _ => False) e) hEdge1) hChild1
  exact prefix_cons_cover_of_edges 6 ([5,11,1,1,11,14]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 hChildren

#print axioms hi3_empty_375


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
