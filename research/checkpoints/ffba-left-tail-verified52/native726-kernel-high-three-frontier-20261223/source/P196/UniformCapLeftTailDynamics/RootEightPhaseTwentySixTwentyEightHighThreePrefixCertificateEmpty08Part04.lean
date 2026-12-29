import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty08Part03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07

/-! Source-only partition of the existing d2dd6619 certificate.
Only declaration placement and required helper visibility change.
This successor caps each source at eight unchanged empty-cover bodies.
All original proof bodies, finite facts, and resource limits are literal. -/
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

theorem hi3_empty_472 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_470 ([]++tail)
  · exact hi3_empty_471 ([]++tail)

#print axioms hi3_empty_472

theorem hi3_empty_473 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_469 ([]++tail)
  · exact hi3_empty_472 ([]++tail)

#print axioms hi3_empty_473

theorem hi3_empty_474 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_466 ([]++tail)
  · exact hi3_empty_473 ([]++tail)

#print axioms hi3_empty_474

theorem hi3_empty_475 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_256 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_475

theorem hi3_empty_476 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_257 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_476

theorem hi3_empty_477 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_258 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_475 ([]++tail)
  · exact hi3_empty_476 ([]++tail)

#print axioms hi3_empty_477

theorem hi3_empty_478 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 0 4
    [] (fun _ => False) hi3_step_259 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_478

theorem hi3_empty_479 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 5
    [] (fun _ => False) hi3_step_260 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_479


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
