import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty08Part04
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

theorem hi3_empty_480 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_261 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_478 ([]++tail)
  · exact hi3_empty_479 ([]++tail)

#print axioms hi3_empty_480

theorem hi3_empty_481 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_477 ([]++tail)
  · exact hi3_empty_480 ([]++tail)

#print axioms hi3_empty_481

theorem hi3_empty_482 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_482

theorem hi3_empty_483 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_483

theorem hi3_empty_484 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_482 ([]++tail)
  · exact hi3_empty_483 ([]++tail)

#print axioms hi3_empty_484

theorem hi3_empty_485 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_481 ([]++tail)
  · exact hi3_empty_484 ([]++tail)

#print axioms hi3_empty_485

theorem hi3_empty_486 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_474 ([]++tail)
  · exact hi3_empty_485 ([]++tail)

#print axioms hi3_empty_486

theorem hi3_empty_487 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 6
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_265 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_467 ([]++tail)
  · exact hi3_empty_468 ([]++tail)

#print axioms hi3_empty_487


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
