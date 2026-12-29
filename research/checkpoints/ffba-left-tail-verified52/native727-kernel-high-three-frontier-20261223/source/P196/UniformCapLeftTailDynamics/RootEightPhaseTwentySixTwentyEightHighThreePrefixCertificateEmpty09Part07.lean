import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty08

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

theorem hi3_empty_560 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_558 ([]++tail)
  · exact hi3_empty_559 ([]++tail)

#print axioms hi3_empty_560

theorem hi3_empty_561 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_557 ([]++tail)
  · exact hi3_empty_560 ([]++tail)

#print axioms hi3_empty_561

theorem hi3_empty_562 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_272 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_562

theorem hi3_empty_563 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_273 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_563

theorem hi3_empty_564 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_562 ([]++tail)
  · exact hi3_empty_563 ([]++tail)

#print axioms hi3_empty_564

theorem hi3_empty_565 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_543 ([]++tail)
  · exact hi3_empty_544 ([11]++tail)

#print axioms hi3_empty_565

theorem hi3_empty_566 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_546 ([]++tail)
  · exact hi3_empty_547 ([]++tail)

#print axioms hi3_empty_566

theorem hi3_empty_567 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_565 ([]++tail)
  · exact hi3_empty_566 ([]++tail)

#print axioms hi3_empty_567


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
