import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part03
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

theorem hi3_empty_536 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 1 6
    [] (fun _ => False) hi3_step_295 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_536

theorem hi3_empty_537 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_535 ([]++tail)
  · exact hi3_empty_536 ([]++tail)

#print axioms hi3_empty_537

theorem hi3_empty_538 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 0 4
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_296 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_357 ([]++tail)
  · exact hi3_empty_358 ([]++tail)

#print axioms hi3_empty_538

theorem hi3_empty_539 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 1 5
    [(14,0,1)] (fun _ => False) hi3_step_297 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_364 ([]++tail)

#print axioms hi3_empty_539

theorem hi3_empty_540 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_538 ([]++tail)
  · exact hi3_empty_539 ([]++tail)

#print axioms hi3_empty_540

theorem hi3_empty_541 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_537 ([11]++tail)
  · exact hi3_empty_540 ([]++tail)

#print axioms hi3_empty_541

theorem hi3_empty_542 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_534 ([]++tail)
  · exact hi3_empty_541 ([]++tail)

#print axioms hi3_empty_542

theorem hi3_empty_543 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 0 1 0 5
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_298 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_543


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
