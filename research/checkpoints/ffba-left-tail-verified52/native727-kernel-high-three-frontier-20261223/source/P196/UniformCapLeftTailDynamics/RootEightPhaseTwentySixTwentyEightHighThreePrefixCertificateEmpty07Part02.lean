import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07Part01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps09
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06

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

theorem hi3_empty_392 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_127 ([]++tail)
  · exact hi3_empty_128 ([]++tail)

#print axioms hi3_empty_392

theorem hi3_empty_393 (tail : List Nat) :
    PrefixPortCover ([11,1,6,1]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,6,1]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_392 ([]++tail)

#print axioms hi3_empty_393

theorem hi3_empty_394 (tail : List Nat) :
    PrefixPortCover ([5,11,1,6,1]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,6,1]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([1,6,1]++tail)
  · exact hi3_empty_393 ([]++tail)

#print axioms hi3_empty_394

theorem hi3_empty_395 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,6,1]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_394 ([]++tail)
  · exact hi3_empty_374 ([1,6,1]++tail)

#print axioms hi3_empty_395

theorem hi3_empty_396 (tail : List Nat) :
    PrefixPortCover ([11,1,6,1]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,6,1]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_275 ([]++tail)
  · exact hi3_empty_272 ([]++tail)

#print axioms hi3_empty_396

theorem hi3_empty_397 (tail : List Nat) :
    PrefixPortCover ([5,11,1,6,1]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,6,1]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([1,6,1]++tail)
  · exact hi3_empty_396 ([]++tail)

#print axioms hi3_empty_397

theorem hi3_empty_398 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,6,1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,6,1]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_397 ([]++tail)
  · exact hi3_empty_381 ([1,6,1]++tail)

#print axioms hi3_empty_398

theorem hi3_empty_399 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,1,6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_395 ([]++tail)
  · exact hi3_empty_398 ([]++tail)

#print axioms hi3_empty_399


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
