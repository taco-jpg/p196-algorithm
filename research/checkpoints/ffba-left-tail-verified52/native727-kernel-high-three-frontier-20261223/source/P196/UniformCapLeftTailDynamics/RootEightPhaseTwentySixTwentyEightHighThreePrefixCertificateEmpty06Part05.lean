import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06Part04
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

theorem hi3_empty_352 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_352

theorem hi3_empty_353 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_201 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_353

theorem hi3_empty_354 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 5
    [] (fun _ => False) hi3_step_202 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_354

theorem hi3_empty_355 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_355

theorem hi3_empty_356 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_352 ([]++tail)
  · exact hi3_empty_355 ([]++tail)

#print axioms hi3_empty_356

theorem hi3_empty_357 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 0 0
    [] (fun _ => False) hi3_step_204 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_357

theorem hi3_empty_358 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 1 1
    [] (fun _ => False) hi3_step_205 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_358

theorem hi3_empty_359 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 0 1 0 5
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_206 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_357 ([]++tail)
  · exact hi3_empty_358 ([]++tail)

#print axioms hi3_empty_359


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
