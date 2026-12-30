import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part02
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

theorem hi3_empty_528 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 0 0 6
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_245 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_526 ([]++tail)
  · exact hi3_empty_527 ([11]++tail)

#print axioms hi3_empty_528

theorem hi3_empty_529 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 1 0 4
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_290 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_529

theorem hi3_empty_530 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 1 0
    [] (fun _ => False) hi3_step_291 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_530

theorem hi3_empty_531 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 1 1 0
    [] (fun _ => False) hi3_step_292 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_531

theorem hi3_empty_532 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 1 1 5
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_293 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_530 ([]++tail)
  · exact hi3_empty_531 ([]++tail)

#print axioms hi3_empty_532

theorem hi3_empty_533 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 0 1 7
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_248 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_529 ([]++tail)
  · exact hi3_empty_532 ([]++tail)

#print axioms hi3_empty_533

theorem hi3_empty_534 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_528 ([]++tail)
  · exact hi3_empty_533 ([]++tail)

#print axioms hi3_empty_534

theorem hi3_empty_535 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_294 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_535


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
