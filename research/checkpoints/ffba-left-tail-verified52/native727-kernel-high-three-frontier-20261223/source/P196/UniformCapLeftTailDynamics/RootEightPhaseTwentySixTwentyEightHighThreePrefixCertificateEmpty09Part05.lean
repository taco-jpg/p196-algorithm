import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part04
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

theorem hi3_empty_544 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_299 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_544

theorem hi3_empty_545 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_258 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_543 ([]++tail)
  · exact hi3_empty_544 ([11]++tail)

#print axioms hi3_empty_545

theorem hi3_empty_546 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_300 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_524 ([]++tail)
  · exact hi3_empty_525 ([]++tail)

#print axioms hi3_empty_546

theorem hi3_empty_547 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 0 1 5
    [(4,1,1)] (fun _ => False) hi3_step_301 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_530 ([]++tail)

#print axioms hi3_empty_547

theorem hi3_empty_548 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_261 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_546 ([]++tail)
  · exact hi3_empty_547 ([]++tail)

#print axioms hi3_empty_548

theorem hi3_empty_549 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_545 ([]++tail)
  · exact hi3_empty_548 ([]++tail)

#print axioms hi3_empty_549

theorem hi3_empty_550 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_550

theorem hi3_empty_551 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_551


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
