import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10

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

theorem hi3_empty_640 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 1 0 1 0 6
    [(14,0,0)] (fun _ => False) hi3_step_323 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_610 ([]++tail)

#print axioms hi3_empty_640

theorem hi3_empty_641 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 0 1 1 7
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_324 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_619 ([4]++tail)
  · exact hi3_empty_622 ([]++tail)

#print axioms hi3_empty_641

theorem hi3_empty_642 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_640 ([4]++tail)
  · exact hi3_empty_641 ([]++tail)

#print axioms hi3_empty_642

theorem hi3_empty_643 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_325 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_643

theorem hi3_empty_644 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 1 0 1 6
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_326 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_612 ([4]++tail)
  · exact hi3_empty_615 ([]++tail)

#print axioms hi3_empty_644

theorem hi3_empty_645 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_643 ([11,1,4]++tail)
  · exact hi3_empty_644 ([]++tail)

#print axioms hi3_empty_645

theorem hi3_empty_646 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_642 ([]++tail)
  · exact hi3_empty_645 ([]++tail)

#print axioms hi3_empty_646

theorem hi3_empty_647 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_327 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_30 ([]++tail)
  · exact hi3_empty_31 ([]++tail)

#print axioms hi3_empty_647


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
