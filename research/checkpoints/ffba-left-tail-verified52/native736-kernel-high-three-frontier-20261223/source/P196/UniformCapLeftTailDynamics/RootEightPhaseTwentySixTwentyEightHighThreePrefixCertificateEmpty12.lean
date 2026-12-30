import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty12Part07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty11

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

theorem hi3_empty_760 (tail : List Nat) :
    PrefixPortCover ([15,5,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_759 ([]++tail)

#print axioms hi3_empty_760

theorem hi3_empty_761 (tail : List Nat) :
    PrefixPortCover ([11,15,5,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,1]++tail)
  · exact hi3_empty_760 ([]++tail)

#print axioms hi3_empty_761

theorem hi3_empty_762 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_761 ([]++tail)
  · exact hi3_empty_332 ([5,1]++tail)

#print axioms hi3_empty_762

theorem hi3_empty_763 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_356 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_763

theorem hi3_empty_764 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_357 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_764

theorem hi3_empty_765 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_358 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_765

theorem hi3_empty_766 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 0 1 1 2
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_359 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_764 ([]++tail)
  · exact hi3_empty_765 ([]++tail)

#print axioms hi3_empty_766

theorem hi3_empty_767 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_763 ([14]++tail)
  · exact hi3_empty_766 ([]++tail)

#print axioms hi3_empty_767

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
